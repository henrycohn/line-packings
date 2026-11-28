module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram392_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_12_gram412_run0 : Option (Grid 12) := box12112_12_gram412_run0Rows.map Grid.ofRows
private theorem box12112_12_gram412_run0_eq : (box12112_12_gram392_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_12_gram412_run0 := by decide +kernel

private theorem box12112_12_gram412_run : box12112_12_gram392_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_12_gram412_run0 :=
  box12112_12_gram412_run0_eq

private def box12112_12_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram412_run0 0 0 3 6 (38275011048465) false).map Grid.toRows)
private def box12112_12_gram412_left : Option (Grid 12) := box12112_12_gram412_leftRows.map Grid.ofRows
private theorem box12112_12_gram412_left_eq : splitChild? row12112Orientation.signs box12112_12_gram412_run0 0 0 3 6 (38275011048465) false = box12112_12_gram412_left := by decide +kernel

private def box12112_12_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram412_run0 0 0 3 6 (38275011048465) true).map Grid.toRows)
private def box12112_12_gram412_right : Option (Grid 12) := box12112_12_gram412_rightRows.map Grid.ofRows
private theorem box12112_12_gram412_right_eq : splitChild? row12112Orientation.signs box12112_12_gram412_run0 0 0 3 6 (38275011048465) true = box12112_12_gram412_right := by decide +kernel

private theorem box12112_12_gram413_run : box12112_12_gram412_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram412_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram412_left

private def box12112_12_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram412_left 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram413_left : Option (Grid 12) := box12112_12_gram413_leftRows.map Grid.ofRows
private theorem box12112_12_gram413_left_eq : splitChild? row12112Orientation.signs box12112_12_gram412_left 0 0 2 8 (-136392300865727) false = box12112_12_gram413_left := by decide +kernel

private def box12112_12_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram412_left 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram413_right : Option (Grid 12) := box12112_12_gram413_rightRows.map Grid.ofRows
private theorem box12112_12_gram413_right_eq : splitChild? row12112Orientation.signs box12112_12_gram412_left 0 0 2 8 (-136392300865727) true = box12112_12_gram413_right := by decide +kernel

private def box12112_12_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram413_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_12_gram414_run0 : Option (Grid 12) := box12112_12_gram414_run0Rows.map Grid.ofRows
private theorem box12112_12_gram414_run0_eq : (box12112_12_gram413_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_12_gram414_run0 := by decide +kernel

private theorem box12112_12_gram414_run : box12112_12_gram413_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_12_gram414_run0 :=
  box12112_12_gram414_run0_eq

private def box12112_12_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram414_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram414_left : Option (Grid 12) := box12112_12_gram414_leftRows.map Grid.ofRows
private theorem box12112_12_gram414_left_eq : splitChild? row12112Orientation.signs box12112_12_gram414_run0 0 0 2 3 (63264826445424) false = box12112_12_gram414_left := by decide +kernel

private def box12112_12_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram414_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram414_right : Option (Grid 12) := box12112_12_gram414_rightRows.map Grid.ofRows
private theorem box12112_12_gram414_right_eq : splitChild? row12112Orientation.signs box12112_12_gram414_run0 0 0 2 3 (63264826445424) true = box12112_12_gram414_right := by decide +kernel

private def box12112_12_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram414_left.bind (run row12112Orientation.signs 32 0x719691a476b3b372a1527632a2b1b321b1a5b563b263b372b172b263b37271327285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130))).map Grid.toRows)
private def box12112_12_gram415_run0 : Option (Grid 12) := box12112_12_gram415_run0Rows.map Grid.ofRows
private theorem box12112_12_gram415_run0_eq : (box12112_12_gram414_left.bind (run row12112Orientation.signs 32 0x719691a476b3b372a1527632a2b1b321b1a5b563b263b372b172b263b37271327285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130)) = box12112_12_gram415_run0 := by decide +kernel

private def box12112_12_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram415_run0.bind (run row12112Orientation.signs 4 0x719691a476b3b372))).map Grid.toRows)
private def box12112_12_gram415_run32 : Option (Grid 12) := box12112_12_gram415_run32Rows.map Grid.ofRows
private theorem box12112_12_gram415_run32_eq : (box12112_12_gram415_run0.bind (run row12112Orientation.signs 4 0x719691a476b3b372)) = box12112_12_gram415_run32 := by decide +kernel

private theorem box12112_12_gram415_run : box12112_12_gram414_left.bind (run row12112Orientation.signs 36 0x719691a476b3b372a1527632a2b1b321b1a5b563b263b372b172b263b37271327285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130) = box12112_12_gram415_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x719691a476b3b372a1527632a2b1b321b1a5b563b263b372b172b263b37271327285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130 box12112_12_gram415_run0_eq (box12112_12_gram415_run32_eq)

def box12112_12_gram415 : Tree 12 := .close 36 0x719691a476b3b372a1527632a2b1b321b1a5b563b263b372b172b263b37271327285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130
private theorem box12112_12_gram415_checked : box12112_12_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram414_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram415_run (by decide +kernel)

private def box12112_12_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram414_right.bind (run row12112Orientation.signs 22 0x2187829681969286728586929271823175216198728391837183867393628152863281326132513292712130))).map Grid.toRows)
private def box12112_12_gram416_run0 : Option (Grid 12) := box12112_12_gram416_run0Rows.map Grid.ofRows
private theorem box12112_12_gram416_run0_eq : (box12112_12_gram414_right.bind (run row12112Orientation.signs 22 0x2187829681969286728586929271823175216198728391837183867393628152863281326132513292712130)) = box12112_12_gram416_run0 := by decide +kernel

private theorem box12112_12_gram416_run : box12112_12_gram414_right.bind (run row12112Orientation.signs 22 0x2187829681969286728586929271823175216198728391837183867393628152863281326132513292712130) = box12112_12_gram416_run0 :=
  box12112_12_gram416_run0_eq

def box12112_12_gram416 : Tree 12 := .close 22 0x2187829681969286728586929271823175216198728391837183867393628152863281326132513292712130
private theorem box12112_12_gram416_checked : box12112_12_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram414_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram416_run (by decide +kernel)

def box12112_12_gram414 : Tree 12 := .split 5 0x72857521728575217283 2 3 (63264826445424) box12112_12_gram415 box12112_12_gram416
private theorem box12112_12_gram414_checked : box12112_12_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram413_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram414_run box12112_12_gram414_left_eq box12112_12_gram414_right_eq box12112_12_gram415_checked box12112_12_gram416_checked

private theorem box12112_12_gram417_run : box12112_12_gram413_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram413_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram413_right

private def box12112_12_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram413_right 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram417_left : Option (Grid 12) := box12112_12_gram417_leftRows.map Grid.ofRows
private theorem box12112_12_gram417_left_eq : splitChild? row12112Orientation.signs box12112_12_gram413_right 0 0 2 3 (63264826445424) false = box12112_12_gram417_left := by decide +kernel

private def box12112_12_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram413_right 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram417_right : Option (Grid 12) := box12112_12_gram417_rightRows.map Grid.ofRows
private theorem box12112_12_gram417_right_eq : splitChild? row12112Orientation.signs box12112_12_gram413_right 0 0 2 3 (63264826445424) true = box12112_12_gram417_right := by decide +kernel

private def box12112_12_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram417_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130))).map Grid.toRows)
private def box12112_12_gram418_run0 : Option (Grid 12) := box12112_12_gram418_run0Rows.map Grid.ofRows
private theorem box12112_12_gram418_run0_eq : (box12112_12_gram417_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130)) = box12112_12_gram418_run0 := by decide +kernel

private theorem box12112_12_gram418_run : box12112_12_gram417_left.bind (run row12112Orientation.signs 7 0xb162865281526532613251322130) = box12112_12_gram418_run0 :=
  box12112_12_gram418_run0_eq

private def box12112_12_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram418_run0 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram418_left : Option (Grid 12) := box12112_12_gram418_leftRows.map Grid.ofRows
private theorem box12112_12_gram418_left_eq : splitChild? row12112Orientation.signs box12112_12_gram418_run0 0 0 3 6 (26281139228100) false = box12112_12_gram418_left := by decide +kernel

private def box12112_12_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram418_run0 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram418_right : Option (Grid 12) := box12112_12_gram418_rightRows.map Grid.ofRows
private theorem box12112_12_gram418_right_eq : splitChild? row12112Orientation.signs box12112_12_gram418_run0 0 0 3 6 (26281139228100) true = box12112_12_gram418_right := by decide +kernel

private def box12112_12_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram418_left.bind (run row12112Orientation.signs 4 0x7285756376836132))).map Grid.toRows)
private def box12112_12_gram419_run0 : Option (Grid 12) := box12112_12_gram419_run0Rows.map Grid.ofRows
private theorem box12112_12_gram419_run0_eq : (box12112_12_gram418_left.bind (run row12112Orientation.signs 4 0x7285756376836132)) = box12112_12_gram419_run0 := by decide +kernel

private theorem box12112_12_gram419_run : box12112_12_gram418_left.bind (run row12112Orientation.signs 4 0x7285756376836132) = box12112_12_gram419_run0 :=
  box12112_12_gram419_run0_eq

private def box12112_12_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram419_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram419_left : Option (Grid 12) := box12112_12_gram419_leftRows.map Grid.ofRows
private theorem box12112_12_gram419_left_eq : splitChild? row12112Orientation.signs box12112_12_gram419_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram419_left := by decide +kernel

private def box12112_12_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram419_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram419_right : Option (Grid 12) := box12112_12_gram419_rightRows.map Grid.ofRows
private theorem box12112_12_gram419_right_eq : splitChild? row12112Orientation.signs box12112_12_gram419_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram419_right := by decide +kernel

private def box12112_12_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram419_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b372936271327283b263b37292717285b263753272838132))).map Grid.toRows)
private def box12112_12_gram420_run0 : Option (Grid 12) := box12112_12_gram420_run0Rows.map Grid.ofRows
private theorem box12112_12_gram420_run0_eq : (box12112_12_gram419_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b372936271327283b263b37292717285b263753272838132)) = box12112_12_gram420_run0 := by decide +kernel

private theorem box12112_12_gram420_run : box12112_12_gram419_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b372936271327283b263b37292717285b263753272838132) = box12112_12_gram420_run0 :=
  box12112_12_gram420_run0_eq

def box12112_12_gram420 : Tree 12 := .close 18 0x21b7b1a5a1949183b563b263b372936271327283b263b37292717285b263753272838132
private theorem box12112_12_gram420_checked : box12112_12_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram419_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram420_run (by decide +kernel)

private def box12112_12_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram419_right.bind (run row12112Orientation.signs 17 0x71b6b1a576b3b563b372b1726532713251325386b276a19476837283918286328132))).map Grid.toRows)
private def box12112_12_gram421_run0 : Option (Grid 12) := box12112_12_gram421_run0Rows.map Grid.ofRows
private theorem box12112_12_gram421_run0_eq : (box12112_12_gram419_right.bind (run row12112Orientation.signs 17 0x71b6b1a576b3b563b372b1726532713251325386b276a19476837283918286328132)) = box12112_12_gram421_run0 := by decide +kernel

private theorem box12112_12_gram421_run : box12112_12_gram419_right.bind (run row12112Orientation.signs 17 0x71b6b1a576b3b563b372b1726532713251325386b276a19476837283918286328132) = box12112_12_gram421_run0 :=
  box12112_12_gram421_run0_eq

def box12112_12_gram421 : Tree 12 := .close 17 0x71b6b1a576b3b563b372b1726532713251325386b276a19476837283918286328132
private theorem box12112_12_gram421_checked : box12112_12_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram419_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram421_run (by decide +kernel)

def box12112_12_gram419 : Tree 12 := .split 4 0x7285756376836132 2 8 (-124759481587752) box12112_12_gram420 box12112_12_gram421
private theorem box12112_12_gram419_checked : box12112_12_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram419_run box12112_12_gram419_left_eq box12112_12_gram419_right_eq box12112_12_gram420_checked box12112_12_gram421_checked

private def box12112_12_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram418_right.bind (run row12112Orientation.signs 32 0x51a4a1949183a1528152a2b1546151bab1a5b563b372a152b132a2b1b1a5a194b563b2639163b372b17293629271b263b37271327283b263b37272857563b263768365326132))).map Grid.toRows)
private def box12112_12_gram422_run0 : Option (Grid 12) := box12112_12_gram422_run0Rows.map Grid.ofRows
private theorem box12112_12_gram422_run0_eq : (box12112_12_gram418_right.bind (run row12112Orientation.signs 32 0x51a4a1949183a1528152a2b1546151bab1a5b563b372a152b132a2b1b1a5a194b563b2639163b372b17293629271b263b37271327283b263b37272857563b263768365326132)) = box12112_12_gram422_run0 := by decide +kernel

private def box12112_12_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram422_run0.bind (run row12112Orientation.signs 3 0x51a4a1949183))).map Grid.toRows)
private def box12112_12_gram422_run32 : Option (Grid 12) := box12112_12_gram422_run32Rows.map Grid.ofRows
private theorem box12112_12_gram422_run32_eq : (box12112_12_gram422_run0.bind (run row12112Orientation.signs 3 0x51a4a1949183)) = box12112_12_gram422_run32 := by decide +kernel

private theorem box12112_12_gram422_run : box12112_12_gram418_right.bind (run row12112Orientation.signs 35 0x51a4a1949183a1528152a2b1546151bab1a5b563b372a152b132a2b1b1a5a194b563b2639163b372b17293629271b263b37271327283b263b37272857563b263768365326132) = box12112_12_gram422_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51a4a1949183a1528152a2b1546151bab1a5b563b372a152b132a2b1b1a5a194b563b2639163b372b17293629271b263b37271327283b263b37272857563b263768365326132 box12112_12_gram422_run0_eq (box12112_12_gram422_run32_eq)

def box12112_12_gram422 : Tree 12 := .close 35 0x51a4a1949183a1528152a2b1546151bab1a5b563b372a152b132a2b1b1a5a194b563b2639163b372b17293629271b263b37271327283b263b37272857563b263768365326132
private theorem box12112_12_gram422_checked : box12112_12_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram418_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram422_run (by decide +kernel)

def box12112_12_gram418 : Tree 12 := .split 7 0xb162865281526532613251322130 3 6 (26281139228100) box12112_12_gram419 box12112_12_gram422
private theorem box12112_12_gram418_checked : box12112_12_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram417_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram418_run box12112_12_gram418_left_eq box12112_12_gram418_right_eq box12112_12_gram419_checked box12112_12_gram422_checked

private def box12112_12_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram417_right.bind (run row12112Orientation.signs 18 0x728575217285927175217283918371839362b16286528152813261325132927172302130))).map Grid.toRows)
private def box12112_12_gram423_run0 : Option (Grid 12) := box12112_12_gram423_run0Rows.map Grid.ofRows
private theorem box12112_12_gram423_run0_eq : (box12112_12_gram417_right.bind (run row12112Orientation.signs 18 0x728575217285927175217283918371839362b16286528152813261325132927172302130)) = box12112_12_gram423_run0 := by decide +kernel

private theorem box12112_12_gram423_run : box12112_12_gram417_right.bind (run row12112Orientation.signs 18 0x728575217285927175217283918371839362b16286528152813261325132927172302130) = box12112_12_gram423_run0 :=
  box12112_12_gram423_run0_eq

private def box12112_12_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram423_run0 0 0 3 6 (26281139228100) false).map Grid.toRows)
private def box12112_12_gram423_left : Option (Grid 12) := box12112_12_gram423_leftRows.map Grid.ofRows
private theorem box12112_12_gram423_left_eq : splitChild? row12112Orientation.signs box12112_12_gram423_run0 0 0 3 6 (26281139228100) false = box12112_12_gram423_left := by decide +kernel

private def box12112_12_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram423_run0 0 0 3 6 (26281139228100) true).map Grid.toRows)
private def box12112_12_gram423_right : Option (Grid 12) := box12112_12_gram423_rightRows.map Grid.ofRows
private theorem box12112_12_gram423_right_eq : splitChild? row12112Orientation.signs box12112_12_gram423_run0 0 0 3 6 (26281139228100) true = box12112_12_gram423_right := by decide +kernel

private def box12112_12_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram423_left.bind (run row12112Orientation.signs 32 0xb263b372b2637263b3727683b2637263b37286907683b26372638063b37286907683b26372638063b37286907683b263726380638690b387768380638690b860b06380638690b3878063869090717063a251b860a19476839183b06393629062863265326032))).map Grid.toRows)
private def box12112_12_gram424_run0 : Option (Grid 12) := box12112_12_gram424_run0Rows.map Grid.ofRows
private theorem box12112_12_gram424_run0_eq : (box12112_12_gram423_left.bind (run row12112Orientation.signs 32 0xb263b372b2637263b3727683b2637263b37286907683b26372638063b37286907683b26372638063b37286907683b263726380638690b387768380638690b860b06380638690b3878063869090717063a251b860a19476839183b06393629062863265326032)) = box12112_12_gram424_run0 := by decide +kernel

private def box12112_12_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram424_run0.bind (run row12112Orientation.signs 19 0xb263b372b2637263b3727683b2637263b37286907683b26372638063b37286907683b2637263))).map Grid.toRows)
private def box12112_12_gram424_run32 : Option (Grid 12) := box12112_12_gram424_run32Rows.map Grid.ofRows
private theorem box12112_12_gram424_run32_eq : (box12112_12_gram424_run0.bind (run row12112Orientation.signs 19 0xb263b372b2637263b3727683b2637263b37286907683b26372638063b37286907683b2637263)) = box12112_12_gram424_run32 := by decide +kernel

private theorem box12112_12_gram424_run : box12112_12_gram423_left.bind (run row12112Orientation.signs 51 0xb263b372b2637263b3727683b2637263b37286907683b26372638063b37286907683b26372638063b37286907683b263726380638690b387768380638690b860b06380638690b3878063869090717063a251b860a19476839183b06393629062863265326032) = box12112_12_gram424_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb263b372b2637263b3727683b2637263b37286907683b26372638063b37286907683b26372638063b37286907683b263726380638690b387768380638690b860b06380638690b3878063869090717063a251b860a19476839183b06393629062863265326032 box12112_12_gram424_run0_eq (box12112_12_gram424_run32_eq)

private def box12112_12_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram424_run32 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram424_left : Option (Grid 12) := box12112_12_gram424_leftRows.map Grid.ofRows
private theorem box12112_12_gram424_left_eq : splitChild? row12112Orientation.signs box12112_12_gram424_run32 0 0 2 8 (-124759481587752) false = box12112_12_gram424_left := by decide +kernel

private def box12112_12_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram424_run32 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram424_right : Option (Grid 12) := box12112_12_gram424_rightRows.map Grid.ofRows
private theorem box12112_12_gram424_right_eq : splitChild? row12112Orientation.signs box12112_12_gram424_run32 0 0 2 8 (-124759481587752) true = box12112_12_gram424_right := by decide +kernel

private def box12112_12_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram424_left.bind (run row12112Orientation.signs 19 0x6194648384914391869090869183806386929362906292719071928672839183718386328132))).map Grid.toRows)
private def box12112_12_gram425_run0 : Option (Grid 12) := box12112_12_gram425_run0Rows.map Grid.ofRows
private theorem box12112_12_gram425_run0_eq : (box12112_12_gram424_left.bind (run row12112Orientation.signs 19 0x6194648384914391869090869183806386929362906292719071928672839183718386328132)) = box12112_12_gram425_run0 := by decide +kernel

private theorem box12112_12_gram425_run : box12112_12_gram424_left.bind (run row12112Orientation.signs 19 0x6194648384914391869090869183806386929362906292719071928672839183718386328132) = box12112_12_gram425_run0 :=
  box12112_12_gram425_run0_eq

def box12112_12_gram425 : Tree 12 := .close 19 0x6194648384914391869090869183806386929362906292719071928672839183718386328132
private theorem box12112_12_gram425_checked : box12112_12_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram424_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram425_run (by decide +kernel)

private def box12112_12_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram424_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b372a2b19271b321b1a59183b563b263b372b1729362713292717283b263b3727285b263b3728132))).map Grid.toRows)
private def box12112_12_gram426_run0 : Option (Grid 12) := box12112_12_gram426_run0Rows.map Grid.ofRows
private theorem box12112_12_gram426_run0_eq : (box12112_12_gram424_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b372a2b19271b321b1a59183b563b263b372b1729362713292717283b263b3727285b263b3728132)) = box12112_12_gram426_run0 := by decide +kernel

private theorem box12112_12_gram426_run : box12112_12_gram424_right.bind (run row12112Orientation.signs 26 0x21b7b1a5a194b563b263a982b372a2b19271b321b1a59183b563b263b372b1729362713292717283b263b3727285b263b3728132) = box12112_12_gram426_run0 :=
  box12112_12_gram426_run0_eq

def box12112_12_gram426 : Tree 12 := .close 26 0x21b7b1a5a194b563b263a982b372a2b19271b321b1a59183b563b263b372b1729362713292717283b263b3727285b263b3728132
private theorem box12112_12_gram426_checked : box12112_12_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram424_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram426_run (by decide +kernel)

def box12112_12_gram424 : Tree 12 := .split 51 0xb263b372b2637263b3727683b2637263b37286907683b26372638063b37286907683b26372638063b37286907683b263726380638690b387768380638690b860b06380638690b3878063869090717063a251b860a19476839183b06393629062863265326032 2 8 (-124759481587752) box12112_12_gram425 box12112_12_gram426
private theorem box12112_12_gram424_checked : box12112_12_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram423_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram424_run box12112_12_gram424_left_eq box12112_12_gram424_right_eq box12112_12_gram425_checked box12112_12_gram426_checked

private def box12112_12_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram423_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326032))).map Grid.toRows)
private def box12112_12_gram427_run0 : Option (Grid 12) := box12112_12_gram427_run0Rows.map Grid.ofRows
private theorem box12112_12_gram427_run0_eq : (box12112_12_gram423_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326032)) = box12112_12_gram427_run0 := by decide +kernel

private theorem box12112_12_gram427_run : box12112_12_gram423_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326032) = box12112_12_gram427_run0 :=
  box12112_12_gram427_run0_eq

private def box12112_12_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram427_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram427_left : Option (Grid 12) := box12112_12_gram427_leftRows.map Grid.ofRows
private theorem box12112_12_gram427_left_eq : splitChild? row12112Orientation.signs box12112_12_gram427_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram427_left := by decide +kernel

private def box12112_12_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram427_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram427_right : Option (Grid 12) := box12112_12_gram427_rightRows.map Grid.ofRows
private theorem box12112_12_gram427_right_eq : splitChild? row12112Orientation.signs box12112_12_gram427_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram427_right := by decide +kernel

private def box12112_12_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram427_left.bind (run row12112Orientation.signs 32 0x543254b142b15461b521b421b480421051ba42a5b1a5a194b873b563b263b063a982b372b172a152a2b14031b321b1a57285b563b263b372b172849143919271a2517521b321b1a57285a194728391837183b563b263b372b17281528132))).map Grid.toRows)
private def box12112_12_gram428_run0 : Option (Grid 12) := box12112_12_gram428_run0Rows.map Grid.ofRows
private theorem box12112_12_gram428_run0_eq : (box12112_12_gram427_left.bind (run row12112Orientation.signs 32 0x543254b142b15461b521b421b480421051ba42a5b1a5a194b873b563b263b063a982b372b172a152a2b14031b321b1a57285b563b263b372b172849143919271a2517521b321b1a57285a194728391837183b563b263b372b17281528132)) = box12112_12_gram428_run0 := by decide +kernel

private def box12112_12_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram428_run0.bind (run row12112Orientation.signs 15 0x543254b142b15461b521b421b480421051ba42a5b1a5a194b873b563b263))).map Grid.toRows)
private def box12112_12_gram428_run32 : Option (Grid 12) := box12112_12_gram428_run32Rows.map Grid.ofRows
private theorem box12112_12_gram428_run32_eq : (box12112_12_gram428_run0.bind (run row12112Orientation.signs 15 0x543254b142b15461b521b421b480421051ba42a5b1a5a194b873b563b263)) = box12112_12_gram428_run32 := by decide +kernel

private theorem box12112_12_gram428_run : box12112_12_gram427_left.bind (run row12112Orientation.signs 47 0x543254b142b15461b521b421b480421051ba42a5b1a5a194b873b563b263b063a982b372b172a152a2b14031b321b1a57285b563b263b372b172849143919271a2517521b321b1a57285a194728391837183b563b263b372b17281528132) = box12112_12_gram428_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x543254b142b15461b521b421b480421051ba42a5b1a5a194b873b563b263b063a982b372b172a152a2b14031b321b1a57285b563b263b372b172849143919271a2517521b321b1a57285a194728391837183b563b263b372b17281528132 box12112_12_gram428_run0_eq (box12112_12_gram428_run32_eq)

def box12112_12_gram428 : Tree 12 := .close 47 0x543254b142b15461b521b421b480421051ba42a5b1a5a194b873b563b263b063a982b372b172a152a2b14031b321b1a57285b563b263b372b172849143919271a2517521b321b1a57285a194728391837183b563b263b372b17281528132
private theorem box12112_12_gram428_checked : box12112_12_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram427_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram428_run (by decide +kernel)

private def box12112_12_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram427_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b321b1a57283b563b3727285a19491838132))).map Grid.toRows)
private def box12112_12_gram429_run0 : Option (Grid 12) := box12112_12_gram429_run0Rows.map Grid.ofRows
private theorem box12112_12_gram429_run0_eq : (box12112_12_gram427_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b321b1a57283b563b3727285a19491838132)) = box12112_12_gram429_run0 := by decide +kernel

private theorem box12112_12_gram429_run : box12112_12_gram427_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b321b1a57283b563b3727285a19491838132) = box12112_12_gram429_run0 :=
  box12112_12_gram429_run0_eq

def box12112_12_gram429 : Tree 12 := .close 15 0x21b7b1a5b563b263b3727132b321b1a57283b563b3727285a19491838132
private theorem box12112_12_gram429_checked : box12112_12_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram427_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram429_run (by decide +kernel)

def box12112_12_gram427 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263936265326032 2 8 (-124759481587752) box12112_12_gram428 box12112_12_gram429
private theorem box12112_12_gram427_checked : box12112_12_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram423_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram427_run box12112_12_gram427_left_eq box12112_12_gram427_right_eq box12112_12_gram428_checked box12112_12_gram429_checked

def box12112_12_gram423 : Tree 12 := .split 18 0x728575217285927175217283918371839362b16286528152813261325132927172302130 3 6 (26281139228100) box12112_12_gram424 box12112_12_gram427
private theorem box12112_12_gram423_checked : box12112_12_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram417_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram423_run box12112_12_gram423_left_eq box12112_12_gram423_right_eq box12112_12_gram424_checked box12112_12_gram427_checked

def box12112_12_gram417 : Tree 12 := .split 0 0x0 2 3 (63264826445424) box12112_12_gram418 box12112_12_gram423
private theorem box12112_12_gram417_checked : box12112_12_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram417_run box12112_12_gram417_left_eq box12112_12_gram417_right_eq box12112_12_gram418_checked box12112_12_gram423_checked

def box12112_12_gram413 : Tree 12 := .split 0 0x0 2 8 (-136392300865727) box12112_12_gram414 box12112_12_gram417
private theorem box12112_12_gram413_checked : box12112_12_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram412_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram413_run box12112_12_gram413_left_eq box12112_12_gram413_right_eq box12112_12_gram414_checked box12112_12_gram417_checked

private def box12112_12_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram412_right.bind (run row12112Orientation.signs 3 0x7563b1657683))).map Grid.toRows)
private def box12112_12_gram430_run0 : Option (Grid 12) := box12112_12_gram430_run0Rows.map Grid.ofRows
private theorem box12112_12_gram430_run0_eq : (box12112_12_gram412_right.bind (run row12112Orientation.signs 3 0x7563b1657683)) = box12112_12_gram430_run0 := by decide +kernel

private theorem box12112_12_gram430_run : box12112_12_gram412_right.bind (run row12112Orientation.signs 3 0x7563b1657683) = box12112_12_gram430_run0 :=
  box12112_12_gram430_run0_eq

private def box12112_12_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram430_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram430_left : Option (Grid 12) := box12112_12_gram430_leftRows.map Grid.ofRows
private theorem box12112_12_gram430_left_eq : splitChild? row12112Orientation.signs box12112_12_gram430_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram430_left := by decide +kernel

private def box12112_12_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram430_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram430_right : Option (Grid 12) := box12112_12_gram430_rightRows.map Grid.ofRows
private theorem box12112_12_gram430_right_eq : splitChild? row12112Orientation.signs box12112_12_gram430_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram430_right := by decide +kernel

private def box12112_12_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram430_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283))).map Grid.toRows)
private def box12112_12_gram431_run0 : Option (Grid 12) := box12112_12_gram431_run0Rows.map Grid.ofRows
private theorem box12112_12_gram431_run0_eq : (box12112_12_gram430_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283)) = box12112_12_gram431_run0 := by decide +kernel

private theorem box12112_12_gram431_run : box12112_12_gram430_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283) = box12112_12_gram431_run0 :=
  box12112_12_gram431_run0_eq

private def box12112_12_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram431_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram431_left : Option (Grid 12) := box12112_12_gram431_leftRows.map Grid.ofRows
private theorem box12112_12_gram431_left_eq : splitChild? row12112Orientation.signs box12112_12_gram431_run0 0 0 2 3 (63264826445424) false = box12112_12_gram431_left := by decide +kernel

private def box12112_12_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram431_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram431_right : Option (Grid 12) := box12112_12_gram431_rightRows.map Grid.ofRows
private theorem box12112_12_gram431_right_eq : splitChild? row12112Orientation.signs box12112_12_gram431_run0 0 0 2 3 (63264826445424) true = box12112_12_gram431_right := by decide +kernel

private def box12112_12_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram431_left.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_12_gram432_run0 : Option (Grid 12) := box12112_12_gram432_run0Rows.map Grid.ofRows
private theorem box12112_12_gram432_run0_eq : (box12112_12_gram431_left.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130)) = box12112_12_gram432_run0 := by decide +kernel

private def box12112_12_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram432_run0.bind (run row12112Orientation.signs 1 0xb1a2))).map Grid.toRows)
private def box12112_12_gram432_run32 : Option (Grid 12) := box12112_12_gram432_run32Rows.map Grid.ofRows
private theorem box12112_12_gram432_run32_eq : (box12112_12_gram432_run0.bind (run row12112Orientation.signs 1 0xb1a2)) = box12112_12_gram432_run32 := by decide +kernel

private theorem box12112_12_gram432_run : box12112_12_gram431_left.bind (run row12112Orientation.signs 33 0xb1a2b172a1527132a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130) = box12112_12_gram432_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a2b172a1527132a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130 box12112_12_gram432_run0_eq (box12112_12_gram432_run32_eq)

def box12112_12_gram432 : Tree 12 := .close 33 0xb1a2b172a1527132a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b563b263b372b17291727521728572837183b263b372815275326532813251322130
private theorem box12112_12_gram432_checked : box12112_12_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram432_run (by decide +kernel)

private def box12112_12_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram431_right.bind (run row12112Orientation.signs 28 0x51baa1b7b1a5a194b563b372b172a941a721b263b372a172a2517285a194728391837183b263b37293628152753265328132513292712130))).map Grid.toRows)
private def box12112_12_gram433_run0 : Option (Grid 12) := box12112_12_gram433_run0Rows.map Grid.ofRows
private theorem box12112_12_gram433_run0_eq : (box12112_12_gram431_right.bind (run row12112Orientation.signs 28 0x51baa1b7b1a5a194b563b372b172a941a721b263b372a172a2517285a194728391837183b263b37293628152753265328132513292712130)) = box12112_12_gram433_run0 := by decide +kernel

private theorem box12112_12_gram433_run : box12112_12_gram431_right.bind (run row12112Orientation.signs 28 0x51baa1b7b1a5a194b563b372b172a941a721b263b372a172a2517285a194728391837183b263b37293628152753265328132513292712130) = box12112_12_gram433_run0 :=
  box12112_12_gram433_run0_eq

def box12112_12_gram433 : Tree 12 := .close 28 0x51baa1b7b1a5a194b563b372b172a941a721b263b372a172a2517285a194728391837183b263b37293628152753265328132513292712130
private theorem box12112_12_gram433_checked : box12112_12_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram431_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram433_run (by decide +kernel)

def box12112_12_gram431 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857283 2 3 (63264826445424) box12112_12_gram432 box12112_12_gram433
private theorem box12112_12_gram431_checked : box12112_12_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram430_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram431_run box12112_12_gram431_left_eq box12112_12_gram431_right_eq box12112_12_gram432_checked box12112_12_gram433_checked

private def box12112_12_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram430_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_12_gram434_run0 : Option (Grid 12) := box12112_12_gram434_run0Rows.map Grid.ofRows
private theorem box12112_12_gram434_run0_eq : (box12112_12_gram430_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_12_gram434_run0 := by decide +kernel

private theorem box12112_12_gram434_run : box12112_12_gram430_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_12_gram434_run0 :=
  box12112_12_gram434_run0_eq

private def box12112_12_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram434_run0 0 0 2 3 (63264826445424) false).map Grid.toRows)
private def box12112_12_gram434_left : Option (Grid 12) := box12112_12_gram434_leftRows.map Grid.ofRows
private theorem box12112_12_gram434_left_eq : splitChild? row12112Orientation.signs box12112_12_gram434_run0 0 0 2 3 (63264826445424) false = box12112_12_gram434_left := by decide +kernel

private def box12112_12_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram434_run0 0 0 2 3 (63264826445424) true).map Grid.toRows)
private def box12112_12_gram434_right : Option (Grid 12) := box12112_12_gram434_rightRows.map Grid.ofRows
private theorem box12112_12_gram434_right_eq : splitChild? row12112Orientation.signs box12112_12_gram434_run0 0 0 2 3 (63264826445424) true = box12112_12_gram434_right := by decide +kernel

private def box12112_12_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram434_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130))).map Grid.toRows)
private def box12112_12_gram435_run0 : Option (Grid 12) := box12112_12_gram435_run0Rows.map Grid.ofRows
private theorem box12112_12_gram435_run0_eq : (box12112_12_gram434_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130)) = box12112_12_gram435_run0 := by decide +kernel

private theorem box12112_12_gram435_run : box12112_12_gram434_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130) = box12112_12_gram435_run0 :=
  box12112_12_gram435_run0_eq

private def box12112_12_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram435_run0 0 0 3 6 (50268882868830) false).map Grid.toRows)
private def box12112_12_gram435_left : Option (Grid 12) := box12112_12_gram435_leftRows.map Grid.ofRows
private theorem box12112_12_gram435_left_eq : splitChild? row12112Orientation.signs box12112_12_gram435_run0 0 0 3 6 (50268882868830) false = box12112_12_gram435_left := by decide +kernel

private def box12112_12_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram435_run0 0 0 3 6 (50268882868830) true).map Grid.toRows)
private def box12112_12_gram435_right : Option (Grid 12) := box12112_12_gram435_rightRows.map Grid.ofRows
private theorem box12112_12_gram435_right_eq : splitChild? row12112Orientation.signs box12112_12_gram435_run0 0 0 3 6 (50268882868830) true = box12112_12_gram435_right := by decide +kernel

private def box12112_12_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram435_left.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5b563b263b372b17271327283b263b37272857563b2637263a1947683b37291626132))).map Grid.toRows)
private def box12112_12_gram436_run0 : Option (Grid 12) := box12112_12_gram436_run0Rows.map Grid.ofRows
private theorem box12112_12_gram436_run0_eq : (box12112_12_gram435_left.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5b563b263b372b17271327283b263b37272857563b2637263a1947683b37291626132)) = box12112_12_gram436_run0 := by decide +kernel

private theorem box12112_12_gram436_run : box12112_12_gram435_left.bind (run row12112Orientation.signs 22 0xb172713272b1b271b1a5b563b263b372b17271327283b263b37272857563b2637263a1947683b37291626132) = box12112_12_gram436_run0 :=
  box12112_12_gram436_run0_eq

def box12112_12_gram436 : Tree 12 := .close 22 0xb172713272b1b271b1a5b563b263b372b17271327283b263b37272857563b2637263a1947683b37291626132
private theorem box12112_12_gram436_checked : box12112_12_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram435_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram436_run (by decide +kernel)

private def box12112_12_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram435_right.bind (run row12112Orientation.signs 20 0x217371b2b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b372916265326132))).map Grid.toRows)
private def box12112_12_gram437_run0 : Option (Grid 12) := box12112_12_gram437_run0Rows.map Grid.ofRows
private theorem box12112_12_gram437_run0_eq : (box12112_12_gram435_right.bind (run row12112Orientation.signs 20 0x217371b2b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b372916265326132)) = box12112_12_gram437_run0 := by decide +kernel

private theorem box12112_12_gram437_run : box12112_12_gram435_right.bind (run row12112Orientation.signs 20 0x217371b2b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b372916265326132) = box12112_12_gram437_run0 :=
  box12112_12_gram437_run0_eq

def box12112_12_gram437 : Tree 12 := .close 20 0x217371b2b1a57283b563b2637263b372b321b1a57285a1947683b5637563b263b372916265326132
private theorem box12112_12_gram437_checked : box12112_12_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram437_run (by decide +kernel)

def box12112_12_gram435 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372728572837563b2636532513292712130 3 6 (50268882868830) box12112_12_gram436 box12112_12_gram437
private theorem box12112_12_gram435_checked : box12112_12_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram435_run box12112_12_gram435_left_eq box12112_12_gram435_right_eq box12112_12_gram436_checked box12112_12_gram437_checked

private def box12112_12_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram434_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130))).map Grid.toRows)
private def box12112_12_gram438_run0 : Option (Grid 12) := box12112_12_gram438_run0Rows.map Grid.ofRows
private theorem box12112_12_gram438_run0_eq : (box12112_12_gram434_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130)) = box12112_12_gram438_run0 := by decide +kernel

private theorem box12112_12_gram438_run : box12112_12_gram434_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130) = box12112_12_gram438_run0 :=
  box12112_12_gram438_run0_eq

private def box12112_12_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram438_run0 0 0 3 6 (50268882868830) false).map Grid.toRows)
private def box12112_12_gram438_left : Option (Grid 12) := box12112_12_gram438_leftRows.map Grid.ofRows
private theorem box12112_12_gram438_left_eq : splitChild? row12112Orientation.signs box12112_12_gram438_run0 0 0 3 6 (50268882868830) false = box12112_12_gram438_left := by decide +kernel

private def box12112_12_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram438_run0 0 0 3 6 (50268882868830) true).map Grid.toRows)
private def box12112_12_gram438_right : Option (Grid 12) := box12112_12_gram438_rightRows.map Grid.ofRows
private theorem box12112_12_gram438_right_eq : splitChild? row12112Orientation.signs box12112_12_gram438_run0 0 0 3 6 (50268882868830) true = box12112_12_gram438_right := by decide +kernel

private def box12112_12_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram438_left.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_12_gram439_run0 : Option (Grid 12) := box12112_12_gram439_run0Rows.map Grid.ofRows
private theorem box12112_12_gram439_run0_eq : (box12112_12_gram438_left.bind (run row12112Orientation.signs 1 0x9362)) = box12112_12_gram439_run0 := by decide +kernel

private theorem box12112_12_gram439_run : box12112_12_gram438_left.bind (run row12112Orientation.signs 1 0x9362) = box12112_12_gram439_run0 :=
  box12112_12_gram439_run0_eq

private def box12112_12_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram439_run0 0 0 2 8 (-124759481587752) false).map Grid.toRows)
private def box12112_12_gram439_left : Option (Grid 12) := box12112_12_gram439_leftRows.map Grid.ofRows
private theorem box12112_12_gram439_left_eq : splitChild? row12112Orientation.signs box12112_12_gram439_run0 0 0 2 8 (-124759481587752) false = box12112_12_gram439_left := by decide +kernel

private def box12112_12_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram439_run0 0 0 2 8 (-124759481587752) true).map Grid.toRows)
private def box12112_12_gram439_right : Option (Grid 12) := box12112_12_gram439_rightRows.map Grid.ofRows
private theorem box12112_12_gram439_right_eq : splitChild? row12112Orientation.signs box12112_12_gram439_run0 0 0 2 8 (-124759481587752) true = box12112_12_gram439_right := by decide +kernel

private def box12112_12_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram439_left.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a194728391837183b563b263b1728132))).map Grid.toRows)
private def box12112_12_gram440_run0 : Option (Grid 12) := box12112_12_gram440_run0Rows.map Grid.ofRows
private theorem box12112_12_gram440_run0_eq : (box12112_12_gram439_left.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a194728391837183b563b263b1728132)) = box12112_12_gram440_run0 := by decide +kernel

private theorem box12112_12_gram440_run : box12112_12_gram439_left.bind (run row12112Orientation.signs 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a194728391837183b563b263b1728132) = box12112_12_gram440_run0 :=
  box12112_12_gram440_run0_eq

def box12112_12_gram440 : Tree 12 := .close 20 0xb1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a194728391837183b563b263b1728132
private theorem box12112_12_gram440_checked : box12112_12_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram440_run (by decide +kernel)

private def box12112_12_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram439_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5b563b263b372b1727132a19472839183b263b3727285b2638132))).map Grid.toRows)
private def box12112_12_gram441_run0 : Option (Grid 12) := box12112_12_gram441_run0Rows.map Grid.ofRows
private theorem box12112_12_gram441_run0_eq : (box12112_12_gram439_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5b563b263b372b1727132a19472839183b263b3727285b2638132)) = box12112_12_gram441_run0 := by decide +kernel

private theorem box12112_12_gram441_run : box12112_12_gram439_right.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5b563b263b372b1727132a19472839183b263b3727285b2638132) = box12112_12_gram441_run0 :=
  box12112_12_gram441_run0_eq

def box12112_12_gram441 : Tree 12 := .close 19 0xb1a2a152a2b1a25151bab1a5b563b263b372b1727132a19472839183b263b3727285b2638132
private theorem box12112_12_gram441_checked : box12112_12_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram439_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram441_run (by decide +kernel)

def box12112_12_gram439 : Tree 12 := .split 1 0x9362 2 8 (-124759481587752) box12112_12_gram440 box12112_12_gram441
private theorem box12112_12_gram439_checked : box12112_12_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram439_run box12112_12_gram439_left_eq box12112_12_gram439_right_eq box12112_12_gram440_checked box12112_12_gram441_checked

private def box12112_12_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram438_right.bind (run row12112Orientation.signs 27 0xa1b2b1a2b172a152a2b1a25151bab1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132))).map Grid.toRows)
private def box12112_12_gram442_run0 : Option (Grid 12) := box12112_12_gram442_run0Rows.map Grid.ofRows
private theorem box12112_12_gram442_run0_eq : (box12112_12_gram438_right.bind (run row12112Orientation.signs 27 0xa1b2b1a2b172a152a2b1a25151bab1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132)) = box12112_12_gram442_run0 := by decide +kernel

private theorem box12112_12_gram442_run : box12112_12_gram438_right.bind (run row12112Orientation.signs 27 0xa1b2b1a2b172a152a2b1a25151bab1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132) = box12112_12_gram442_run0 :=
  box12112_12_gram442_run0_eq

def box12112_12_gram442 : Tree 12 := .close 27 0xa1b2b1a2b172a152a2b1a25151bab1a57285b5637563b263b372b172a152a2b1b321b1a5a1947683b563b263b372b172916265326132
private theorem box12112_12_gram442_checked : box12112_12_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram438_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram442_run (by decide +kernel)

def box12112_12_gram438 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285927175217285728371837563b26381526532813251322130 3 6 (50268882868830) box12112_12_gram439 box12112_12_gram442
private theorem box12112_12_gram438_checked : box12112_12_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram438_run box12112_12_gram438_left_eq box12112_12_gram438_right_eq box12112_12_gram439_checked box12112_12_gram442_checked

def box12112_12_gram434 : Tree 12 := .split 2 0x91727285 2 3 (63264826445424) box12112_12_gram435 box12112_12_gram438
private theorem box12112_12_gram434_checked : box12112_12_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram430_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram434_run box12112_12_gram434_left_eq box12112_12_gram434_right_eq box12112_12_gram435_checked box12112_12_gram438_checked

def box12112_12_gram430 : Tree 12 := .split 3 0x7563b1657683 2 8 (-136392300865727) box12112_12_gram431 box12112_12_gram434
private theorem box12112_12_gram430_checked : box12112_12_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram412_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram430_run box12112_12_gram430_left_eq box12112_12_gram430_right_eq box12112_12_gram431_checked box12112_12_gram434_checked

def box12112_12_gram412 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (38275011048465) box12112_12_gram413 box12112_12_gram430
theorem box12112_12_gram412_checked : box12112_12_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram392_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram412_run box12112_12_gram412_left_eq box12112_12_gram412_right_eq box12112_12_gram413_checked box12112_12_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

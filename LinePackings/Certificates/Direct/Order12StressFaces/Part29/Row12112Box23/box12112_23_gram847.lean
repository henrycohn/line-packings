module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram846_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_23_gram847_run0 : Option (Grid 12) := box12112_23_gram847_run0Rows.map Grid.ofRows
private theorem box12112_23_gram847_run0_eq : (box12112_23_gram846_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_23_gram847_run0 := by decide +kernel

private theorem box12112_23_gram847_run : box12112_23_gram846_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_23_gram847_run0 :=
  box12112_23_gram847_run0_eq

private def box12112_23_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram847_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram847_left : Option (Grid 12) := box12112_23_gram847_leftRows.map Grid.ofRows
private theorem box12112_23_gram847_left_eq : splitChild? row12112Orientation.signs box12112_23_gram847_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram847_left := by decide +kernel

private def box12112_23_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram847_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram847_right : Option (Grid 12) := box12112_23_gram847_rightRows.map Grid.ofRows
private theorem box12112_23_gram847_right_eq : splitChild? row12112Orientation.signs box12112_23_gram847_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram847_right := by decide +kernel

private theorem box12112_23_gram848_run : box12112_23_gram847_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram847_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram847_left

private def box12112_23_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram847_left 0 0 2 3 (74114424315408) false).map Grid.toRows)
private def box12112_23_gram848_left : Option (Grid 12) := box12112_23_gram848_leftRows.map Grid.ofRows
private theorem box12112_23_gram848_left_eq : splitChild? row12112Orientation.signs box12112_23_gram847_left 0 0 2 3 (74114424315408) false = box12112_23_gram848_left := by decide +kernel

private def box12112_23_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram847_left 0 0 2 3 (74114424315408) true).map Grid.toRows)
private def box12112_23_gram848_right : Option (Grid 12) := box12112_23_gram848_rightRows.map Grid.ofRows
private theorem box12112_23_gram848_right_eq : splitChild? row12112Orientation.signs box12112_23_gram847_left 0 0 2 3 (74114424315408) true = box12112_23_gram848_right := by decide +kernel

private def box12112_23_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram848_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130))).map Grid.toRows)
private def box12112_23_gram849_run0 : Option (Grid 12) := box12112_23_gram849_run0Rows.map Grid.ofRows
private theorem box12112_23_gram849_run0_eq : (box12112_23_gram848_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130)) = box12112_23_gram849_run0 := by decide +kernel

private theorem box12112_23_gram849_run : box12112_23_gram848_left.bind (run row12112Orientation.signs 5 0xb1628652653261322130) = box12112_23_gram849_run0 :=
  box12112_23_gram849_run0_eq

private def box12112_23_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram849_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram849_left : Option (Grid 12) := box12112_23_gram849_leftRows.map Grid.ofRows
private theorem box12112_23_gram849_left_eq : splitChild? row12112Orientation.signs box12112_23_gram849_run0 0 0 3 6 (30678468893283) false = box12112_23_gram849_left := by decide +kernel

private def box12112_23_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram849_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram849_right : Option (Grid 12) := box12112_23_gram849_rightRows.map Grid.ofRows
private theorem box12112_23_gram849_right_eq : splitChild? row12112Orientation.signs box12112_23_gram849_run0 0 0 3 6 (30678468893283) true = box12112_23_gram849_right := by decide +kernel

private def box12112_23_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram849_left.bind (run row12112Orientation.signs 3 0x768381636132))).map Grid.toRows)
private def box12112_23_gram850_run0 : Option (Grid 12) := box12112_23_gram850_run0Rows.map Grid.ofRows
private theorem box12112_23_gram850_run0_eq : (box12112_23_gram849_left.bind (run row12112Orientation.signs 3 0x768381636132)) = box12112_23_gram850_run0 := by decide +kernel

private theorem box12112_23_gram850_run : box12112_23_gram849_left.bind (run row12112Orientation.signs 3 0x768381636132) = box12112_23_gram850_run0 :=
  box12112_23_gram850_run0_eq

private def box12112_23_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram850_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram850_left : Option (Grid 12) := box12112_23_gram850_leftRows.map Grid.ofRows
private theorem box12112_23_gram850_left_eq : splitChild? row12112Orientation.signs box12112_23_gram850_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram850_left := by decide +kernel

private def box12112_23_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram850_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram850_right : Option (Grid 12) := box12112_23_gram850_rightRows.map Grid.ofRows
private theorem box12112_23_gram850_right_eq : splitChild? row12112Orientation.signs box12112_23_gram850_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram850_right := by decide +kernel

private def box12112_23_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram850_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b26372635382))).map Grid.toRows)
private def box12112_23_gram851_run0 : Option (Grid 12) := box12112_23_gram851_run0Rows.map Grid.ofRows
private theorem box12112_23_gram851_run0_eq : (box12112_23_gram850_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b26372635382)) = box12112_23_gram851_run0 := by decide +kernel

private theorem box12112_23_gram851_run : box12112_23_gram850_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b26372635382) = box12112_23_gram851_run0 :=
  box12112_23_gram851_run0_eq

private def box12112_23_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram851_run0 0 0 2 3 (66102324179917) false).map Grid.toRows)
private def box12112_23_gram851_left : Option (Grid 12) := box12112_23_gram851_leftRows.map Grid.ofRows
private theorem box12112_23_gram851_left_eq : splitChild? row12112Orientation.signs box12112_23_gram851_run0 0 0 2 3 (66102324179917) false = box12112_23_gram851_left := by decide +kernel

private def box12112_23_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram851_run0 0 0 2 3 (66102324179917) true).map Grid.toRows)
private def box12112_23_gram851_right : Option (Grid 12) := box12112_23_gram851_rightRows.map Grid.ofRows
private theorem box12112_23_gram851_right_eq : splitChild? row12112Orientation.signs box12112_23_gram851_run0 0 0 2 3 (66102324179917) true = box12112_23_gram851_right := by decide +kernel

private def box12112_23_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram851_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563918251826532b132813251322130))).map Grid.toRows)
private def box12112_23_gram852_run0 : Option (Grid 12) := box12112_23_gram852_run0Rows.map Grid.ofRows
private theorem box12112_23_gram852_run0_eq : (box12112_23_gram851_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563918251826532b132813251322130)) = box12112_23_gram852_run0 := by decide +kernel

private theorem box12112_23_gram852_run : box12112_23_gram851_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563918251826532b132813251322130) = box12112_23_gram852_run0 :=
  box12112_23_gram852_run0_eq

def box12112_23_gram852 : Tree 12 := .close 10 0xb1a5a194b563918251826532b132813251322130
private theorem box12112_23_gram852_checked : box12112_23_gram852.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram851_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram852_run (by decide +kernel)

private def box12112_23_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram851_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram853_run0 : Option (Grid 12) := box12112_23_gram853_run0Rows.map Grid.ofRows
private theorem box12112_23_gram853_run0_eq : (box12112_23_gram851_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563518293626532b1328132513292712130)) = box12112_23_gram853_run0 := by decide +kernel

private theorem box12112_23_gram853_run : box12112_23_gram851_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563518293626532b1328132513292712130) = box12112_23_gram853_run0 :=
  box12112_23_gram853_run0_eq

def box12112_23_gram853 : Tree 12 := .close 12 0xb1a5a1949183b563518293626532b1328132513292712130
private theorem box12112_23_gram853_checked : box12112_23_gram853.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram851_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram853_run (by decide +kernel)

def box12112_23_gram851 : Tree 12 := .split 8 0xb263b372b263b3727283b26372635382 2 3 (66102324179917) box12112_23_gram852 box12112_23_gram853
private theorem box12112_23_gram851_checked : box12112_23_gram851.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram850_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram851_run box12112_23_gram851_left_eq box12112_23_gram851_right_eq box12112_23_gram852_checked box12112_23_gram853_checked

private def box12112_23_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram850_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_23_gram854_run0 : Option (Grid 12) := box12112_23_gram854_run0Rows.map Grid.ofRows
private theorem box12112_23_gram854_run0_eq : (box12112_23_gram850_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_23_gram854_run0 := by decide +kernel

private theorem box12112_23_gram854_run : box12112_23_gram850_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_23_gram854_run0 :=
  box12112_23_gram854_run0_eq

def box12112_23_gram854 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_23_gram854_checked : box12112_23_gram854.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram850_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram854_run (by decide +kernel)

def box12112_23_gram850 : Tree 12 := .split 3 0x768381636132 2 8 (-105745263104633) box12112_23_gram851 box12112_23_gram854
private theorem box12112_23_gram850_checked : box12112_23_gram850.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram849_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram850_run box12112_23_gram850_left_eq box12112_23_gram850_right_eq box12112_23_gram851_checked box12112_23_gram854_checked

private def box12112_23_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram849_right.bind (run row12112Orientation.signs 32 0xa285b13240314310a8b5b3724031b873b863b563b26343b2b372425154969586b263b372653251325386b263b372653253869286b2638063b372863286738173b263b37276327132728372637683b26381638652653261326032))).map Grid.toRows)
private def box12112_23_gram855_run0 : Option (Grid 12) := box12112_23_gram855_run0Rows.map Grid.ofRows
private theorem box12112_23_gram855_run0_eq : (box12112_23_gram849_right.bind (run row12112Orientation.signs 32 0xa285b13240314310a8b5b3724031b873b863b563b26343b2b372425154969586b263b372653251325386b263b372653253869286b2638063b372863286738173b263b37276327132728372637683b26381638652653261326032)) = box12112_23_gram855_run0 := by decide +kernel

private def box12112_23_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram855_run0.bind (run row12112Orientation.signs 13 0xa285b13240314310a8b5b3724031b873b863b563b26343b2b372))).map Grid.toRows)
private def box12112_23_gram855_run32 : Option (Grid 12) := box12112_23_gram855_run32Rows.map Grid.ofRows
private theorem box12112_23_gram855_run32_eq : (box12112_23_gram855_run0.bind (run row12112Orientation.signs 13 0xa285b13240314310a8b5b3724031b873b863b563b26343b2b372)) = box12112_23_gram855_run32 := by decide +kernel

private theorem box12112_23_gram855_run : box12112_23_gram849_right.bind (run row12112Orientation.signs 45 0xa285b13240314310a8b5b3724031b873b863b563b26343b2b372425154969586b263b372653251325386b263b372653253869286b2638063b372863286738173b263b37276327132728372637683b26381638652653261326032) = box12112_23_gram855_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xa285b13240314310a8b5b3724031b873b863b563b26343b2b372425154969586b263b372653251325386b263b372653253869286b2638063b372863286738173b263b37276327132728372637683b26381638652653261326032 box12112_23_gram855_run0_eq (box12112_23_gram855_run32_eq)

private def box12112_23_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram855_run32 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram855_left : Option (Grid 12) := box12112_23_gram855_leftRows.map Grid.ofRows
private theorem box12112_23_gram855_left_eq : splitChild? row12112Orientation.signs box12112_23_gram855_run32 0 0 2 8 (-105745263104633) false = box12112_23_gram855_left := by decide +kernel

private def box12112_23_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram855_run32 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram855_right : Option (Grid 12) := box12112_23_gram855_rightRows.map Grid.ofRows
private theorem box12112_23_gram855_right_eq : splitChild? row12112Orientation.signs box12112_23_gram855_run32 0 0 2 8 (-105745263104633) true = box12112_23_gram855_right := by decide +kernel

private def box12112_23_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram855_left.bind (run row12112Orientation.signs 28 0x614343b26481843143214210429661946481408164514031648051ba5496b563b26343b2b372a152403164804310a1947283918251828132))).map Grid.toRows)
private def box12112_23_gram856_run0 : Option (Grid 12) := box12112_23_gram856_run0Rows.map Grid.ofRows
private theorem box12112_23_gram856_run0_eq : (box12112_23_gram855_left.bind (run row12112Orientation.signs 28 0x614343b26481843143214210429661946481408164514031648051ba5496b563b26343b2b372a152403164804310a1947283918251828132)) = box12112_23_gram856_run0 := by decide +kernel

private theorem box12112_23_gram856_run : box12112_23_gram855_left.bind (run row12112Orientation.signs 28 0x614343b26481843143214210429661946481408164514031648051ba5496b563b26343b2b372a152403164804310a1947283918251828132) = box12112_23_gram856_run0 :=
  box12112_23_gram856_run0_eq

def box12112_23_gram856 : Tree 12 := .close 28 0x614343b26481843143214210429661946481408164514031648051ba5496b563b26343b2b372a152403164804310a1947283918251828132
private theorem box12112_23_gram856_checked : box12112_23_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram855_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram856_run (by decide +kernel)

private def box12112_23_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram855_right.bind (run row12112Orientation.signs 30 0xb432428184614351825142513251b321213051bab3875496958653863286a186a8b5b1a5a6858465a194b863b5636582538291825182863281326480))).map Grid.toRows)
private def box12112_23_gram857_run0 : Option (Grid 12) := box12112_23_gram857_run0Rows.map Grid.ofRows
private theorem box12112_23_gram857_run0_eq : (box12112_23_gram855_right.bind (run row12112Orientation.signs 30 0xb432428184614351825142513251b321213051bab3875496958653863286a186a8b5b1a5a6858465a194b863b5636582538291825182863281326480)) = box12112_23_gram857_run0 := by decide +kernel

private theorem box12112_23_gram857_run : box12112_23_gram855_right.bind (run row12112Orientation.signs 30 0xb432428184614351825142513251b321213051bab3875496958653863286a186a8b5b1a5a6858465a194b863b5636582538291825182863281326480) = box12112_23_gram857_run0 :=
  box12112_23_gram857_run0_eq

def box12112_23_gram857 : Tree 12 := .close 30 0xb432428184614351825142513251b321213051bab3875496958653863286a186a8b5b1a5a6858465a194b863b5636582538291825182863281326480
private theorem box12112_23_gram857_checked : box12112_23_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram855_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram857_run (by decide +kernel)

def box12112_23_gram855 : Tree 12 := .split 45 0xa285b13240314310a8b5b3724031b873b863b563b26343b2b372425154969586b263b372653251325386b263b372653253869286b2638063b372863286738173b263b37276327132728372637683b26381638652653261326032 2 8 (-105745263104633) box12112_23_gram856 box12112_23_gram857
private theorem box12112_23_gram855_checked : box12112_23_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram849_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram855_run box12112_23_gram855_left_eq box12112_23_gram855_right_eq box12112_23_gram856_checked box12112_23_gram857_checked

def box12112_23_gram849 : Tree 12 := .split 5 0xb1628652653261322130 3 6 (30678468893283) box12112_23_gram850 box12112_23_gram855
private theorem box12112_23_gram849_checked : box12112_23_gram849.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram848_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram849_run box12112_23_gram849_left_eq box12112_23_gram849_right_eq box12112_23_gram850_checked box12112_23_gram855_checked

private def box12112_23_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram848_right.bind (run row12112Orientation.signs 7 0x92717283b1628652613251322130))).map Grid.toRows)
private def box12112_23_gram858_run0 : Option (Grid 12) := box12112_23_gram858_run0Rows.map Grid.ofRows
private theorem box12112_23_gram858_run0_eq : (box12112_23_gram848_right.bind (run row12112Orientation.signs 7 0x92717283b1628652613251322130)) = box12112_23_gram858_run0 := by decide +kernel

private theorem box12112_23_gram858_run : box12112_23_gram848_right.bind (run row12112Orientation.signs 7 0x92717283b1628652613251322130) = box12112_23_gram858_run0 :=
  box12112_23_gram858_run0_eq

private def box12112_23_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram858_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram858_left : Option (Grid 12) := box12112_23_gram858_leftRows.map Grid.ofRows
private theorem box12112_23_gram858_left_eq : splitChild? row12112Orientation.signs box12112_23_gram858_run0 0 0 3 6 (30678468893283) false = box12112_23_gram858_left := by decide +kernel

private def box12112_23_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram858_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram858_right : Option (Grid 12) := box12112_23_gram858_rightRows.map Grid.ofRows
private theorem box12112_23_gram858_right_eq : splitChild? row12112Orientation.signs box12112_23_gram858_run0 0 0 3 6 (30678468893283) true = box12112_23_gram858_right := by decide +kernel

private def box12112_23_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram858_left.bind (run row12112Orientation.signs 3 0x936290626032))).map Grid.toRows)
private def box12112_23_gram859_run0 : Option (Grid 12) := box12112_23_gram859_run0Rows.map Grid.ofRows
private theorem box12112_23_gram859_run0_eq : (box12112_23_gram858_left.bind (run row12112Orientation.signs 3 0x936290626032)) = box12112_23_gram859_run0 := by decide +kernel

private theorem box12112_23_gram859_run : box12112_23_gram858_left.bind (run row12112Orientation.signs 3 0x936290626032) = box12112_23_gram859_run0 :=
  box12112_23_gram859_run0_eq

private def box12112_23_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram859_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram859_left : Option (Grid 12) := box12112_23_gram859_leftRows.map Grid.ofRows
private theorem box12112_23_gram859_left_eq : splitChild? row12112Orientation.signs box12112_23_gram859_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram859_left := by decide +kernel

private def box12112_23_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram859_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram859_right : Option (Grid 12) := box12112_23_gram859_rightRows.map Grid.ofRows
private theorem box12112_23_gram859_right_eq : splitChild? row12112Orientation.signs box12112_23_gram859_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram859_right := by decide +kernel

private def box12112_23_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram859_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132))).map Grid.toRows)
private def box12112_23_gram860_run0 : Option (Grid 12) := box12112_23_gram860_run0Rows.map Grid.ofRows
private theorem box12112_23_gram860_run0_eq : (box12112_23_gram859_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132)) = box12112_23_gram860_run0 := by decide +kernel

private theorem box12112_23_gram860_run : box12112_23_gram859_left.bind (run row12112Orientation.signs 6 0x907170637683918386328132) = box12112_23_gram860_run0 :=
  box12112_23_gram860_run0_eq

private def box12112_23_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram860_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram860_left : Option (Grid 12) := box12112_23_gram860_leftRows.map Grid.ofRows
private theorem box12112_23_gram860_left_eq : splitChild? row12112Orientation.signs box12112_23_gram860_run0 0 0 2 3 (82126524450899) false = box12112_23_gram860_left := by decide +kernel

private def box12112_23_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram860_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram860_right : Option (Grid 12) := box12112_23_gram860_rightRows.map Grid.ofRows
private theorem box12112_23_gram860_right_eq : splitChild? row12112Orientation.signs box12112_23_gram860_run0 0 0 2 3 (82126524450899) true = box12112_23_gram860_right := by decide +kernel

private def box12112_23_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram860_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b3724321643042304210b2634063b3724031432142107283b2634253439154617285936265325132927175217285728391835382936281528132613251326032927175212130))).map Grid.toRows)
private def box12112_23_gram861_run0 : Option (Grid 12) := box12112_23_gram861_run0Rows.map Grid.ofRows
private theorem box12112_23_gram861_run0_eq : (box12112_23_gram860_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b3724321643042304210b2634063b3724031432142107283b2634253439154617285936265325132927175217285728391835382936281528132613251326032927175212130)) = box12112_23_gram861_run0 := by decide +kernel

private def box12112_23_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram861_run0.bind (run row12112Orientation.signs 6 0x42b3b2634263b37243216430))).map Grid.toRows)
private def box12112_23_gram861_run32 : Option (Grid 12) := box12112_23_gram861_run32Rows.map Grid.ofRows
private theorem box12112_23_gram861_run32_eq : (box12112_23_gram861_run0.bind (run row12112Orientation.signs 6 0x42b3b2634263b37243216430)) = box12112_23_gram861_run32 := by decide +kernel

private theorem box12112_23_gram861_run : box12112_23_gram860_left.bind (run row12112Orientation.signs 38 0x42b3b2634263b3724321643042304210b2634063b3724031432142107283b2634253439154617285936265325132927175217285728391835382936281528132613251326032927175212130) = box12112_23_gram861_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x42b3b2634263b3724321643042304210b2634063b3724031432142107283b2634253439154617285936265325132927175217285728391835382936281528132613251326032927175212130 box12112_23_gram861_run0_eq (box12112_23_gram861_run32_eq)

def box12112_23_gram861 : Tree 12 := .close 38 0x42b3b2634263b3724321643042304210b2634063b3724031432142107283b2634253439154617285936265325132927175217285728391835382936281528132613251326032927175212130
private theorem box12112_23_gram861_checked : box12112_23_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram860_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram861_run (by decide +kernel)

private def box12112_23_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram860_right.bind (run row12112Orientation.signs 24 0x916464916430918393624031432192864391927142518690421072839183936290628632813261325132603292712130))).map Grid.toRows)
private def box12112_23_gram862_run0 : Option (Grid 12) := box12112_23_gram862_run0Rows.map Grid.ofRows
private theorem box12112_23_gram862_run0_eq : (box12112_23_gram860_right.bind (run row12112Orientation.signs 24 0x916464916430918393624031432192864391927142518690421072839183936290628632813261325132603292712130)) = box12112_23_gram862_run0 := by decide +kernel

private theorem box12112_23_gram862_run : box12112_23_gram860_right.bind (run row12112Orientation.signs 24 0x916464916430918393624031432192864391927142518690421072839183936290628632813261325132603292712130) = box12112_23_gram862_run0 :=
  box12112_23_gram862_run0_eq

def box12112_23_gram862 : Tree 12 := .close 24 0x916464916430918393624031432192864391927142518690421072839183936290628632813261325132603292712130
private theorem box12112_23_gram862_checked : box12112_23_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram860_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram862_run (by decide +kernel)

def box12112_23_gram860 : Tree 12 := .split 6 0x907170637683918386328132 2 3 (82126524450899) box12112_23_gram861 box12112_23_gram862
private theorem box12112_23_gram860_checked : box12112_23_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram859_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram860_run box12112_23_gram860_left_eq box12112_23_gram860_right_eq box12112_23_gram861_checked box12112_23_gram862_checked

private def box12112_23_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram859_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b26372837263768386528152653251325382))).map Grid.toRows)
private def box12112_23_gram863_run0 : Option (Grid 12) := box12112_23_gram863_run0Rows.map Grid.ofRows
private theorem box12112_23_gram863_run0_eq : (box12112_23_gram859_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b26372837263768386528152653251325382)) = box12112_23_gram863_run0 := by decide +kernel

private theorem box12112_23_gram863_run : box12112_23_gram859_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b26372837263768386528152653251325382) = box12112_23_gram863_run0 :=
  box12112_23_gram863_run0_eq

private def box12112_23_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram863_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram863_left : Option (Grid 12) := box12112_23_gram863_leftRows.map Grid.ofRows
private theorem box12112_23_gram863_left_eq : splitChild? row12112Orientation.signs box12112_23_gram863_run0 0 0 2 3 (82126524450899) false = box12112_23_gram863_left := by decide +kernel

private def box12112_23_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram863_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram863_right : Option (Grid 12) := box12112_23_gram863_rightRows.map Grid.ofRows
private theorem box12112_23_gram863_right_eq : splitChild? row12112Orientation.signs box12112_23_gram863_run0 0 0 2 3 (82126524450899) true = box12112_23_gram863_right := by decide +kernel

private def box12112_23_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram863_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b263538291825182b372813251322130))).map Grid.toRows)
private def box12112_23_gram864_run0 : Option (Grid 12) := box12112_23_gram864_run0Rows.map Grid.ofRows
private theorem box12112_23_gram864_run0_eq : (box12112_23_gram863_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b263538291825182b372813251322130)) = box12112_23_gram864_run0 := by decide +kernel

private theorem box12112_23_gram864_run : box12112_23_gram863_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b563b263538291825182b372813251322130) = box12112_23_gram864_run0 :=
  box12112_23_gram864_run0_eq

def box12112_23_gram864 : Tree 12 := .close 14 0x21b7b1a5a19472837183b563b263538291825182b372813251322130
private theorem box12112_23_gram864_checked : box12112_23_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram863_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram864_run (by decide +kernel)

private def box12112_23_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram863_right.bind (run row12112Orientation.signs 24 0x873272b1b271825151bab1a5a19491837183b563b263658253825182b372b17293628632653281327132513292712130))).map Grid.toRows)
private def box12112_23_gram865_run0 : Option (Grid 12) := box12112_23_gram865_run0Rows.map Grid.ofRows
private theorem box12112_23_gram865_run0_eq : (box12112_23_gram863_right.bind (run row12112Orientation.signs 24 0x873272b1b271825151bab1a5a19491837183b563b263658253825182b372b17293628632653281327132513292712130)) = box12112_23_gram865_run0 := by decide +kernel

private theorem box12112_23_gram865_run : box12112_23_gram863_right.bind (run row12112Orientation.signs 24 0x873272b1b271825151bab1a5a19491837183b563b263658253825182b372b17293628632653281327132513292712130) = box12112_23_gram865_run0 :=
  box12112_23_gram865_run0_eq

def box12112_23_gram865 : Tree 12 := .close 24 0x873272b1b271825151bab1a5a19491837183b563b263658253825182b372b17293628632653281327132513292712130
private theorem box12112_23_gram865_checked : box12112_23_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram863_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram865_run (by decide +kernel)

def box12112_23_gram863 : Tree 12 := .split 15 0xb263b372b263b372b263b372b26372837263768386528152653251325382 2 3 (82126524450899) box12112_23_gram864 box12112_23_gram865
private theorem box12112_23_gram863_checked : box12112_23_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram859_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram863_run box12112_23_gram863_left_eq box12112_23_gram863_right_eq box12112_23_gram864_checked box12112_23_gram865_checked

def box12112_23_gram859 : Tree 12 := .split 3 0x936290626032 2 8 (-105745263104633) box12112_23_gram860 box12112_23_gram863
private theorem box12112_23_gram859_checked : box12112_23_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram858_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram859_run box12112_23_gram859_left_eq box12112_23_gram859_right_eq box12112_23_gram860_checked box12112_23_gram863_checked

private theorem box12112_23_gram866_run : box12112_23_gram858_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram858_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram858_right

private def box12112_23_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram858_right 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram866_left : Option (Grid 12) := box12112_23_gram866_leftRows.map Grid.ofRows
private theorem box12112_23_gram866_left_eq : splitChild? row12112Orientation.signs box12112_23_gram858_right 0 0 2 8 (-105745263104633) false = box12112_23_gram866_left := by decide +kernel

private def box12112_23_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram858_right 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram866_right : Option (Grid 12) := box12112_23_gram866_rightRows.map Grid.ofRows
private theorem box12112_23_gram866_right_eq : splitChild? row12112Orientation.signs box12112_23_gram858_right 0 0 2 8 (-105745263104633) true = box12112_23_gram866_right := by decide +kernel

private def box12112_23_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram866_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_23_gram867_run0 : Option (Grid 12) := box12112_23_gram867_run0Rows.map Grid.ofRows
private theorem box12112_23_gram867_run0_eq : (box12112_23_gram866_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_23_gram867_run0 := by decide +kernel

private theorem box12112_23_gram867_run : box12112_23_gram866_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_23_gram867_run0 :=
  box12112_23_gram867_run0_eq

private def box12112_23_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram867_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram867_left : Option (Grid 12) := box12112_23_gram867_leftRows.map Grid.ofRows
private theorem box12112_23_gram867_left_eq : splitChild? row12112Orientation.signs box12112_23_gram867_run0 0 0 2 3 (82126524450899) false = box12112_23_gram867_left := by decide +kernel

private def box12112_23_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram867_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram867_right : Option (Grid 12) := box12112_23_gram867_rightRows.map Grid.ofRows
private theorem box12112_23_gram867_right_eq : splitChild? row12112Orientation.signs box12112_23_gram867_run0 0 0 2 3 (82126524450899) true = box12112_23_gram867_right := by decide +kernel

private def box12112_23_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram867_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372643243214210b263b3724031432142104285728343915461728593626532513292717521728572839183b2635382936281326132927175212130))).map Grid.toRows)
private def box12112_23_gram868_run0 : Option (Grid 12) := box12112_23_gram868_run0Rows.map Grid.ofRows
private theorem box12112_23_gram868_run0_eq : (box12112_23_gram867_left.bind (run row12112Orientation.signs 32 0x42b3b2634263b372643243214210b263b3724031432142104285728343915461728593626532513292717521728572839183b2635382936281326132927175212130)) = box12112_23_gram868_run0 := by decide +kernel

private def box12112_23_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram868_run0.bind (run row12112Orientation.signs 1 0x42b3))).map Grid.toRows)
private def box12112_23_gram868_run32 : Option (Grid 12) := box12112_23_gram868_run32Rows.map Grid.ofRows
private theorem box12112_23_gram868_run32_eq : (box12112_23_gram868_run0.bind (run row12112Orientation.signs 1 0x42b3)) = box12112_23_gram868_run32 := by decide +kernel

private theorem box12112_23_gram868_run : box12112_23_gram867_left.bind (run row12112Orientation.signs 33 0x42b3b2634263b372643243214210b263b3724031432142104285728343915461728593626532513292717521728572839183b2635382936281326132927175212130) = box12112_23_gram868_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x42b3b2634263b372643243214210b263b3724031432142104285728343915461728593626532513292717521728572839183b2635382936281326132927175212130 box12112_23_gram868_run0_eq (box12112_23_gram868_run32_eq)

def box12112_23_gram868 : Tree 12 := .close 33 0x42b3b2634263b372643243214210b263b3724031432142104285728343915461728593626532513292717521728572839183b2635382936281326132927175212130
private theorem box12112_23_gram868_checked : box12112_23_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram867_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram868_run (by decide +kernel)

private def box12112_23_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram867_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130))).map Grid.toRows)
private def box12112_23_gram869_run0 : Option (Grid 12) := box12112_23_gram869_run0Rows.map Grid.ofRows
private theorem box12112_23_gram869_run0_eq : (box12112_23_gram867_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130)) = box12112_23_gram869_run0 := by decide +kernel

private theorem box12112_23_gram869_run : box12112_23_gram867_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130) = box12112_23_gram869_run0 :=
  box12112_23_gram869_run0_eq

def box12112_23_gram869 : Tree 12 := .close 13 0x6194643040314321439142109183425393628132603292712130
private theorem box12112_23_gram869_checked : box12112_23_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram867_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram869_run (by decide +kernel)

def box12112_23_gram867 : Tree 12 := .split 1 0x7285 2 3 (82126524450899) box12112_23_gram868 box12112_23_gram869
private theorem box12112_23_gram867_checked : box12112_23_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram866_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram867_run box12112_23_gram867_left_eq box12112_23_gram867_right_eq box12112_23_gram868_checked box12112_23_gram869_checked

private def box12112_23_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram866_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3727283b26372818132815251325382))).map Grid.toRows)
private def box12112_23_gram870_run0 : Option (Grid 12) := box12112_23_gram870_run0Rows.map Grid.ofRows
private theorem box12112_23_gram870_run0_eq : (box12112_23_gram866_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3727283b26372818132815251325382)) = box12112_23_gram870_run0 := by decide +kernel

private theorem box12112_23_gram870_run : box12112_23_gram866_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3727283b26372818132815251325382) = box12112_23_gram870_run0 :=
  box12112_23_gram870_run0_eq

private def box12112_23_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram870_run0 0 0 2 3 (82126524450899) false).map Grid.toRows)
private def box12112_23_gram870_left : Option (Grid 12) := box12112_23_gram870_leftRows.map Grid.ofRows
private theorem box12112_23_gram870_left_eq : splitChild? row12112Orientation.signs box12112_23_gram870_run0 0 0 2 3 (82126524450899) false = box12112_23_gram870_left := by decide +kernel

private def box12112_23_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram870_run0 0 0 2 3 (82126524450899) true).map Grid.toRows)
private def box12112_23_gram870_right : Option (Grid 12) := box12112_23_gram870_rightRows.map Grid.ofRows
private theorem box12112_23_gram870_right_eq : splitChild? row12112Orientation.signs box12112_23_gram870_run0 0 0 2 3 (82126524450899) true = box12112_23_gram870_right := by decide +kernel

private def box12112_23_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram870_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b56391825182b3726532b1328132))).map Grid.toRows)
private def box12112_23_gram871_run0 : Option (Grid 12) := box12112_23_gram871_run0Rows.map Grid.ofRows
private theorem box12112_23_gram871_run0_eq : (box12112_23_gram870_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b56391825182b3726532b1328132)) = box12112_23_gram871_run0 := by decide +kernel

private theorem box12112_23_gram871_run : box12112_23_gram870_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a19472837183b56391825182b3726532b1328132) = box12112_23_gram871_run0 :=
  box12112_23_gram871_run0_eq

def box12112_23_gram871 : Tree 12 := .close 12 0x21b7b1a5a19472837183b56391825182b3726532b1328132
private theorem box12112_23_gram871_checked : box12112_23_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram870_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram871_run (by decide +kernel)

private def box12112_23_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram870_right.bind (run row12112Orientation.signs 20 0xb372b36272b1b271b1a5a194728391837183b56353825182b372b172936265328132513292712130))).map Grid.toRows)
private def box12112_23_gram872_run0 : Option (Grid 12) := box12112_23_gram872_run0Rows.map Grid.ofRows
private theorem box12112_23_gram872_run0_eq : (box12112_23_gram870_right.bind (run row12112Orientation.signs 20 0xb372b36272b1b271b1a5a194728391837183b56353825182b372b172936265328132513292712130)) = box12112_23_gram872_run0 := by decide +kernel

private theorem box12112_23_gram872_run : box12112_23_gram870_right.bind (run row12112Orientation.signs 20 0xb372b36272b1b271b1a5a194728391837183b56353825182b372b172936265328132513292712130) = box12112_23_gram872_run0 :=
  box12112_23_gram872_run0_eq

def box12112_23_gram872 : Tree 12 := .close 20 0xb372b36272b1b271b1a5a194728391837183b56353825182b372b172936265328132513292712130
private theorem box12112_23_gram872_checked : box12112_23_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram870_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram872_run (by decide +kernel)

def box12112_23_gram870 : Tree 12 := .split 13 0xb263b372b263b372b263b3727283b26372818132815251325382 2 3 (82126524450899) box12112_23_gram871 box12112_23_gram872
private theorem box12112_23_gram870_checked : box12112_23_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram866_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram870_run box12112_23_gram870_left_eq box12112_23_gram870_right_eq box12112_23_gram871_checked box12112_23_gram872_checked

def box12112_23_gram866 : Tree 12 := .split 0 0x0 2 8 (-105745263104633) box12112_23_gram867 box12112_23_gram870
private theorem box12112_23_gram866_checked : box12112_23_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram858_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram866_run box12112_23_gram866_left_eq box12112_23_gram866_right_eq box12112_23_gram867_checked box12112_23_gram870_checked

def box12112_23_gram858 : Tree 12 := .split 7 0x92717283b1628652613251322130 3 6 (30678468893283) box12112_23_gram859 box12112_23_gram866
private theorem box12112_23_gram858_checked : box12112_23_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram848_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram858_run box12112_23_gram858_left_eq box12112_23_gram858_right_eq box12112_23_gram859_checked box12112_23_gram866_checked

def box12112_23_gram848 : Tree 12 := .split 0 0x0 2 3 (74114424315408) box12112_23_gram849 box12112_23_gram858
private theorem box12112_23_gram848_checked : box12112_23_gram848.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram847_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram848_run box12112_23_gram848_left_eq box12112_23_gram848_right_eq box12112_23_gram849_checked box12112_23_gram858_checked

private def box12112_23_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram847_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_23_gram873_run0 : Option (Grid 12) := box12112_23_gram873_run0Rows.map Grid.ofRows
private theorem box12112_23_gram873_run0_eq : (box12112_23_gram847_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram873_run0 := by decide +kernel

private theorem box12112_23_gram873_run : box12112_23_gram847_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram873_run0 :=
  box12112_23_gram873_run0_eq

private def box12112_23_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram873_run0 0 0 2 3 (74114424315408) false).map Grid.toRows)
private def box12112_23_gram873_left : Option (Grid 12) := box12112_23_gram873_leftRows.map Grid.ofRows
private theorem box12112_23_gram873_left_eq : splitChild? row12112Orientation.signs box12112_23_gram873_run0 0 0 2 3 (74114424315408) false = box12112_23_gram873_left := by decide +kernel

private def box12112_23_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram873_run0 0 0 2 3 (74114424315408) true).map Grid.toRows)
private def box12112_23_gram873_right : Option (Grid 12) := box12112_23_gram873_rightRows.map Grid.ofRows
private theorem box12112_23_gram873_right_eq : splitChild? row12112Orientation.signs box12112_23_gram873_run0 0 0 2 3 (74114424315408) true = box12112_23_gram873_right := by decide +kernel

private def box12112_23_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram873_left.bind (run row12112Orientation.signs 16 0x6194918464838632438184618621618381636382918261828652653281322130))).map Grid.toRows)
private def box12112_23_gram874_run0 : Option (Grid 12) := box12112_23_gram874_run0Rows.map Grid.ofRows
private theorem box12112_23_gram874_run0_eq : (box12112_23_gram873_left.bind (run row12112Orientation.signs 16 0x6194918464838632438184618621618381636382918261828652653281322130)) = box12112_23_gram874_run0 := by decide +kernel

private theorem box12112_23_gram874_run : box12112_23_gram873_left.bind (run row12112Orientation.signs 16 0x6194918464838632438184618621618381636382918261828652653281322130) = box12112_23_gram874_run0 :=
  box12112_23_gram874_run0_eq

def box12112_23_gram874 : Tree 12 := .close 16 0x6194918464838632438184618621618381636382918261828652653281322130
private theorem box12112_23_gram874_checked : box12112_23_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram873_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram874_run (by decide +kernel)

private def box12112_23_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram873_right.bind (run row12112Orientation.signs 32 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b2638652813261322130))).map Grid.toRows)
private def box12112_23_gram875_run0 : Option (Grid 12) := box12112_23_gram875_run0Rows.map Grid.ofRows
private theorem box12112_23_gram875_run0_eq : (box12112_23_gram873_right.bind (run row12112Orientation.signs 32 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b2638652813261322130)) = box12112_23_gram875_run0 := by decide +kernel

private def box12112_23_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram875_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532))).map Grid.toRows)
private def box12112_23_gram875_run32 : Option (Grid 12) := box12112_23_gram875_run32Rows.map Grid.ofRows
private theorem box12112_23_gram875_run32_eq : (box12112_23_gram875_run0.bind (run row12112Orientation.signs 15 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532)) = box12112_23_gram875_run32 := by decide +kernel

private theorem box12112_23_gram875_run : box12112_23_gram873_right.bind (run row12112Orientation.signs 47 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b2638652813261322130) = box12112_23_gram875_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b2638652813261322130 box12112_23_gram875_run0_eq (box12112_23_gram875_run32_eq)

private def box12112_23_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram875_run32 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram875_left : Option (Grid 12) := box12112_23_gram875_leftRows.map Grid.ofRows
private theorem box12112_23_gram875_left_eq : splitChild? row12112Orientation.signs box12112_23_gram875_run32 0 0 3 6 (30678468893283) false = box12112_23_gram875_left := by decide +kernel

private def box12112_23_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram875_run32 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram875_right : Option (Grid 12) := box12112_23_gram875_rightRows.map Grid.ofRows
private theorem box12112_23_gram875_right_eq : splitChild? row12112Orientation.signs box12112_23_gram875_run32 0 0 3 6 (30678468893283) true = box12112_23_gram875_right := by decide +kernel

private def box12112_23_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram875_left.bind (run row12112Orientation.signs 31 0x43626432428184314321431042104081403143b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863816365326132))).map Grid.toRows)
private def box12112_23_gram876_run0 : Option (Grid 12) := box12112_23_gram876_run0Rows.map Grid.ofRows
private theorem box12112_23_gram876_run0_eq : (box12112_23_gram875_left.bind (run row12112Orientation.signs 31 0x43626432428184314321431042104081403143b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863816365326132)) = box12112_23_gram876_run0 := by decide +kernel

private theorem box12112_23_gram876_run : box12112_23_gram875_left.bind (run row12112Orientation.signs 31 0x43626432428184314321431042104081403143b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863816365326132) = box12112_23_gram876_run0 :=
  box12112_23_gram876_run0_eq

def box12112_23_gram876 : Tree 12 := .close 31 0x43626432428184314321431042104081403143b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863816365326132
private theorem box12112_23_gram876_checked : box12112_23_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram875_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram876_run (by decide +kernel)

private def box12112_23_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram875_right.bind (run row12112Orientation.signs 20 0x324142a543b24251a2b8b38754969586a8b5b873b863b563b26365325132b3875386b873b8638632))).map Grid.toRows)
private def box12112_23_gram877_run0 : Option (Grid 12) := box12112_23_gram877_run0Rows.map Grid.ofRows
private theorem box12112_23_gram877_run0_eq : (box12112_23_gram875_right.bind (run row12112Orientation.signs 20 0x324142a543b24251a2b8b38754969586a8b5b873b863b563b26365325132b3875386b873b8638632)) = box12112_23_gram877_run0 := by decide +kernel

private theorem box12112_23_gram877_run : box12112_23_gram875_right.bind (run row12112Orientation.signs 20 0x324142a543b24251a2b8b38754969586a8b5b873b863b563b26365325132b3875386b873b8638632) = box12112_23_gram877_run0 :=
  box12112_23_gram877_run0_eq

def box12112_23_gram877 : Tree 12 := .close 20 0x324142a543b24251a2b8b38754969586a8b5b873b863b563b26365325132b3875386b873b8638632
private theorem box12112_23_gram877_checked : box12112_23_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram875_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram877_run (by decide +kernel)

def box12112_23_gram875 : Tree 12 := .split 47 0xb387b873b832b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b873b263b832b387b873b863b263b3875386b873b863b387b873b863b3727283b263b3728632728186217283b2638652813261322130 3 6 (30678468893283) box12112_23_gram876 box12112_23_gram877
private theorem box12112_23_gram875_checked : box12112_23_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram873_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram875_run box12112_23_gram875_left_eq box12112_23_gram875_right_eq box12112_23_gram876_checked box12112_23_gram877_checked

def box12112_23_gram873 : Tree 12 := .split 1 0x4285 2 3 (74114424315408) box12112_23_gram874 box12112_23_gram875
private theorem box12112_23_gram873_checked : box12112_23_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram847_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram873_run box12112_23_gram873_left_eq box12112_23_gram873_right_eq box12112_23_gram874_checked box12112_23_gram875_checked

def box12112_23_gram847 : Tree 12 := .split 4 0x5120506365326032 2 8 (-94359057447180) box12112_23_gram848 box12112_23_gram873
theorem box12112_23_gram847_checked : box12112_23_gram847.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram846_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram847_run box12112_23_gram847_left_eq box12112_23_gram847_right_eq box12112_23_gram848_checked box12112_23_gram873_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

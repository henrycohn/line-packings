module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_22_gram567_run : box12112_22_gram566_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram566_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram566_left

private def box12112_22_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram566_left 0 0 3 6 (42124539886282) false).map Grid.toRows)
private def box12112_22_gram567_left : Option (Grid 12) := box12112_22_gram567_leftRows.map Grid.ofRows
private theorem box12112_22_gram567_left_eq : splitChild? row12112Orientation.signs box12112_22_gram566_left 0 0 3 6 (42124539886282) false = box12112_22_gram567_left := by decide +kernel

private def box12112_22_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram566_left 0 0 3 6 (42124539886282) true).map Grid.toRows)
private def box12112_22_gram567_right : Option (Grid 12) := box12112_22_gram567_rightRows.map Grid.ofRows
private theorem box12112_22_gram567_right_eq : splitChild? row12112Orientation.signs box12112_22_gram566_left 0 0 3 6 (42124539886282) true = box12112_22_gram567_right := by decide +kernel

private theorem box12112_22_gram568_run : box12112_22_gram567_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram567_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram567_left

private def box12112_22_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram567_left 0 0 2 8 (-185218842860348) false).map Grid.toRows)
private def box12112_22_gram568_left : Option (Grid 12) := box12112_22_gram568_leftRows.map Grid.ofRows
private theorem box12112_22_gram568_left_eq : splitChild? row12112Orientation.signs box12112_22_gram567_left 0 0 2 8 (-185218842860348) false = box12112_22_gram568_left := by decide +kernel

private def box12112_22_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram567_left 0 0 2 8 (-185218842860348) true).map Grid.toRows)
private def box12112_22_gram568_right : Option (Grid 12) := box12112_22_gram568_rightRows.map Grid.ofRows
private theorem box12112_22_gram568_right_eq : splitChild? row12112Orientation.signs box12112_22_gram567_left 0 0 2 8 (-185218842860348) true = box12112_22_gram568_right := by decide +kernel

private def box12112_22_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram568_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram569_run0 : Option (Grid 12) := box12112_22_gram569_run0Rows.map Grid.ofRows
private theorem box12112_22_gram569_run0_eq : (box12112_22_gram568_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram569_run0 := by decide +kernel

private theorem box12112_22_gram569_run : box12112_22_gram568_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram569_run0 :=
  box12112_22_gram569_run0_eq

def box12112_22_gram569 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram569_checked : box12112_22_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram568_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram569_run (by decide +kernel)

private theorem box12112_22_gram570_run : box12112_22_gram568_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram568_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram568_right

private def box12112_22_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram568_right 0 0 2 3 (47521243267712) false).map Grid.toRows)
private def box12112_22_gram570_left : Option (Grid 12) := box12112_22_gram570_leftRows.map Grid.ofRows
private theorem box12112_22_gram570_left_eq : splitChild? row12112Orientation.signs box12112_22_gram568_right 0 0 2 3 (47521243267712) false = box12112_22_gram570_left := by decide +kernel

private def box12112_22_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram568_right 0 0 2 3 (47521243267712) true).map Grid.toRows)
private def box12112_22_gram570_right : Option (Grid 12) := box12112_22_gram570_rightRows.map Grid.ofRows
private theorem box12112_22_gram570_right_eq : splitChild? row12112Orientation.signs box12112_22_gram568_right 0 0 2 3 (47521243267712) true = box12112_22_gram570_right := by decide +kernel

private def box12112_22_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram570_left.bind (run row12112Orientation.signs 4 0x5162653261322130))).map Grid.toRows)
private def box12112_22_gram571_run0 : Option (Grid 12) := box12112_22_gram571_run0Rows.map Grid.ofRows
private theorem box12112_22_gram571_run0_eq : (box12112_22_gram570_left.bind (run row12112Orientation.signs 4 0x5162653261322130)) = box12112_22_gram571_run0 := by decide +kernel

private theorem box12112_22_gram571_run : box12112_22_gram570_left.bind (run row12112Orientation.signs 4 0x5162653261322130) = box12112_22_gram571_run0 :=
  box12112_22_gram571_run0_eq

private def box12112_22_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram571_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram571_left : Option (Grid 12) := box12112_22_gram571_leftRows.map Grid.ofRows
private theorem box12112_22_gram571_left_eq : splitChild? row12112Orientation.signs box12112_22_gram571_run0 0 0 3 6 (30273693016142) false = box12112_22_gram571_left := by decide +kernel

private def box12112_22_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram571_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram571_right : Option (Grid 12) := box12112_22_gram571_rightRows.map Grid.ofRows
private theorem box12112_22_gram571_right_eq : splitChild? row12112Orientation.signs box12112_22_gram571_run0 0 0 3 6 (30273693016142) true = box12112_22_gram571_right := by decide +kernel

private def box12112_22_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram571_left.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_22_gram572_run0 : Option (Grid 12) := box12112_22_gram572_run0Rows.map Grid.ofRows
private theorem box12112_22_gram572_run0_eq : (box12112_22_gram571_left.bind (run row12112Orientation.signs 1 0x5163)) = box12112_22_gram572_run0 := by decide +kernel

private theorem box12112_22_gram572_run : box12112_22_gram571_left.bind (run row12112Orientation.signs 1 0x5163) = box12112_22_gram572_run0 :=
  box12112_22_gram572_run0_eq

private def box12112_22_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram572_run0 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram572_left : Option (Grid 12) := box12112_22_gram572_leftRows.map Grid.ofRows
private theorem box12112_22_gram572_left_eq : splitChild? row12112Orientation.signs box12112_22_gram572_run0 0 0 2 8 (-173810066256402) false = box12112_22_gram572_left := by decide +kernel

private def box12112_22_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram572_run0 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram572_right : Option (Grid 12) := box12112_22_gram572_rightRows.map Grid.ofRows
private theorem box12112_22_gram572_right_eq : splitChild? row12112Orientation.signs box12112_22_gram572_run0 0 0 2 8 (-173810066256402) true = box12112_22_gram572_right := by decide +kernel

private def box12112_22_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram572_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram573_run0 : Option (Grid 12) := box12112_22_gram573_run0Rows.map Grid.ofRows
private theorem box12112_22_gram573_run0_eq : (box12112_22_gram572_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram573_run0 := by decide +kernel

private theorem box12112_22_gram573_run : box12112_22_gram572_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram573_run0 :=
  box12112_22_gram573_run0_eq

def box12112_22_gram573 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram573_checked : box12112_22_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram572_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram573_run (by decide +kernel)

private def box12112_22_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram572_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632))).map Grid.toRows)
private def box12112_22_gram574_run0 : Option (Grid 12) := box12112_22_gram574_run0Rows.map Grid.ofRows
private theorem box12112_22_gram574_run0_eq : (box12112_22_gram572_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632)) = box12112_22_gram574_run0 := by decide +kernel

private theorem box12112_22_gram574_run : box12112_22_gram572_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b37272857563b263768350828632) = box12112_22_gram574_run0 :=
  box12112_22_gram574_run0_eq

private def box12112_22_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram574_run0 0 0 2 3 (36508606836405) false).map Grid.toRows)
private def box12112_22_gram574_left : Option (Grid 12) := box12112_22_gram574_leftRows.map Grid.ofRows
private theorem box12112_22_gram574_left_eq : splitChild? row12112Orientation.signs box12112_22_gram574_run0 0 0 2 3 (36508606836405) false = box12112_22_gram574_left := by decide +kernel

private def box12112_22_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram574_run0 0 0 2 3 (36508606836405) true).map Grid.toRows)
private def box12112_22_gram574_right : Option (Grid 12) := box12112_22_gram574_rightRows.map Grid.ofRows
private theorem box12112_22_gram574_right_eq : splitChild? row12112Orientation.signs box12112_22_gram574_run0 0 0 2 3 (36508606836405) true = box12112_22_gram574_right := by decide +kernel

private def box12112_22_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram574_left.bind (run row12112Orientation.signs 32 0x319881966194917474b291729362b432743264314231431042969286926574b243b2b432643142314031431043b2b432713264514251405154bab4324251431054ba9586b563b263b372405154bab563b263b37242107285728386737563b26351635382b37250628632763265328132613251322130))).map Grid.toRows)
private def box12112_22_gram575_run0 : Option (Grid 12) := box12112_22_gram575_run0Rows.map Grid.ofRows
private theorem box12112_22_gram575_run0_eq : (box12112_22_gram574_left.bind (run row12112Orientation.signs 32 0x319881966194917474b291729362b432743264314231431042969286926574b243b2b432643142314031431043b2b432713264514251405154bab4324251431054ba9586b563b263b372405154bab563b263b37242107285728386737563b26351635382b37250628632763265328132613251322130)) = box12112_22_gram575_run0 := by decide +kernel

private def box12112_22_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram575_run0.bind (run row12112Orientation.signs 27 0x319881966194917474b291729362b432743264314231431042969286926574b243b2b432643142314031431043b2b432713264514251))).map Grid.toRows)
private def box12112_22_gram575_run32 : Option (Grid 12) := box12112_22_gram575_run32Rows.map Grid.ofRows
private theorem box12112_22_gram575_run32_eq : (box12112_22_gram575_run0.bind (run row12112Orientation.signs 27 0x319881966194917474b291729362b432743264314231431042969286926574b243b2b432643142314031431043b2b432713264514251)) = box12112_22_gram575_run32 := by decide +kernel

private theorem box12112_22_gram575_run : box12112_22_gram574_left.bind (run row12112Orientation.signs 59 0x319881966194917474b291729362b432743264314231431042969286926574b243b2b432643142314031431043b2b432713264514251405154bab4324251431054ba9586b563b263b372405154bab563b263b37242107285728386737563b26351635382b37250628632763265328132613251322130) = box12112_22_gram575_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x319881966194917474b291729362b432743264314231431042969286926574b243b2b432643142314031431043b2b432713264514251405154bab4324251431054ba9586b563b263b372405154bab563b263b37242107285728386737563b26351635382b37250628632763265328132613251322130 box12112_22_gram575_run0_eq (box12112_22_gram575_run32_eq)

def box12112_22_gram575 : Tree 12 := .close 59 0x319881966194917474b291729362b432743264314231431042969286926574b243b2b432643142314031431043b2b432713264514251405154bab4324251431054ba9586b563b263b372405154bab563b263b37242107285728386737563b26351635382b37250628632763265328132613251322130
private theorem box12112_22_gram575_checked : box12112_22_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram574_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram575_run (by decide +kernel)

private def box12112_22_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram574_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram576_run0 : Option (Grid 12) := box12112_22_gram576_run0Rows.map Grid.ofRows
private theorem box12112_22_gram576_run0_eq : (box12112_22_gram574_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram576_run0 := by decide +kernel

private theorem box12112_22_gram576_run : box12112_22_gram574_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram576_run0 :=
  box12112_22_gram576_run0_eq

def box12112_22_gram576 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram576_checked : box12112_22_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram574_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram576_run (by decide +kernel)

def box12112_22_gram574 : Tree 12 := .split 12 0xb263b372b263b372b263b37272857563b263768350828632 2 3 (36508606836405) box12112_22_gram575 box12112_22_gram576
private theorem box12112_22_gram574_checked : box12112_22_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram572_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram574_run box12112_22_gram574_left_eq box12112_22_gram574_right_eq box12112_22_gram575_checked box12112_22_gram576_checked

def box12112_22_gram572 : Tree 12 := .split 1 0x5163 2 8 (-173810066256402) box12112_22_gram573 box12112_22_gram574
private theorem box12112_22_gram572_checked : box12112_22_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram572_run box12112_22_gram572_left_eq box12112_22_gram572_right_eq box12112_22_gram573_checked box12112_22_gram574_checked

private def box12112_22_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram571_right.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_22_gram577_run0 : Option (Grid 12) := box12112_22_gram577_run0Rows.map Grid.ofRows
private theorem box12112_22_gram577_run0_eq : (box12112_22_gram571_right.bind (run row12112Orientation.signs 1 0x5163)) = box12112_22_gram577_run0 := by decide +kernel

private theorem box12112_22_gram577_run : box12112_22_gram571_right.bind (run row12112Orientation.signs 1 0x5163) = box12112_22_gram577_run0 :=
  box12112_22_gram577_run0_eq

private def box12112_22_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram577_run0 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram577_left : Option (Grid 12) := box12112_22_gram577_leftRows.map Grid.ofRows
private theorem box12112_22_gram577_left_eq : splitChild? row12112Orientation.signs box12112_22_gram577_run0 0 0 2 8 (-173810066256402) false = box12112_22_gram577_left := by decide +kernel

private def box12112_22_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram577_run0 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram577_right : Option (Grid 12) := box12112_22_gram577_rightRows.map Grid.ofRows
private theorem box12112_22_gram577_right_eq : splitChild? row12112Orientation.signs box12112_22_gram577_run0 0 0 2 8 (-173810066256402) true = box12112_22_gram577_right := by decide +kernel

private def box12112_22_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram577_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram578_run0 : Option (Grid 12) := box12112_22_gram578_run0Rows.map Grid.ofRows
private theorem box12112_22_gram578_run0_eq : (box12112_22_gram577_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram578_run0 := by decide +kernel

private theorem box12112_22_gram578_run : box12112_22_gram577_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram578_run0 :=
  box12112_22_gram578_run0_eq

def box12112_22_gram578 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram578_checked : box12112_22_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram577_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram578_run (by decide +kernel)

private def box12112_22_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram577_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372728575637683b26350828632))).map Grid.toRows)
private def box12112_22_gram579_run0 : Option (Grid 12) := box12112_22_gram579_run0Rows.map Grid.ofRows
private theorem box12112_22_gram579_run0_eq : (box12112_22_gram577_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372728575637683b26350828632)) = box12112_22_gram579_run0 := by decide +kernel

private theorem box12112_22_gram579_run : box12112_22_gram577_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372728575637683b26350828632) = box12112_22_gram579_run0 :=
  box12112_22_gram579_run0_eq

private def box12112_22_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram579_run0 0 0 2 3 (36508606836405) false).map Grid.toRows)
private def box12112_22_gram579_left : Option (Grid 12) := box12112_22_gram579_leftRows.map Grid.ofRows
private theorem box12112_22_gram579_left_eq : splitChild? row12112Orientation.signs box12112_22_gram579_run0 0 0 2 3 (36508606836405) false = box12112_22_gram579_left := by decide +kernel

private def box12112_22_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram579_run0 0 0 2 3 (36508606836405) true).map Grid.toRows)
private def box12112_22_gram579_right : Option (Grid 12) := box12112_22_gram579_rightRows.map Grid.ofRows
private theorem box12112_22_gram579_right_eq : splitChild? row12112Orientation.signs box12112_22_gram579_run0 0 0 2 3 (36508606836405) true = box12112_22_gram579_right := by decide +kernel

private def box12112_22_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram579_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba42969265b1a4a154645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba958672858673b563b263b37276327532b43242514051431054bab563b263b3724051421054ba72857283b5637563b26351635382b37250626532613251322130))).map Grid.toRows)
private def box12112_22_gram580_run0 : Option (Grid 12) := box12112_22_gram580_run0Rows.map Grid.ofRows
private theorem box12112_22_gram580_run0_eq : (box12112_22_gram579_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba42969265b1a4a154645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba958672858673b563b263b37276327532b43242514051431054bab563b263b3724051421054ba72857283b5637563b26351635382b37250626532613251322130)) = box12112_22_gram580_run0 := by decide +kernel

private def box12112_22_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram580_run0.bind (run row12112Orientation.signs 27 0xb1a4a154b432b1324231431054ba42969265b1a4a154645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba))).map Grid.toRows)
private def box12112_22_gram580_run32 : Option (Grid 12) := box12112_22_gram580_run32Rows.map Grid.ofRows
private theorem box12112_22_gram580_run32_eq : (box12112_22_gram580_run0.bind (run row12112Orientation.signs 27 0xb1a4a154b432b1324231431054ba42969265b1a4a154645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba)) = box12112_22_gram580_run32 := by decide +kernel

private theorem box12112_22_gram580_run : box12112_22_gram579_left.bind (run row12112Orientation.signs 59 0xb1a4a154b432b1324231431054ba42969265b1a4a154645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba958672858673b563b263b37276327532b43242514051431054bab563b263b3724051421054ba72857283b5637563b26351635382b37250626532613251322130) = box12112_22_gram580_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb1a4a154b432b1324231431054ba42969265b1a4a154645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba958672858673b563b263b37276327532b43242514051431054bab563b263b3724051421054ba72857283b5637563b26351635382b37250626532613251322130 box12112_22_gram580_run0_eq (box12112_22_gram580_run32_eq)

def box12112_22_gram580 : Tree 12 := .close 59 0xb1a4a154b432b1324231431054ba42969265b1a4a154645343b2b372b43242314031431054bab26343b2b372b43242514051431054ba958672858673b563b263b37276327532b43242514051431054bab563b263b3724051421054ba72857283b5637563b26351635382b37250626532613251322130
private theorem box12112_22_gram580_checked : box12112_22_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram579_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram580_run (by decide +kernel)

private def box12112_22_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram579_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram581_run0 : Option (Grid 12) := box12112_22_gram581_run0Rows.map Grid.ofRows
private theorem box12112_22_gram581_run0_eq : (box12112_22_gram579_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram581_run0 := by decide +kernel

private theorem box12112_22_gram581_run : box12112_22_gram579_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram581_run0 :=
  box12112_22_gram581_run0_eq

def box12112_22_gram581 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram581_checked : box12112_22_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram579_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram581_run (by decide +kernel)

def box12112_22_gram579 : Tree 12 := .split 12 0xb263b372b263b372b263b372728575637683b26350828632 2 3 (36508606836405) box12112_22_gram580 box12112_22_gram581
private theorem box12112_22_gram579_checked : box12112_22_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram579_run box12112_22_gram579_left_eq box12112_22_gram579_right_eq box12112_22_gram580_checked box12112_22_gram581_checked

def box12112_22_gram577 : Tree 12 := .split 1 0x5163 2 8 (-173810066256402) box12112_22_gram578 box12112_22_gram579
private theorem box12112_22_gram577_checked : box12112_22_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram571_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram577_run box12112_22_gram577_left_eq box12112_22_gram577_right_eq box12112_22_gram578_checked box12112_22_gram579_checked

def box12112_22_gram571 : Tree 12 := .split 4 0x5162653261322130 3 6 (30273693016142) box12112_22_gram572 box12112_22_gram577
private theorem box12112_22_gram571_checked : box12112_22_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram570_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram571_run box12112_22_gram571_left_eq box12112_22_gram571_right_eq box12112_22_gram572_checked box12112_22_gram577_checked

private def box12112_22_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram570_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram582_run0 : Option (Grid 12) := box12112_22_gram582_run0Rows.map Grid.ofRows
private theorem box12112_22_gram582_run0_eq : (box12112_22_gram570_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram582_run0 := by decide +kernel

private theorem box12112_22_gram582_run : box12112_22_gram570_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram582_run0 :=
  box12112_22_gram582_run0_eq

def box12112_22_gram582 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram582_checked : box12112_22_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram570_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram582_run (by decide +kernel)

def box12112_22_gram570 : Tree 12 := .split 0 0x0 2 3 (47521243267712) box12112_22_gram571 box12112_22_gram582
private theorem box12112_22_gram570_checked : box12112_22_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram568_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram570_run box12112_22_gram570_left_eq box12112_22_gram570_right_eq box12112_22_gram571_checked box12112_22_gram582_checked

def box12112_22_gram568 : Tree 12 := .split 0 0x0 2 8 (-185218842860348) box12112_22_gram569 box12112_22_gram570
private theorem box12112_22_gram568_checked : box12112_22_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram567_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram568_run box12112_22_gram568_left_eq box12112_22_gram568_right_eq box12112_22_gram569_checked box12112_22_gram570_checked

private theorem box12112_22_gram583_run : box12112_22_gram567_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram567_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram567_right

private def box12112_22_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram567_right 0 0 2 8 (-185218842860348) false).map Grid.toRows)
private def box12112_22_gram583_left : Option (Grid 12) := box12112_22_gram583_leftRows.map Grid.ofRows
private theorem box12112_22_gram583_left_eq : splitChild? row12112Orientation.signs box12112_22_gram567_right 0 0 2 8 (-185218842860348) false = box12112_22_gram583_left := by decide +kernel

private def box12112_22_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram567_right 0 0 2 8 (-185218842860348) true).map Grid.toRows)
private def box12112_22_gram583_right : Option (Grid 12) := box12112_22_gram583_rightRows.map Grid.ofRows
private theorem box12112_22_gram583_right_eq : splitChild? row12112Orientation.signs box12112_22_gram567_right 0 0 2 8 (-185218842860348) true = box12112_22_gram583_right := by decide +kernel

private def box12112_22_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram583_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram584_run0 : Option (Grid 12) := box12112_22_gram584_run0Rows.map Grid.ofRows
private theorem box12112_22_gram584_run0_eq : (box12112_22_gram583_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram584_run0 := by decide +kernel

private theorem box12112_22_gram584_run : box12112_22_gram583_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram584_run0 :=
  box12112_22_gram584_run0_eq

def box12112_22_gram584 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram584_checked : box12112_22_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram584_run (by decide +kernel)

private theorem box12112_22_gram585_run : box12112_22_gram583_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram583_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram583_right

private def box12112_22_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram583_right 0 0 2 3 (46349945757647) false).map Grid.toRows)
private def box12112_22_gram585_left : Option (Grid 12) := box12112_22_gram585_leftRows.map Grid.ofRows
private theorem box12112_22_gram585_left_eq : splitChild? row12112Orientation.signs box12112_22_gram583_right 0 0 2 3 (46349945757647) false = box12112_22_gram585_left := by decide +kernel

private def box12112_22_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram583_right 0 0 2 3 (46349945757647) true).map Grid.toRows)
private def box12112_22_gram585_right : Option (Grid 12) := box12112_22_gram585_rightRows.map Grid.ofRows
private theorem box12112_22_gram585_right_eq : splitChild? row12112Orientation.signs box12112_22_gram583_right 0 0 2 3 (46349945757647) true = box12112_22_gram585_right := by decide +kernel

private def box12112_22_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram585_left.bind (run row12112Orientation.signs 6 0xb17372835162653261322130))).map Grid.toRows)
private def box12112_22_gram586_run0 : Option (Grid 12) := box12112_22_gram586_run0Rows.map Grid.ofRows
private theorem box12112_22_gram586_run0_eq : (box12112_22_gram585_left.bind (run row12112Orientation.signs 6 0xb17372835162653261322130)) = box12112_22_gram586_run0 := by decide +kernel

private theorem box12112_22_gram586_run : box12112_22_gram585_left.bind (run row12112Orientation.signs 6 0xb17372835162653261322130) = box12112_22_gram586_run0 :=
  box12112_22_gram586_run0_eq

private def box12112_22_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram586_run0 0 0 3 6 (53975386756422) false).map Grid.toRows)
private def box12112_22_gram586_left : Option (Grid 12) := box12112_22_gram586_leftRows.map Grid.ofRows
private theorem box12112_22_gram586_left_eq : splitChild? row12112Orientation.signs box12112_22_gram586_run0 0 0 3 6 (53975386756422) false = box12112_22_gram586_left := by decide +kernel

private def box12112_22_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram586_run0 0 0 3 6 (53975386756422) true).map Grid.toRows)
private def box12112_22_gram586_right : Option (Grid 12) := box12112_22_gram586_rightRows.map Grid.ofRows
private theorem box12112_22_gram586_right_eq : splitChild? row12112Orientation.signs box12112_22_gram586_run0 0 0 3 6 (53975386756422) true = box12112_22_gram586_right := by decide +kernel

private theorem box12112_22_gram587_run : box12112_22_gram586_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram586_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram586_left

private def box12112_22_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram586_left 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram587_left : Option (Grid 12) := box12112_22_gram587_leftRows.map Grid.ofRows
private theorem box12112_22_gram587_left_eq : splitChild? row12112Orientation.signs box12112_22_gram586_left 0 0 2 8 (-173810066256402) false = box12112_22_gram587_left := by decide +kernel

private def box12112_22_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram586_left 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram587_right : Option (Grid 12) := box12112_22_gram587_rightRows.map Grid.ofRows
private theorem box12112_22_gram587_right_eq : splitChild? row12112Orientation.signs box12112_22_gram586_left 0 0 2 8 (-173810066256402) true = box12112_22_gram587_right := by decide +kernel

private def box12112_22_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram587_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram588_run0 : Option (Grid 12) := box12112_22_gram588_run0Rows.map Grid.ofRows
private theorem box12112_22_gram588_run0_eq : (box12112_22_gram587_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram588_run0 := by decide +kernel

private theorem box12112_22_gram588_run : box12112_22_gram587_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram588_run0 :=
  box12112_22_gram588_run0_eq

def box12112_22_gram588 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram588_checked : box12112_22_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram588_run (by decide +kernel)

private def box12112_22_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram587_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372728575637683b26350828632))).map Grid.toRows)
private def box12112_22_gram589_run0 : Option (Grid 12) := box12112_22_gram589_run0Rows.map Grid.ofRows
private theorem box12112_22_gram589_run0_eq : (box12112_22_gram587_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372728575637683b26350828632)) = box12112_22_gram589_run0 := by decide +kernel

private theorem box12112_22_gram589_run : box12112_22_gram587_right.bind (run row12112Orientation.signs 12 0xb263b372b263b372b263b372728575637683b26350828632) = box12112_22_gram589_run0 :=
  box12112_22_gram589_run0_eq

private def box12112_22_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram589_run0 0 0 2 3 (35922958081372) false).map Grid.toRows)
private def box12112_22_gram589_left : Option (Grid 12) := box12112_22_gram589_leftRows.map Grid.ofRows
private theorem box12112_22_gram589_left_eq : splitChild? row12112Orientation.signs box12112_22_gram589_run0 0 0 2 3 (35922958081372) false = box12112_22_gram589_left := by decide +kernel

private def box12112_22_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram589_run0 0 0 2 3 (35922958081372) true).map Grid.toRows)
private def box12112_22_gram589_right : Option (Grid 12) := box12112_22_gram589_rightRows.map Grid.ofRows
private theorem box12112_22_gram589_right_eq : splitChild? row12112Orientation.signs box12112_22_gram589_run0 0 0 2 3 (35922958081372) true = box12112_22_gram589_right := by decide +kernel

private def box12112_22_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram589_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b372b43264514251405154ba928672858673b5637563b26376b2b3727632b4324251431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b2635163506376b25382b372653261322130))).map Grid.toRows)
private def box12112_22_gram590_run0 : Option (Grid 12) := box12112_22_gram590_run0Rows.map Grid.ofRows
private theorem box12112_22_gram590_run0_eq : (box12112_22_gram589_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b372b43264514251405154ba928672858673b5637563b26376b2b3727632b4324251431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b2635163506376b25382b372653261322130)) = box12112_22_gram590_run0 := by decide +kernel

private def box12112_22_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram590_run0.bind (run row12112Orientation.signs 22 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b372b43264514251405154ba928672858673))).map Grid.toRows)
private def box12112_22_gram590_run32 : Option (Grid 12) := box12112_22_gram590_run32Rows.map Grid.ofRows
private theorem box12112_22_gram590_run32_eq : (box12112_22_gram590_run0.bind (run row12112Orientation.signs 22 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b372b43264514251405154ba928672858673)) = box12112_22_gram590_run32 := by decide +kernel

private theorem box12112_22_gram590_run : box12112_22_gram589_left.bind (run row12112Orientation.signs 54 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b372b43264514251405154ba928672858673b5637563b26376b2b3727632b4324251431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b2635163506376b25382b372653261322130) = box12112_22_gram590_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b372b43264514251405154ba928672858673b5637563b26376b2b3727632b4324251431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b2635163506376b25382b372653261322130 box12112_22_gram590_run0_eq (box12112_22_gram590_run32_eq)

def box12112_22_gram590 : Tree 12 := .close 54 0xb1a4a154b432b132431054ba4296b432643142314031431043b2b372b43264514251405154ba928672858673b5637563b26376b2b3727632b4324251431054ba7285b5637563b26376b2b3724051421054ba72857283b5637563b2635163506376b25382b372653261322130
private theorem box12112_22_gram590_checked : box12112_22_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram589_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram590_run (by decide +kernel)

private def box12112_22_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram589_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram591_run0 : Option (Grid 12) := box12112_22_gram591_run0Rows.map Grid.ofRows
private theorem box12112_22_gram591_run0_eq : (box12112_22_gram589_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram591_run0 := by decide +kernel

private theorem box12112_22_gram591_run : box12112_22_gram589_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram591_run0 :=
  box12112_22_gram591_run0_eq

def box12112_22_gram591 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram591_checked : box12112_22_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram589_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram591_run (by decide +kernel)

def box12112_22_gram589 : Tree 12 := .split 12 0xb263b372b263b372b263b372728575637683b26350828632 2 3 (35922958081372) box12112_22_gram590 box12112_22_gram591
private theorem box12112_22_gram589_checked : box12112_22_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram587_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram589_run box12112_22_gram589_left_eq box12112_22_gram589_right_eq box12112_22_gram590_checked box12112_22_gram591_checked

def box12112_22_gram587 : Tree 12 := .split 0 0x0 2 8 (-173810066256402) box12112_22_gram588 box12112_22_gram589
private theorem box12112_22_gram587_checked : box12112_22_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram586_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram587_run box12112_22_gram587_left_eq box12112_22_gram587_right_eq box12112_22_gram588_checked box12112_22_gram589_checked

private def box12112_22_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram586_right.bind (run row12112Orientation.signs 1 0x5163))).map Grid.toRows)
private def box12112_22_gram592_run0 : Option (Grid 12) := box12112_22_gram592_run0Rows.map Grid.ofRows
private theorem box12112_22_gram592_run0_eq : (box12112_22_gram586_right.bind (run row12112Orientation.signs 1 0x5163)) = box12112_22_gram592_run0 := by decide +kernel

private theorem box12112_22_gram592_run : box12112_22_gram586_right.bind (run row12112Orientation.signs 1 0x5163) = box12112_22_gram592_run0 :=
  box12112_22_gram592_run0_eq

private def box12112_22_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram592_run0 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram592_left : Option (Grid 12) := box12112_22_gram592_leftRows.map Grid.ofRows
private theorem box12112_22_gram592_left_eq : splitChild? row12112Orientation.signs box12112_22_gram592_run0 0 0 2 8 (-173810066256402) false = box12112_22_gram592_left := by decide +kernel

private def box12112_22_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram592_run0 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram592_right : Option (Grid 12) := box12112_22_gram592_rightRows.map Grid.ofRows
private theorem box12112_22_gram592_right_eq : splitChild? row12112Orientation.signs box12112_22_gram592_run0 0 0 2 8 (-173810066256402) true = box12112_22_gram592_right := by decide +kernel

private def box12112_22_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram592_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram593_run0 : Option (Grid 12) := box12112_22_gram593_run0Rows.map Grid.ofRows
private theorem box12112_22_gram593_run0_eq : (box12112_22_gram592_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram593_run0 := by decide +kernel

private theorem box12112_22_gram593_run : box12112_22_gram592_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram593_run0 :=
  box12112_22_gram593_run0_eq

def box12112_22_gram593 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram593_checked : box12112_22_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram592_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram593_run (by decide +kernel)

private def box12112_22_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram592_right.bind (run row12112Orientation.signs 25 0xa8b5a2857285b5637563b26376b2b372b36272857563b26376b2b372b83272857563b263b372763272857563b26350827632))).map Grid.toRows)
private def box12112_22_gram594_run0 : Option (Grid 12) := box12112_22_gram594_run0Rows.map Grid.ofRows
private theorem box12112_22_gram594_run0_eq : (box12112_22_gram592_right.bind (run row12112Orientation.signs 25 0xa8b5a2857285b5637563b26376b2b372b36272857563b26376b2b372b83272857563b263b372763272857563b26350827632)) = box12112_22_gram594_run0 := by decide +kernel

private theorem box12112_22_gram594_run : box12112_22_gram592_right.bind (run row12112Orientation.signs 25 0xa8b5a2857285b5637563b26376b2b372b36272857563b26376b2b372b83272857563b263b372763272857563b26350827632) = box12112_22_gram594_run0 :=
  box12112_22_gram594_run0_eq

private def box12112_22_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram594_run0 0 0 2 3 (35922958081372) false).map Grid.toRows)
private def box12112_22_gram594_left : Option (Grid 12) := box12112_22_gram594_leftRows.map Grid.ofRows
private theorem box12112_22_gram594_left_eq : splitChild? row12112Orientation.signs box12112_22_gram594_run0 0 0 2 3 (35922958081372) false = box12112_22_gram594_left := by decide +kernel

private def box12112_22_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram594_run0 0 0 2 3 (35922958081372) true).map Grid.toRows)
private def box12112_22_gram594_right : Option (Grid 12) := box12112_22_gram594_rightRows.map Grid.ofRows
private theorem box12112_22_gram594_right_eq : splitChild? row12112Orientation.signs box12112_22_gram594_run0 0 0 2 3 (35922958081372) true = box12112_22_gram594_right := by decide +kernel

private def box12112_22_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram594_left.bind (run row12112Orientation.signs 32 0x43b2b372b342b43243514251325154ba51bab432b132a13242514310a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1524051421054baa2b8a3b6a8b5a2857283b873b563b2635163a6b25382b372b3626532613251322130))).map Grid.toRows)
private def box12112_22_gram595_run0 : Option (Grid 12) := box12112_22_gram595_run0Rows.map Grid.ofRows
private theorem box12112_22_gram595_run0_eq : (box12112_22_gram594_left.bind (run row12112Orientation.signs 32 0x43b2b372b342b43243514251325154ba51bab432b132a13242514310a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1524051421054baa2b8a3b6a8b5a2857283b873b563b2635163a6b25382b372b3626532613251322130)) = box12112_22_gram595_run0 := by decide +kernel

private def box12112_22_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram595_run0.bind (run row12112Orientation.signs 17 0x43b2b372b342b43243514251325154ba51bab432b132a13242514310a3b8a2b8a8b5))).map Grid.toRows)
private def box12112_22_gram595_run32 : Option (Grid 12) := box12112_22_gram595_run32Rows.map Grid.ofRows
private theorem box12112_22_gram595_run32_eq : (box12112_22_gram595_run0.bind (run row12112Orientation.signs 17 0x43b2b372b342b43243514251325154ba51bab432b132a13242514310a3b8a2b8a8b5)) = box12112_22_gram595_run32 := by decide +kernel

private theorem box12112_22_gram595_run : box12112_22_gram594_left.bind (run row12112Orientation.signs 49 0x43b2b372b342b43243514251325154ba51bab432b132a13242514310a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1524051421054baa2b8a3b6a8b5a2857283b873b563b2635163a6b25382b372b3626532613251322130) = box12112_22_gram595_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x43b2b372b342b43243514251325154ba51bab432b132a13242514310a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1524051421054baa2b8a3b6a8b5a2857283b873b563b2635163a6b25382b372b3626532613251322130 box12112_22_gram595_run0_eq (box12112_22_gram595_run32_eq)

def box12112_22_gram595 : Tree 12 := .close 49 0x43b2b372b342b43243514251325154ba51bab432b132a13242514310a3b8a2b8a8b5a3b5a2857285b873b5637563b26376b2b372b362a352a1524051421054baa2b8a3b6a8b5a2857283b873b563b2635163a6b25382b372b3626532613251322130
private theorem box12112_22_gram595_checked : box12112_22_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram594_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram595_run (by decide +kernel)

private def box12112_22_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram594_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram596_run0 : Option (Grid 12) := box12112_22_gram596_run0Rows.map Grid.ofRows
private theorem box12112_22_gram596_run0_eq : (box12112_22_gram594_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram596_run0 := by decide +kernel

private theorem box12112_22_gram596_run : box12112_22_gram594_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram596_run0 :=
  box12112_22_gram596_run0_eq

def box12112_22_gram596 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram596_checked : box12112_22_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram594_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram596_run (by decide +kernel)

def box12112_22_gram594 : Tree 12 := .split 25 0xa8b5a2857285b5637563b26376b2b372b36272857563b26376b2b372b83272857563b263b372763272857563b26350827632 2 3 (35922958081372) box12112_22_gram595 box12112_22_gram596
private theorem box12112_22_gram594_checked : box12112_22_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram592_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram594_run box12112_22_gram594_left_eq box12112_22_gram594_right_eq box12112_22_gram595_checked box12112_22_gram596_checked

def box12112_22_gram592 : Tree 12 := .split 1 0x5163 2 8 (-173810066256402) box12112_22_gram593 box12112_22_gram594
private theorem box12112_22_gram592_checked : box12112_22_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram586_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram592_run box12112_22_gram592_left_eq box12112_22_gram592_right_eq box12112_22_gram593_checked box12112_22_gram594_checked

def box12112_22_gram586 : Tree 12 := .split 6 0xb17372835162653261322130 3 6 (53975386756422) box12112_22_gram587 box12112_22_gram592
private theorem box12112_22_gram586_checked : box12112_22_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram585_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram586_run box12112_22_gram586_left_eq box12112_22_gram586_right_eq box12112_22_gram587_checked box12112_22_gram592_checked

private def box12112_22_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram585_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram597_run0 : Option (Grid 12) := box12112_22_gram597_run0Rows.map Grid.ofRows
private theorem box12112_22_gram597_run0_eq : (box12112_22_gram585_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram597_run0 := by decide +kernel

private theorem box12112_22_gram597_run : box12112_22_gram585_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram597_run0 :=
  box12112_22_gram597_run0_eq

def box12112_22_gram597 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram597_checked : box12112_22_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram585_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram597_run (by decide +kernel)

def box12112_22_gram585 : Tree 12 := .split 0 0x0 2 3 (46349945757647) box12112_22_gram586 box12112_22_gram597
private theorem box12112_22_gram585_checked : box12112_22_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram583_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram585_run box12112_22_gram585_left_eq box12112_22_gram585_right_eq box12112_22_gram586_checked box12112_22_gram597_checked

def box12112_22_gram583 : Tree 12 := .split 0 0x0 2 8 (-185218842860348) box12112_22_gram584 box12112_22_gram585
private theorem box12112_22_gram583_checked : box12112_22_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram567_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram583_run box12112_22_gram583_left_eq box12112_22_gram583_right_eq box12112_22_gram584_checked box12112_22_gram585_checked

def box12112_22_gram567 : Tree 12 := .split 0 0x0 3 6 (42124539886282) box12112_22_gram568 box12112_22_gram583
theorem box12112_22_gram567_checked : box12112_22_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram566_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram567_run box12112_22_gram567_left_eq box12112_22_gram567_right_eq box12112_22_gram568_checked box12112_22_gram583_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

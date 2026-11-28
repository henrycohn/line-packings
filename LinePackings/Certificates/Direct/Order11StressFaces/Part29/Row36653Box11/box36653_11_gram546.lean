module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_11_gram546_run : box36653_11_gram545_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram545_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram545_left

private def box36653_11_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram545_left 0 0 0 5 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram546_left : Option (Grid 11) := box36653_11_gram546_leftRows.map Grid.ofRows
private theorem box36653_11_gram546_left_eq : splitChild? row36653Orientation.signs box36653_11_gram545_left 0 0 0 5 (174423483979417) false = box36653_11_gram546_left := by decide +kernel

private def box36653_11_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram545_left 0 0 0 5 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram546_right : Option (Grid 11) := box36653_11_gram546_rightRows.map Grid.ofRows
private theorem box36653_11_gram546_right_eq : splitChild? row36653Orientation.signs box36653_11_gram545_left 0 0 0 5 (174423483979417) true = box36653_11_gram546_right := by decide +kernel

private def box36653_11_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram546_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram547_run0 : Option (Grid 11) := box36653_11_gram547_run0Rows.map Grid.ofRows
private theorem box36653_11_gram547_run0_eq : (box36653_11_gram546_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram547_run0 := by decide +kernel

private theorem box36653_11_gram547_run : box36653_11_gram546_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram547_run0 :=
  box36653_11_gram547_run0_eq

private def box36653_11_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram547_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram547_left : Option (Grid 11) := box36653_11_gram547_leftRows.map Grid.ofRows
private theorem box36653_11_gram547_left_eq : splitChild? row36653Orientation.signs box36653_11_gram547_run0 0 0 0 8 (124518222493661) false = box36653_11_gram547_left := by decide +kernel

private def box36653_11_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram547_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram547_right : Option (Grid 11) := box36653_11_gram547_rightRows.map Grid.ofRows
private theorem box36653_11_gram547_right_eq : splitChild? row36653Orientation.signs box36653_11_gram547_run0 0 0 0 8 (124518222493661) true = box36653_11_gram547_right := by decide +kernel

private theorem box36653_11_gram548_run : box36653_11_gram547_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram547_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram547_left

private def box36653_11_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram547_left 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram548_left : Option (Grid 11) := box36653_11_gram548_leftRows.map Grid.ofRows
private theorem box36653_11_gram548_left_eq : splitChild? row36653Orientation.signs box36653_11_gram547_left 0 0 5 8 (-74612961007905) false = box36653_11_gram548_left := by decide +kernel

private def box36653_11_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram547_left 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram548_right : Option (Grid 11) := box36653_11_gram548_rightRows.map Grid.ofRows
private theorem box36653_11_gram548_right_eq : splitChild? row36653Orientation.signs box36653_11_gram547_left 0 0 5 8 (-74612961007905) true = box36653_11_gram548_right := by decide +kernel

private def box36653_11_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram548_left.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_11_gram549_run0 : Option (Grid 11) := box36653_11_gram549_run0Rows.map Grid.ofRows
private theorem box36653_11_gram549_run0_eq : (box36653_11_gram548_left.bind (run row36653Orientation.signs 1 0x4210)) = box36653_11_gram549_run0 := by decide +kernel

private theorem box36653_11_gram549_run : box36653_11_gram548_left.bind (run row36653Orientation.signs 1 0x4210) = box36653_11_gram549_run0 :=
  box36653_11_gram549_run0_eq

private def box36653_11_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram549_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram549_left : Option (Grid 11) := box36653_11_gram549_leftRows.map Grid.ofRows
private theorem box36653_11_gram549_left_eq : splitChild? row36653Orientation.signs box36653_11_gram549_run0 0 0 0 5 (161947168607978) false = box36653_11_gram549_left := by decide +kernel

private def box36653_11_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram549_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram549_right : Option (Grid 11) := box36653_11_gram549_rightRows.map Grid.ofRows
private theorem box36653_11_gram549_right_eq : splitChild? row36653Orientation.signs box36653_11_gram549_run0 0 0 0 5 (161947168607978) true = box36653_11_gram549_right := by decide +kernel

private def box36653_11_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram549_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310318081502150))).map Grid.toRows)
private def box36653_11_gram550_run0 : Option (Grid 11) := box36653_11_gram550_run0Rows.map Grid.ofRows
private theorem box36653_11_gram550_run0_eq : (box36653_11_gram549_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310318081502150)) = box36653_11_gram550_run0 := by decide +kernel

private theorem box36653_11_gram550_run : box36653_11_gram549_left.bind (run row36653Orientation.signs 7 0x53a8a38443805310318081502150) = box36653_11_gram550_run0 :=
  box36653_11_gram550_run0_eq

private def box36653_11_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram550_run0 0 0 0 8 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram550_left : Option (Grid 11) := box36653_11_gram550_leftRows.map Grid.ofRows
private theorem box36653_11_gram550_left_eq : splitChild? row36653Orientation.signs box36653_11_gram550_run0 0 0 0 8 (112041907122222) false = box36653_11_gram550_left := by decide +kernel

private def box36653_11_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram550_run0 0 0 0 8 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram550_right : Option (Grid 11) := box36653_11_gram550_rightRows.map Grid.ofRows
private theorem box36653_11_gram550_right_eq : splitChild? row36653Orientation.signs box36653_11_gram550_run0 0 0 0 8 (112041907122222) true = box36653_11_gram550_right := by decide +kernel

private def box36653_11_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram550_left.bind (run row36653Orientation.signs 8 0x42515421542042866453658240815431423153804380318082508150))).map Grid.toRows)
private def box36653_11_gram551_run0 : Option (Grid 11) := box36653_11_gram551_run0Rows.map Grid.ofRows
private theorem box36653_11_gram551_run0_eq : (box36653_11_gram550_left.bind (run row36653Orientation.signs 8 0x42515421542042866453658240815431423153804380318082508150)) = box36653_11_gram551_run0 := by decide +kernel

private def box36653_11_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram551_run0.bind (run row36653Orientation.signs 6 0x425154215420428664536582))).map Grid.toRows)
private def box36653_11_gram551_run8 : Option (Grid 11) := box36653_11_gram551_run8Rows.map Grid.ofRows
private theorem box36653_11_gram551_run8_eq : (box36653_11_gram551_run0.bind (run row36653Orientation.signs 6 0x425154215420428664536582)) = box36653_11_gram551_run8 := by decide +kernel

private theorem box36653_11_gram551_run : box36653_11_gram550_left.bind (run row36653Orientation.signs 14 0x42515421542042866453658240815431423153804380318082508150) = box36653_11_gram551_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x42515421542042866453658240815431423153804380318082508150 box36653_11_gram551_run0_eq (box36653_11_gram551_run8_eq)

def box36653_11_gram551 : Tree 11 := .close 14 0x42515421542042866453658240815431423153804380318082508150
private theorem box36653_11_gram551_checked : box36653_11_gram551.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram550_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram551_run (by decide +kernel)

private def box36653_11_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram550_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150))).map Grid.toRows)
private def box36653_11_gram552_run0 : Option (Grid 11) := box36653_11_gram552_run0Rows.map Grid.ofRows
private theorem box36653_11_gram552_run0_eq : (box36653_11_gram550_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150)) = box36653_11_gram552_run0 := by decide +kernel

private theorem box36653_11_gram552_run : box36653_11_gram550_right.bind (run row36653Orientation.signs 8 0x853053a8a35454315380438031808150) = box36653_11_gram552_run0 :=
  box36653_11_gram552_run0_eq

def box36653_11_gram552 : Tree 11 := .close 8 0x853053a8a35454315380438031808150
private theorem box36653_11_gram552_checked : box36653_11_gram552.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram550_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram552_run (by decide +kernel)

def box36653_11_gram550 : Tree 11 := .split 7 0x53a8a38443805310318081502150 0 8 (112041907122222) box36653_11_gram551 box36653_11_gram552
private theorem box36653_11_gram550_checked : box36653_11_gram550.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram549_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram550_run box36653_11_gram550_left_eq box36653_11_gram550_right_eq box36653_11_gram551_checked box36653_11_gram552_checked

private def box36653_11_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram549_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343806120603253203210318081502150))).map Grid.toRows)
private def box36653_11_gram553_run0 : Option (Grid 11) := box36653_11_gram553_run0Rows.map Grid.ofRows
private theorem box36653_11_gram553_run0_eq : (box36653_11_gram549_right.bind (run row36653Orientation.signs 8 0x53a8a3846184648343806120603253203210318081502150)) = box36653_11_gram553_run0 := by decide +kernel

private def box36653_11_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram553_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483))).map Grid.toRows)
private def box36653_11_gram553_run8 : Option (Grid 11) := box36653_11_gram553_run8Rows.map Grid.ofRows
private theorem box36653_11_gram553_run8_eq : (box36653_11_gram553_run0.bind (run row36653Orientation.signs 4 0x53a8a38461846483)) = box36653_11_gram553_run8 := by decide +kernel

private theorem box36653_11_gram553_run : box36653_11_gram549_right.bind (run row36653Orientation.signs 12 0x53a8a3846184648343806120603253203210318081502150) = box36653_11_gram553_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a3846184648343806120603253203210318081502150 box36653_11_gram553_run0_eq (box36653_11_gram553_run8_eq)

private def box36653_11_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram553_run8 0 0 0 8 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram553_left : Option (Grid 11) := box36653_11_gram553_leftRows.map Grid.ofRows
private theorem box36653_11_gram553_left_eq : splitChild? row36653Orientation.signs box36653_11_gram553_run8 0 0 0 8 (112041907122222) false = box36653_11_gram553_left := by decide +kernel

private def box36653_11_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram553_run8 0 0 0 8 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram553_right : Option (Grid 11) := box36653_11_gram553_rightRows.map Grid.ofRows
private theorem box36653_11_gram553_right_eq : splitChild? row36653Orientation.signs box36653_11_gram553_run8 0 0 0 8 (112041907122222) true = box36653_11_gram553_right := by decide +kernel

private def box36653_11_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram553_left.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a38440516431543153804380318082508150))).map Grid.toRows)
private def box36653_11_gram554_run0 : Option (Grid 11) := box36653_11_gram554_run0Rows.map Grid.ofRows
private theorem box36653_11_gram554_run0_eq : (box36653_11_gram553_left.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a38440516431543153804380318082508150)) = box36653_11_gram554_run0 := by decide +kernel

private def box36653_11_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram554_run0.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a384))).map Grid.toRows)
private def box36653_11_gram554_run8 : Option (Grid 11) := box36653_11_gram554_run8Rows.map Grid.ofRows
private theorem box36653_11_gram554_run8_eq : (box36653_11_gram554_run0.bind (run row36653Orientation.signs 8 0x31643154546364536153658231428241543142314321438053a84286a384)) = box36653_11_gram554_run8 := by decide +kernel

private def box36653_11_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram554_run8.bind (run row36653Orientation.signs 7 0x3164315454636453615365823142))).map Grid.toRows)
private def box36653_11_gram554_run16 : Option (Grid 11) := box36653_11_gram554_run16Rows.map Grid.ofRows
private theorem box36653_11_gram554_run16_eq : (box36653_11_gram554_run8.bind (run row36653Orientation.signs 7 0x3164315454636453615365823142)) = box36653_11_gram554_run16 := by decide +kernel

private theorem box36653_11_gram554_run : box36653_11_gram553_left.bind (run row36653Orientation.signs 23 0x31643154546364536153658231428241543142314321438053a84286a38440516431543153804380318082508150) = box36653_11_gram554_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x31643154546364536153658231428241543142314321438053a84286a38440516431543153804380318082508150 box36653_11_gram554_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x31643154546364536153658231428241543142314321438053a84286a384 box36653_11_gram554_run8_eq (box36653_11_gram554_run16_eq))

def box36653_11_gram554 : Tree 11 := .close 23 0x31643154546364536153658231428241543142314321438053a84286a38440516431543153804380318082508150
private theorem box36653_11_gram554_checked : box36653_11_gram554.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram553_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram554_run (by decide +kernel)

private def box36653_11_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram553_right.bind (run row36653Orientation.signs 8 0x5042425140515431315053a84286a3546431543153804380318082508150))).map Grid.toRows)
private def box36653_11_gram555_run0 : Option (Grid 11) := box36653_11_gram555_run0Rows.map Grid.ofRows
private theorem box36653_11_gram555_run0_eq : (box36653_11_gram553_right.bind (run row36653Orientation.signs 8 0x5042425140515431315053a84286a3546431543153804380318082508150)) = box36653_11_gram555_run0 := by decide +kernel

private def box36653_11_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram555_run0.bind (run row36653Orientation.signs 7 0x5042425140515431315053a84286))).map Grid.toRows)
private def box36653_11_gram555_run8 : Option (Grid 11) := box36653_11_gram555_run8Rows.map Grid.ofRows
private theorem box36653_11_gram555_run8_eq : (box36653_11_gram555_run0.bind (run row36653Orientation.signs 7 0x5042425140515431315053a84286)) = box36653_11_gram555_run8 := by decide +kernel

private theorem box36653_11_gram555_run : box36653_11_gram553_right.bind (run row36653Orientation.signs 15 0x5042425140515431315053a84286a3546431543153804380318082508150) = box36653_11_gram555_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x5042425140515431315053a84286a3546431543153804380318082508150 box36653_11_gram555_run0_eq (box36653_11_gram555_run8_eq)

def box36653_11_gram555 : Tree 11 := .close 15 0x5042425140515431315053a84286a3546431543153804380318082508150
private theorem box36653_11_gram555_checked : box36653_11_gram555.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram553_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram555_run (by decide +kernel)

def box36653_11_gram553 : Tree 11 := .split 12 0x53a8a3846184648343806120603253203210318081502150 0 8 (112041907122222) box36653_11_gram554 box36653_11_gram555
private theorem box36653_11_gram553_checked : box36653_11_gram553.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram549_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram553_run box36653_11_gram553_left_eq box36653_11_gram553_right_eq box36653_11_gram554_checked box36653_11_gram555_checked

def box36653_11_gram549 : Tree 11 := .split 1 0x4210 0 5 (161947168607978) box36653_11_gram550 box36653_11_gram553
private theorem box36653_11_gram549_checked : box36653_11_gram549.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram548_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram549_run box36653_11_gram549_left_eq box36653_11_gram549_right_eq box36653_11_gram550_checked box36653_11_gram553_checked

private def box36653_11_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram548_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_11_gram556_run0 : Option (Grid 11) := box36653_11_gram556_run0Rows.map Grid.ofRows
private theorem box36653_11_gram556_run0_eq : (box36653_11_gram548_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_11_gram556_run0 := by decide +kernel

private theorem box36653_11_gram556_run : box36653_11_gram548_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_11_gram556_run0 :=
  box36653_11_gram556_run0_eq

private def box36653_11_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram556_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram556_left : Option (Grid 11) := box36653_11_gram556_leftRows.map Grid.ofRows
private theorem box36653_11_gram556_left_eq : splitChild? row36653Orientation.signs box36653_11_gram556_run0 0 0 0 5 (161947168607978) false = box36653_11_gram556_left := by decide +kernel

private def box36653_11_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram556_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram556_right : Option (Grid 11) := box36653_11_gram556_rightRows.map Grid.ofRows
private theorem box36653_11_gram556_right_eq : splitChild? row36653Orientation.signs box36653_11_gram556_run0 0 0 0 5 (161947168607978) true = box36653_11_gram556_right := by decide +kernel

private def box36653_11_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram556_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250))).map Grid.toRows)
private def box36653_11_gram557_run0 : Option (Grid 11) := box36653_11_gram557_run0Rows.map Grid.ofRows
private theorem box36653_11_gram557_run0_eq : (box36653_11_gram556_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250)) = box36653_11_gram557_run0 := by decide +kernel

private theorem box36653_11_gram557_run : box36653_11_gram556_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a2858250) = box36653_11_gram557_run0 :=
  box36653_11_gram557_run0_eq

def box36653_11_gram557 : Tree 11 := .close 8 0x80a5a083a340a085a0524380a2858250
private theorem box36653_11_gram557_checked : box36653_11_gram557.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram556_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram557_run (by decide +kernel)

private def box36653_11_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram556_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a14210a1852150))).map Grid.toRows)
private def box36653_11_gram558_run0 : Option (Grid 11) := box36653_11_gram558_run0Rows.map Grid.ofRows
private theorem box36653_11_gram558_run0_eq : (box36653_11_gram556_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a14210a1852150)) = box36653_11_gram558_run0 := by decide +kernel

private theorem box36653_11_gram558_run : box36653_11_gram556_right.bind (run row36653Orientation.signs 8 0x53a8a3844380405154a14210a1852150) = box36653_11_gram558_run0 :=
  box36653_11_gram558_run0_eq

private def box36653_11_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram558_run0 0 0 0 8 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram558_left : Option (Grid 11) := box36653_11_gram558_leftRows.map Grid.ofRows
private theorem box36653_11_gram558_left_eq : splitChild? row36653Orientation.signs box36653_11_gram558_run0 0 0 0 8 (112041907122222) false = box36653_11_gram558_left := by decide +kernel

private def box36653_11_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram558_run0 0 0 0 8 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram558_right : Option (Grid 11) := box36653_11_gram558_rightRows.map Grid.ofRows
private theorem box36653_11_gram558_right_eq : splitChild? row36653Orientation.signs box36653_11_gram558_run0 0 0 0 8 (112041907122222) true = box36653_11_gram558_right := by decide +kernel

private def box36653_11_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram558_left.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram559_run0 : Option (Grid 11) := box36653_11_gram559_run0Rows.map Grid.ofRows
private theorem box36653_11_gram559_run0_eq : (box36653_11_gram558_left.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150)) = box36653_11_gram559_run0 := by decide +kernel

private def box36653_11_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram559_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286))).map Grid.toRows)
private def box36653_11_gram559_run8 : Option (Grid 11) := box36653_11_gram559_run8Rows.map Grid.ofRows
private theorem box36653_11_gram559_run8_eq : (box36653_11_gram559_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286)) = box36653_11_gram559_run8 := by decide +kernel

private theorem box36653_11_gram559_run : box36653_11_gram558_left.bind (run row36653Orientation.signs 14 0x32414321438032403210428664536582408153804380318082508150) = box36653_11_gram559_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32414321438032403210428664536582408153804380318082508150 box36653_11_gram559_run0_eq (box36653_11_gram559_run8_eq)

def box36653_11_gram559 : Tree 11 := .close 14 0x32414321438032403210428664536582408153804380318082508150
private theorem box36653_11_gram559_checked : box36653_11_gram559.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram558_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram559_run (by decide +kernel)

private def box36653_11_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram558_right.bind (run row36653Orientation.signs 8 0x8532824132414231432143803260428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_11_gram560_run0 : Option (Grid 11) := box36653_11_gram560_run0Rows.map Grid.ofRows
private theorem box36653_11_gram560_run0_eq : (box36653_11_gram558_right.bind (run row36653Orientation.signs 8 0x8532824132414231432143803260428664536582408153804380318082508150)) = box36653_11_gram560_run0 := by decide +kernel

private def box36653_11_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram560_run0.bind (run row36653Orientation.signs 8 0x85328241324142314321438032604286))).map Grid.toRows)
private def box36653_11_gram560_run8 : Option (Grid 11) := box36653_11_gram560_run8Rows.map Grid.ofRows
private theorem box36653_11_gram560_run8_eq : (box36653_11_gram560_run0.bind (run row36653Orientation.signs 8 0x85328241324142314321438032604286)) = box36653_11_gram560_run8 := by decide +kernel

private theorem box36653_11_gram560_run : box36653_11_gram558_right.bind (run row36653Orientation.signs 16 0x8532824132414231432143803260428664536582408153804380318082508150) = box36653_11_gram560_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x8532824132414231432143803260428664536582408153804380318082508150 box36653_11_gram560_run0_eq (box36653_11_gram560_run8_eq)

def box36653_11_gram560 : Tree 11 := .close 16 0x8532824132414231432143803260428664536582408153804380318082508150
private theorem box36653_11_gram560_checked : box36653_11_gram560.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram558_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram560_run (by decide +kernel)

def box36653_11_gram558 : Tree 11 := .split 8 0x53a8a3844380405154a14210a1852150 0 8 (112041907122222) box36653_11_gram559 box36653_11_gram560
private theorem box36653_11_gram558_checked : box36653_11_gram558.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram556_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram558_run box36653_11_gram558_left_eq box36653_11_gram558_right_eq box36653_11_gram559_checked box36653_11_gram560_checked

def box36653_11_gram556 : Tree 11 := .split 3 0x531031808150 0 5 (161947168607978) box36653_11_gram557 box36653_11_gram558
private theorem box36653_11_gram556_checked : box36653_11_gram556.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram548_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram556_run box36653_11_gram556_left_eq box36653_11_gram556_right_eq box36653_11_gram557_checked box36653_11_gram558_checked

def box36653_11_gram548 : Tree 11 := .split 0 0x0 5 8 (-74612961007905) box36653_11_gram549 box36653_11_gram556
private theorem box36653_11_gram548_checked : box36653_11_gram548.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram547_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram548_run box36653_11_gram548_left_eq box36653_11_gram548_right_eq box36653_11_gram549_checked box36653_11_gram556_checked

private def box36653_11_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram547_right.bind (run row36653Orientation.signs 6 0xa083a3844380321040833180))).map Grid.toRows)
private def box36653_11_gram561_run0 : Option (Grid 11) := box36653_11_gram561_run0Rows.map Grid.ofRows
private theorem box36653_11_gram561_run0_eq : (box36653_11_gram547_right.bind (run row36653Orientation.signs 6 0xa083a3844380321040833180)) = box36653_11_gram561_run0 := by decide +kernel

private theorem box36653_11_gram561_run : box36653_11_gram547_right.bind (run row36653Orientation.signs 6 0xa083a3844380321040833180) = box36653_11_gram561_run0 :=
  box36653_11_gram561_run0_eq

private def box36653_11_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram561_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram561_left : Option (Grid 11) := box36653_11_gram561_leftRows.map Grid.ofRows
private theorem box36653_11_gram561_left_eq : splitChild? row36653Orientation.signs box36653_11_gram561_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram561_left := by decide +kernel

private def box36653_11_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram561_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram561_right : Option (Grid 11) := box36653_11_gram561_rightRows.map Grid.ofRows
private theorem box36653_11_gram561_right_eq : splitChild? row36653Orientation.signs box36653_11_gram561_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram561_right := by decide +kernel

private def box36653_11_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram561_left.bind (run row36653Orientation.signs 1 0x6580))).map Grid.toRows)
private def box36653_11_gram562_run0 : Option (Grid 11) := box36653_11_gram562_run0Rows.map Grid.ofRows
private theorem box36653_11_gram562_run0_eq : (box36653_11_gram561_left.bind (run row36653Orientation.signs 1 0x6580)) = box36653_11_gram562_run0 := by decide +kernel

private theorem box36653_11_gram562_run : box36653_11_gram561_left.bind (run row36653Orientation.signs 1 0x6580) = box36653_11_gram562_run0 :=
  box36653_11_gram562_run0_eq

private def box36653_11_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram562_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram562_left : Option (Grid 11) := box36653_11_gram562_leftRows.map Grid.ofRows
private theorem box36653_11_gram562_left_eq : splitChild? row36653Orientation.signs box36653_11_gram562_run0 0 0 0 5 (161947168607978) false = box36653_11_gram562_left := by decide +kernel

private def box36653_11_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram562_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram562_right : Option (Grid 11) := box36653_11_gram562_rightRows.map Grid.ofRows
private theorem box36653_11_gram562_right_eq : splitChild? row36653Orientation.signs box36653_11_gram562_run0 0 0 0 5 (161947168607978) true = box36653_11_gram562_right := by decide +kernel

private def box36653_11_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram562_left.bind (run row36653Orientation.signs 8 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130532061203120321053a8318081502150))).map Grid.toRows)
private def box36653_11_gram563_run0 : Option (Grid 11) := box36653_11_gram563_run0Rows.map Grid.ofRows
private theorem box36653_11_gram563_run0_eq : (box36653_11_gram562_left.bind (run row36653Orientation.signs 8 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130532061203120321053a8318081502150)) = box36653_11_gram563_run0 := by decide +kernel

private def box36653_11_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram563_run0.bind (run row36653Orientation.signs 8 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130))).map Grid.toRows)
private def box36653_11_gram563_run8 : Option (Grid 11) := box36653_11_gram563_run8Rows.map Grid.ofRows
private theorem box36653_11_gram563_run8_eq : (box36653_11_gram563_run0.bind (run row36653Orientation.signs 8 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130)) = box36653_11_gram563_run8 := by decide +kernel

private def box36653_11_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram563_run8.bind (run row36653Orientation.signs 8 0x4086648560526532325140516531643154315380315065205320321053a8))).map Grid.toRows)
private def box36653_11_gram563_run16 : Option (Grid 11) := box36653_11_gram563_run16Rows.map Grid.ofRows
private theorem box36653_11_gram563_run16_eq : (box36653_11_gram563_run8.bind (run row36653Orientation.signs 8 0x4086648560526532325140516531643154315380315065205320321053a8)) = box36653_11_gram563_run16 := by decide +kernel

private def box36653_11_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram563_run16.bind (run row36653Orientation.signs 7 0x4086648560526532325140516531))).map Grid.toRows)
private def box36653_11_gram563_run24 : Option (Grid 11) := box36653_11_gram563_run24Rows.map Grid.ofRows
private theorem box36653_11_gram563_run24_eq : (box36653_11_gram563_run16.bind (run row36653Orientation.signs 7 0x4086648560526532325140516531)) = box36653_11_gram563_run24 := by decide +kernel

private theorem box36653_11_gram563_run : box36653_11_gram562_left.bind (run row36653Orientation.signs 31 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130532061203120321053a8318081502150) = box36653_11_gram563_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130532061203120321053a8318081502150 box36653_11_gram563_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130 box36653_11_gram563_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x4086648560526532325140516531643154315380315065205320321053a8 box36653_11_gram563_run16_eq (box36653_11_gram563_run24_eq)))

def box36653_11_gram563 : Tree 11 := .close 31 0x4086648560526532325140516531643154315380315065205320321053a86184a354645360525431318081508130532061203120321053a8318081502150
private theorem box36653_11_gram563_checked : box36653_11_gram563.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram562_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram563_run (by decide +kernel)

private def box36653_11_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram562_right.bind (run row36653Orientation.signs 8 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120321053a8618460526580318081502150))).map Grid.toRows)
private def box36653_11_gram564_run0 : Option (Grid 11) := box36653_11_gram564_run0Rows.map Grid.ofRows
private theorem box36653_11_gram564_run0_eq : (box36653_11_gram562_right.bind (run row36653Orientation.signs 8 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120321053a8618460526580318081502150)) = box36653_11_gram564_run0 := by decide +kernel

private def box36653_11_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram564_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120))).map Grid.toRows)
private def box36653_11_gram564_run8 : Option (Grid 11) := box36653_11_gram564_run8Rows.map Grid.ofRows
private theorem box36653_11_gram564_run8_eq : (box36653_11_gram564_run0.bind (run row36653Orientation.signs 8 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120)) = box36653_11_gram564_run8 := by decide +kernel

private def box36653_11_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram564_run8.bind (run row36653Orientation.signs 8 0x40864063605240516531315065205320321053a86184a354))).map Grid.toRows)
private def box36653_11_gram564_run16 : Option (Grid 11) := box36653_11_gram564_run16Rows.map Grid.ofRows
private theorem box36653_11_gram564_run16_eq : (box36653_11_gram564_run8.bind (run row36653Orientation.signs 8 0x40864063605240516531315065205320321053a86184a354)) = box36653_11_gram564_run16 := by decide +kernel

private def box36653_11_gram564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram564_run16.bind (run row36653Orientation.signs 4 0x4086406360524051))).map Grid.toRows)
private def box36653_11_gram564_run24 : Option (Grid 11) := box36653_11_gram564_run24Rows.map Grid.ofRows
private theorem box36653_11_gram564_run24_eq : (box36653_11_gram564_run16.bind (run row36653Orientation.signs 4 0x4086406360524051)) = box36653_11_gram564_run24 := by decide +kernel

private theorem box36653_11_gram564_run : box36653_11_gram562_right.bind (run row36653Orientation.signs 28 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120321053a8618460526580318081502150) = box36653_11_gram564_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120321053a8618460526580318081502150 box36653_11_gram564_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120 box36653_11_gram564_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x40864063605240516531315065205320321053a86184a354 box36653_11_gram564_run16_eq (box36653_11_gram564_run24_eq)))

def box36653_11_gram564 : Tree 11 := .close 28 0x40864063605240516531315065205320321053a86184a35464315431318064308130532061203120321053a8618460526580318081502150
private theorem box36653_11_gram564_checked : box36653_11_gram564.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram562_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram564_run (by decide +kernel)

def box36653_11_gram562 : Tree 11 := .split 1 0x6580 0 5 (161947168607978) box36653_11_gram563 box36653_11_gram564
private theorem box36653_11_gram562_checked : box36653_11_gram562.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram561_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram562_run box36653_11_gram562_left_eq box36653_11_gram562_right_eq box36653_11_gram563_checked box36653_11_gram564_checked

private def box36653_11_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram561_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram565_run0 : Option (Grid 11) := box36653_11_gram565_run0Rows.map Grid.ofRows
private theorem box36653_11_gram565_run0_eq : (box36653_11_gram561_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram565_run0 := by decide +kernel

private theorem box36653_11_gram565_run : box36653_11_gram561_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram565_run0 :=
  box36653_11_gram565_run0_eq

private def box36653_11_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram565_run0 0 0 0 5 (161947168607978) false).map Grid.toRows)
private def box36653_11_gram565_left : Option (Grid 11) := box36653_11_gram565_leftRows.map Grid.ofRows
private theorem box36653_11_gram565_left_eq : splitChild? row36653Orientation.signs box36653_11_gram565_run0 0 0 0 5 (161947168607978) false = box36653_11_gram565_left := by decide +kernel

private def box36653_11_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram565_run0 0 0 0 5 (161947168607978) true).map Grid.toRows)
private def box36653_11_gram565_right : Option (Grid 11) := box36653_11_gram565_rightRows.map Grid.ofRows
private theorem box36653_11_gram565_right_eq : splitChild? row36653Orientation.signs box36653_11_gram565_run0 0 0 0 5 (161947168607978) true = box36653_11_gram565_right := by decide +kernel

private def box36653_11_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram565_left.bind (run row36653Orientation.signs 8 0xa085a054a083805354313150853053a8a354543153a8a340a052a28553803180825081505320))).map Grid.toRows)
private def box36653_11_gram566_run0 : Option (Grid 11) := box36653_11_gram566_run0Rows.map Grid.ofRows
private theorem box36653_11_gram566_run0_eq : (box36653_11_gram565_left.bind (run row36653Orientation.signs 8 0xa085a054a083805354313150853053a8a354543153a8a340a052a28553803180825081505320)) = box36653_11_gram566_run0 := by decide +kernel

private def box36653_11_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram566_run0.bind (run row36653Orientation.signs 8 0xa085a054a083805354313150853053a8a354543153a8))).map Grid.toRows)
private def box36653_11_gram566_run8 : Option (Grid 11) := box36653_11_gram566_run8Rows.map Grid.ofRows
private theorem box36653_11_gram566_run8_eq : (box36653_11_gram566_run0.bind (run row36653Orientation.signs 8 0xa085a054a083805354313150853053a8a354543153a8)) = box36653_11_gram566_run8 := by decide +kernel

private def box36653_11_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram566_run8.bind (run row36653Orientation.signs 3 0xa085a054a083))).map Grid.toRows)
private def box36653_11_gram566_run16 : Option (Grid 11) := box36653_11_gram566_run16Rows.map Grid.ofRows
private theorem box36653_11_gram566_run16_eq : (box36653_11_gram566_run8.bind (run row36653Orientation.signs 3 0xa085a054a083)) = box36653_11_gram566_run16 := by decide +kernel

private theorem box36653_11_gram566_run : box36653_11_gram565_left.bind (run row36653Orientation.signs 19 0xa085a054a083805354313150853053a8a354543153a8a340a052a28553803180825081505320) = box36653_11_gram566_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa085a054a083805354313150853053a8a354543153a8a340a052a28553803180825081505320 box36653_11_gram566_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa085a054a083805354313150853053a8a354543153a8 box36653_11_gram566_run8_eq (box36653_11_gram566_run16_eq))

def box36653_11_gram566 : Tree 11 := .close 19 0xa085a054a083805354313150853053a8a354543153a8a340a052a28553803180825081505320
private theorem box36653_11_gram566_checked : box36653_11_gram566.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram565_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram566_run (by decide +kernel)

private def box36653_11_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram565_right.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a35465434051543153805320312054103210318081502150))).map Grid.toRows)
private def box36653_11_gram567_run0 : Option (Grid 11) := box36653_11_gram567_run0Rows.map Grid.ofRows
private theorem box36653_11_gram567_run0_eq : (box36653_11_gram565_right.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a35465434051543153805320312054103210318081502150)) = box36653_11_gram567_run0 := by decide +kernel

private def box36653_11_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram567_run0.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a354654340515431))).map Grid.toRows)
private def box36653_11_gram567_run8 : Option (Grid 11) := box36653_11_gram567_run8Rows.map Grid.ofRows
private theorem box36653_11_gram567_run8_eq : (box36653_11_gram567_run0.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a354654340515431)) = box36653_11_gram567_run8 := by decide +kernel

private def box36653_11_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram567_run8.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a35465436052))).map Grid.toRows)
private def box36653_11_gram567_run16 : Option (Grid 11) := box36653_11_gram567_run16Rows.map Grid.ofRows
private theorem box36653_11_gram567_run16_eq : (box36653_11_gram567_run8.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a35465436052)) = box36653_11_gram567_run16 := by decide +kernel

private def box36653_11_gram567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram567_run16.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052))).map Grid.toRows)
private def box36653_11_gram567_run24 : Option (Grid 11) := box36653_11_gram567_run24Rows.map Grid.ofRows
private theorem box36653_11_gram567_run24_eq : (box36653_11_gram567_run16.bind (run row36653Orientation.signs 8 0x541054864086648565845463605240516531643154314380316065206184406364536052)) = box36653_11_gram567_run24 := by decide +kernel

private def box36653_11_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram567_run24.bind (run row36653Orientation.signs 8 0x5410548640866485658454636052405165316431))).map Grid.toRows)
private def box36653_11_gram567_run32 : Option (Grid 11) := box36653_11_gram567_run32Rows.map Grid.ofRows
private theorem box36653_11_gram567_run32_eq : (box36653_11_gram567_run24.bind (run row36653Orientation.signs 8 0x5410548640866485658454636052405165316431)) = box36653_11_gram567_run32 := by decide +kernel

private def box36653_11_gram567_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram567_run32.bind (run row36653Orientation.signs 2 0x54105486))).map Grid.toRows)
private def box36653_11_gram567_run40 : Option (Grid 11) := box36653_11_gram567_run40Rows.map Grid.ofRows
private theorem box36653_11_gram567_run40_eq : (box36653_11_gram567_run32.bind (run row36653Orientation.signs 2 0x54105486)) = box36653_11_gram567_run40 := by decide +kernel

private theorem box36653_11_gram567_run : box36653_11_gram565_right.bind (run row36653Orientation.signs 42 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a35465434051543153805320312054103210318081502150) = box36653_11_gram567_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a35465434051543153805320312054103210318081502150 box36653_11_gram567_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a354654340515431 box36653_11_gram567_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a35465436052 box36653_11_gram567_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x541054864086648565845463605240516531643154314380316065206184406364536052 box36653_11_gram567_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x5410548640866485658454636052405165316431 box36653_11_gram567_run32_eq (box36653_11_gram567_run40_eq)))))

def box36653_11_gram567 : Tree 11 := .close 42 0x541054864086648565845463605240516531643154314380316065206184406364536052543143806520612053a8a3546543605240515431438053a8a35465434051543153805320312054103210318081502150
private theorem box36653_11_gram567_checked : box36653_11_gram567.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram565_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram567_run (by decide +kernel)

def box36653_11_gram565 : Tree 11 := .split 1 0x53a8 0 5 (161947168607978) box36653_11_gram566 box36653_11_gram567
private theorem box36653_11_gram565_checked : box36653_11_gram565.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram561_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram565_run box36653_11_gram565_left_eq box36653_11_gram565_right_eq box36653_11_gram566_checked box36653_11_gram567_checked

def box36653_11_gram561 : Tree 11 := .split 6 0xa083a3844380321040833180 5 8 (-74612961007905) box36653_11_gram562 box36653_11_gram565
private theorem box36653_11_gram561_checked : box36653_11_gram561.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram547_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram561_run box36653_11_gram561_left_eq box36653_11_gram561_right_eq box36653_11_gram562_checked box36653_11_gram565_checked

def box36653_11_gram547 : Tree 11 := .split 1 0x2150 0 8 (124518222493661) box36653_11_gram548 box36653_11_gram561
private theorem box36653_11_gram547_checked : box36653_11_gram547.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram546_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram547_run box36653_11_gram547_left_eq box36653_11_gram547_right_eq box36653_11_gram548_checked box36653_11_gram561_checked

private def box36653_11_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram546_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram568_run0 : Option (Grid 11) := box36653_11_gram568_run0Rows.map Grid.ofRows
private theorem box36653_11_gram568_run0_eq : (box36653_11_gram546_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram568_run0 := by decide +kernel

private theorem box36653_11_gram568_run : box36653_11_gram546_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram568_run0 :=
  box36653_11_gram568_run0_eq

private def box36653_11_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram568_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram568_left : Option (Grid 11) := box36653_11_gram568_leftRows.map Grid.ofRows
private theorem box36653_11_gram568_left_eq : splitChild? row36653Orientation.signs box36653_11_gram568_run0 0 0 0 8 (124518222493661) false = box36653_11_gram568_left := by decide +kernel

private def box36653_11_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram568_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram568_right : Option (Grid 11) := box36653_11_gram568_rightRows.map Grid.ofRows
private theorem box36653_11_gram568_right_eq : splitChild? row36653Orientation.signs box36653_11_gram568_run0 0 0 0 8 (124518222493661) true = box36653_11_gram568_right := by decide +kernel

private theorem box36653_11_gram569_run : box36653_11_gram568_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram568_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram568_left

private def box36653_11_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram568_left 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram569_left : Option (Grid 11) := box36653_11_gram569_leftRows.map Grid.ofRows
private theorem box36653_11_gram569_left_eq : splitChild? row36653Orientation.signs box36653_11_gram568_left 0 0 5 8 (-74612961007905) false = box36653_11_gram569_left := by decide +kernel

private def box36653_11_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram568_left 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram569_right : Option (Grid 11) := box36653_11_gram569_rightRows.map Grid.ofRows
private theorem box36653_11_gram569_right_eq : splitChild? row36653Orientation.signs box36653_11_gram568_left 0 0 5 8 (-74612961007905) true = box36653_11_gram569_right := by decide +kernel

private def box36653_11_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram569_left.bind (run row36653Orientation.signs 8 0x60323260a38443804210321031808150))).map Grid.toRows)
private def box36653_11_gram570_run0 : Option (Grid 11) := box36653_11_gram570_run0Rows.map Grid.ofRows
private theorem box36653_11_gram570_run0_eq : (box36653_11_gram569_left.bind (run row36653Orientation.signs 8 0x60323260a38443804210321031808150)) = box36653_11_gram570_run0 := by decide +kernel

private theorem box36653_11_gram570_run : box36653_11_gram569_left.bind (run row36653Orientation.signs 8 0x60323260a38443804210321031808150) = box36653_11_gram570_run0 :=
  box36653_11_gram570_run0_eq

private def box36653_11_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram570_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram570_left : Option (Grid 11) := box36653_11_gram570_leftRows.map Grid.ofRows
private theorem box36653_11_gram570_left_eq : splitChild? row36653Orientation.signs box36653_11_gram570_run0 0 0 0 5 (186899799350856) false = box36653_11_gram570_left := by decide +kernel

private def box36653_11_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram570_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram570_right : Option (Grid 11) := box36653_11_gram570_rightRows.map Grid.ofRows
private theorem box36653_11_gram570_right_eq : splitChild? row36653Orientation.signs box36653_11_gram570_run0 0 0 0 5 (186899799350856) true = box36653_11_gram570_right := by decide +kernel

private def box36653_11_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram570_left.bind (run row36653Orientation.signs 8 0x61846483405143805320612032104085318081502150))).map Grid.toRows)
private def box36653_11_gram571_run0 : Option (Grid 11) := box36653_11_gram571_run0Rows.map Grid.ofRows
private theorem box36653_11_gram571_run0_eq : (box36653_11_gram570_left.bind (run row36653Orientation.signs 8 0x61846483405143805320612032104085318081502150)) = box36653_11_gram571_run0 := by decide +kernel

private def box36653_11_gram571_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram571_run0.bind (run row36653Orientation.signs 3 0x618464834051))).map Grid.toRows)
private def box36653_11_gram571_run8 : Option (Grid 11) := box36653_11_gram571_run8Rows.map Grid.ofRows
private theorem box36653_11_gram571_run8_eq : (box36653_11_gram571_run0.bind (run row36653Orientation.signs 3 0x618464834051)) = box36653_11_gram571_run8 := by decide +kernel

private theorem box36653_11_gram571_run : box36653_11_gram570_left.bind (run row36653Orientation.signs 11 0x61846483405143805320612032104085318081502150) = box36653_11_gram571_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61846483405143805320612032104085318081502150 box36653_11_gram571_run0_eq (box36653_11_gram571_run8_eq)

private def box36653_11_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram571_run8 0 0 0 8 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram571_left : Option (Grid 11) := box36653_11_gram571_leftRows.map Grid.ofRows
private theorem box36653_11_gram571_left_eq : splitChild? row36653Orientation.signs box36653_11_gram571_run8 0 0 0 8 (112041907122222) false = box36653_11_gram571_left := by decide +kernel

private def box36653_11_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram571_run8 0 0 0 8 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram571_right : Option (Grid 11) := box36653_11_gram571_rightRows.map Grid.ofRows
private theorem box36653_11_gram571_right_eq : splitChild? row36653Orientation.signs box36653_11_gram571_run8 0 0 0 8 (112041907122222) true = box36653_11_gram571_right := by decide +kernel

private def box36653_11_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram571_left.bind (run row36653Orientation.signs 8 0x4086608464536052405242514051653154314321438053a842866184a35440516431543153804380318082508150))).map Grid.toRows)
private def box36653_11_gram572_run0 : Option (Grid 11) := box36653_11_gram572_run0Rows.map Grid.ofRows
private theorem box36653_11_gram572_run0_eq : (box36653_11_gram571_left.bind (run row36653Orientation.signs 8 0x4086608464536052405242514051653154314321438053a842866184a35440516431543153804380318082508150)) = box36653_11_gram572_run0 := by decide +kernel

private def box36653_11_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram572_run0.bind (run row36653Orientation.signs 8 0x4086608464536052405242514051653154314321438053a842866184a354))).map Grid.toRows)
private def box36653_11_gram572_run8 : Option (Grid 11) := box36653_11_gram572_run8Rows.map Grid.ofRows
private theorem box36653_11_gram572_run8_eq : (box36653_11_gram572_run0.bind (run row36653Orientation.signs 8 0x4086608464536052405242514051653154314321438053a842866184a354)) = box36653_11_gram572_run8 := by decide +kernel

private def box36653_11_gram572_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram572_run8.bind (run row36653Orientation.signs 7 0x4086608464536052405242514051))).map Grid.toRows)
private def box36653_11_gram572_run16 : Option (Grid 11) := box36653_11_gram572_run16Rows.map Grid.ofRows
private theorem box36653_11_gram572_run16_eq : (box36653_11_gram572_run8.bind (run row36653Orientation.signs 7 0x4086608464536052405242514051)) = box36653_11_gram572_run16 := by decide +kernel

private theorem box36653_11_gram572_run : box36653_11_gram571_left.bind (run row36653Orientation.signs 23 0x4086608464536052405242514051653154314321438053a842866184a35440516431543153804380318082508150) = box36653_11_gram572_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x4086608464536052405242514051653154314321438053a842866184a35440516431543153804380318082508150 box36653_11_gram572_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x4086608464536052405242514051653154314321438053a842866184a354 box36653_11_gram572_run8_eq (box36653_11_gram572_run16_eq))

def box36653_11_gram572 : Tree 11 := .close 23 0x4086608464536052405242514051653154314321438053a842866184a35440516431543153804380318082508150
private theorem box36653_11_gram572_checked : box36653_11_gram572.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram571_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram572_run (by decide +kernel)

private def box36653_11_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram571_right.bind (run row36653Orientation.signs 8 0x40864063645360524051653165205320321053a86184a35460526431543165805380438031808150))).map Grid.toRows)
private def box36653_11_gram573_run0 : Option (Grid 11) := box36653_11_gram573_run0Rows.map Grid.ofRows
private theorem box36653_11_gram573_run0_eq : (box36653_11_gram571_right.bind (run row36653Orientation.signs 8 0x40864063645360524051653165205320321053a86184a35460526431543165805380438031808150)) = box36653_11_gram573_run0 := by decide +kernel

private def box36653_11_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram573_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051653165205320321053a86184a354))).map Grid.toRows)
private def box36653_11_gram573_run8 : Option (Grid 11) := box36653_11_gram573_run8Rows.map Grid.ofRows
private theorem box36653_11_gram573_run8_eq : (box36653_11_gram573_run0.bind (run row36653Orientation.signs 8 0x40864063645360524051653165205320321053a86184a354)) = box36653_11_gram573_run8 := by decide +kernel

private def box36653_11_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram573_run8.bind (run row36653Orientation.signs 4 0x4086406364536052))).map Grid.toRows)
private def box36653_11_gram573_run16 : Option (Grid 11) := box36653_11_gram573_run16Rows.map Grid.ofRows
private theorem box36653_11_gram573_run16_eq : (box36653_11_gram573_run8.bind (run row36653Orientation.signs 4 0x4086406364536052)) = box36653_11_gram573_run16 := by decide +kernel

private theorem box36653_11_gram573_run : box36653_11_gram571_right.bind (run row36653Orientation.signs 20 0x40864063645360524051653165205320321053a86184a35460526431543165805380438031808150) = box36653_11_gram573_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x40864063645360524051653165205320321053a86184a35460526431543165805380438031808150 box36653_11_gram573_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x40864063645360524051653165205320321053a86184a354 box36653_11_gram573_run8_eq (box36653_11_gram573_run16_eq))

def box36653_11_gram573 : Tree 11 := .close 20 0x40864063645360524051653165205320321053a86184a35460526431543165805380438031808150
private theorem box36653_11_gram573_checked : box36653_11_gram573.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram571_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram573_run (by decide +kernel)

def box36653_11_gram571 : Tree 11 := .split 11 0x61846483405143805320612032104085318081502150 0 8 (112041907122222) box36653_11_gram572 box36653_11_gram573
private theorem box36653_11_gram571_checked : box36653_11_gram571.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram570_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram571_run box36653_11_gram571_left_eq box36653_11_gram571_right_eq box36653_11_gram572_checked box36653_11_gram573_checked

private def box36653_11_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram570_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a354645360526132405154314380813065205320612031203210408560524051658054803180815021506520))).map Grid.toRows)
private def box36653_11_gram574_run0 : Option (Grid 11) := box36653_11_gram574_run0Rows.map Grid.ofRows
private theorem box36653_11_gram574_run0_eq : (box36653_11_gram570_right.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a354645360526132405154314380813065205320612031203210408560524051658054803180815021506520)) = box36653_11_gram574_run0 := by decide +kernel

private def box36653_11_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram574_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a3546453605261324051543143808130652053206120312032104085))).map Grid.toRows)
private def box36653_11_gram574_run8 : Option (Grid 11) := box36653_11_gram574_run8Rows.map Grid.ofRows
private theorem box36653_11_gram574_run8_eq : (box36653_11_gram574_run0.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a3546453605261324051543143808130652053206120312032104085)) = box36653_11_gram574_run8 := by decide +kernel

private def box36653_11_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram574_run8.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a35464536052613240515431))).map Grid.toRows)
private def box36653_11_gram574_run16 : Option (Grid 11) := box36653_11_gram574_run16Rows.map Grid.ofRows
private theorem box36653_11_gram574_run16_eq : (box36653_11_gram574_run8.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a35464536052613240515431)) = box36653_11_gram574_run16 := by decide +kernel

private def box36653_11_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram574_run16.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a3546143605240516431543143806520))).map Grid.toRows)
private def box36653_11_gram574_run24 : Option (Grid 11) := box36653_11_gram574_run24Rows.map Grid.ofRows
private theorem box36653_11_gram574_run24_eq : (box36653_11_gram574_run16.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a3546143605240516431543143806520)) = box36653_11_gram574_run24 := by decide +kernel

private def box36653_11_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram574_run24.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8))).map Grid.toRows)
private def box36653_11_gram574_run32 : Option (Grid 11) := box36653_11_gram574_run32Rows.map Grid.ofRows
private theorem box36653_11_gram574_run32_eq : (box36653_11_gram574_run24.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8)) = box36653_11_gram574_run32 := by decide +kernel

private def box36653_11_gram574_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram574_run32.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063))).map Grid.toRows)
private def box36653_11_gram574_run40 : Option (Grid 11) := box36653_11_gram574_run40Rows.map Grid.ofRows
private theorem box36653_11_gram574_run40_eq : (box36653_11_gram574_run32.bind (run row36653Orientation.signs 8 0x4086608440636453605240515431438031606520651053a8a3544063)) = box36653_11_gram574_run40 := by decide +kernel

private def box36653_11_gram574_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram574_run40.bind (run row36653Orientation.signs 6 0x408660844063645360524051))).map Grid.toRows)
private def box36653_11_gram574_run48 : Option (Grid 11) := box36653_11_gram574_run48Rows.map Grid.ofRows
private theorem box36653_11_gram574_run48_eq : (box36653_11_gram574_run40.bind (run row36653Orientation.signs 6 0x408660844063645360524051)) = box36653_11_gram574_run48 := by decide +kernel

private theorem box36653_11_gram574_run : box36653_11_gram570_right.bind (run row36653Orientation.signs 54 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a354645360526132405154314380813065205320612031203210408560524051658054803180815021506520) = box36653_11_gram574_run48 :=
  run_from_eq row36653Orientation.signs 8 46 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a354645360526132405154314380813065205320612031203210408560524051658054803180815021506520 box36653_11_gram574_run0_eq (run_from_eq row36653Orientation.signs 8 38 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a3546453605261324051543143808130652053206120312032104085 box36653_11_gram574_run8_eq (run_from_eq row36653Orientation.signs 8 30 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a35464536052613240515431 box36653_11_gram574_run16_eq (run_from_eq row36653Orientation.signs 8 22 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a3546143605240516431543143806520 box36653_11_gram574_run24_eq (run_from_eq row36653Orientation.signs 8 14 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8 box36653_11_gram574_run32_eq (run_from_eq row36653Orientation.signs 8 6 0x4086608440636453605240515431438031606520651053a8a3544063 box36653_11_gram574_run40_eq (box36653_11_gram574_run48_eq))))))

def box36653_11_gram574 : Tree 11 := .close 54 0x4086608440636453605240515431438031606520651053a8a3544063614360524051653154314380652053a8a354614360524051643154314380652053a86184a354645360526132405154314380813065205320612031203210408560524051658054803180815021506520
private theorem box36653_11_gram574_checked : box36653_11_gram574.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram570_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram574_run (by decide +kernel)

def box36653_11_gram570 : Tree 11 := .split 8 0x60323260a38443804210321031808150 0 5 (186899799350856) box36653_11_gram571 box36653_11_gram574
private theorem box36653_11_gram570_checked : box36653_11_gram570.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram569_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram570_run box36653_11_gram570_left_eq box36653_11_gram570_right_eq box36653_11_gram571_checked box36653_11_gram574_checked

private theorem box36653_11_gram575_run : box36653_11_gram569_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram569_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram569_right

private def box36653_11_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram569_right 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram575_left : Option (Grid 11) := box36653_11_gram575_leftRows.map Grid.ofRows
private theorem box36653_11_gram575_left_eq : splitChild? row36653Orientation.signs box36653_11_gram569_right 0 0 0 5 (186899799350856) false = box36653_11_gram575_left := by decide +kernel

private def box36653_11_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram569_right 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram575_right : Option (Grid 11) := box36653_11_gram575_rightRows.map Grid.ofRows
private theorem box36653_11_gram575_right_eq : splitChild? row36653Orientation.signs box36653_11_gram569_right 0 0 0 5 (186899799350856) true = box36653_11_gram575_right := by decide +kernel

private def box36653_11_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram575_left.bind (run row36653Orientation.signs 7 0x6120531042104051318081502150))).map Grid.toRows)
private def box36653_11_gram576_run0 : Option (Grid 11) := box36653_11_gram576_run0Rows.map Grid.ofRows
private theorem box36653_11_gram576_run0_eq : (box36653_11_gram575_left.bind (run row36653Orientation.signs 7 0x6120531042104051318081502150)) = box36653_11_gram576_run0 := by decide +kernel

private theorem box36653_11_gram576_run : box36653_11_gram575_left.bind (run row36653Orientation.signs 7 0x6120531042104051318081502150) = box36653_11_gram576_run0 :=
  box36653_11_gram576_run0_eq

private def box36653_11_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram576_run0 0 0 0 8 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram576_left : Option (Grid 11) := box36653_11_gram576_leftRows.map Grid.ofRows
private theorem box36653_11_gram576_left_eq : splitChild? row36653Orientation.signs box36653_11_gram576_run0 0 0 0 8 (112041907122222) false = box36653_11_gram576_left := by decide +kernel

private def box36653_11_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram576_run0 0 0 0 8 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram576_right : Option (Grid 11) := box36653_11_gram576_rightRows.map Grid.ofRows
private theorem box36653_11_gram576_right_eq : splitChild? row36653Orientation.signs box36653_11_gram576_run0 0 0 0 8 (112041907122222) true = box36653_11_gram576_right := by decide +kernel

private def box36653_11_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram576_left.bind (run row36653Orientation.signs 8 0x81438142314242314321438032104286645365824081423153804380318082508150))).map Grid.toRows)
private def box36653_11_gram577_run0 : Option (Grid 11) := box36653_11_gram577_run0Rows.map Grid.ofRows
private theorem box36653_11_gram577_run0_eq : (box36653_11_gram576_left.bind (run row36653Orientation.signs 8 0x81438142314242314321438032104286645365824081423153804380318082508150)) = box36653_11_gram577_run0 := by decide +kernel

private def box36653_11_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram577_run0.bind (run row36653Orientation.signs 8 0x814381423142423143214380321042866453))).map Grid.toRows)
private def box36653_11_gram577_run8 : Option (Grid 11) := box36653_11_gram577_run8Rows.map Grid.ofRows
private theorem box36653_11_gram577_run8_eq : (box36653_11_gram577_run0.bind (run row36653Orientation.signs 8 0x814381423142423143214380321042866453)) = box36653_11_gram577_run8 := by decide +kernel

private def box36653_11_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram577_run8.bind (run row36653Orientation.signs 1 0x8143))).map Grid.toRows)
private def box36653_11_gram577_run16 : Option (Grid 11) := box36653_11_gram577_run16Rows.map Grid.ofRows
private theorem box36653_11_gram577_run16_eq : (box36653_11_gram577_run8.bind (run row36653Orientation.signs 1 0x8143)) = box36653_11_gram577_run16 := by decide +kernel

private theorem box36653_11_gram577_run : box36653_11_gram576_left.bind (run row36653Orientation.signs 17 0x81438142314242314321438032104286645365824081423153804380318082508150) = box36653_11_gram577_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x81438142314242314321438032104286645365824081423153804380318082508150 box36653_11_gram577_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x814381423142423143214380321042866453 box36653_11_gram577_run8_eq (box36653_11_gram577_run16_eq))

def box36653_11_gram577 : Tree 11 := .close 17 0x81438142314242314321438032104286645365824081423153804380318082508150
private theorem box36653_11_gram577_checked : box36653_11_gram577.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram576_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram577_run (by decide +kernel)

private def box36653_11_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram576_right.bind (run row36653Orientation.signs 8 0x31646453615365823142824132415431423143214380321053a84286a3846184645365824051543153804380318082508150))).map Grid.toRows)
private def box36653_11_gram578_run0 : Option (Grid 11) := box36653_11_gram578_run0Rows.map Grid.ofRows
private theorem box36653_11_gram578_run0_eq : (box36653_11_gram576_right.bind (run row36653Orientation.signs 8 0x31646453615365823142824132415431423143214380321053a84286a3846184645365824051543153804380318082508150)) = box36653_11_gram578_run0 := by decide +kernel

private def box36653_11_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram578_run0.bind (run row36653Orientation.signs 8 0x31646453615365823142824132415431423143214380321053a84286a38461846453))).map Grid.toRows)
private def box36653_11_gram578_run8 : Option (Grid 11) := box36653_11_gram578_run8Rows.map Grid.ofRows
private theorem box36653_11_gram578_run8_eq : (box36653_11_gram578_run0.bind (run row36653Orientation.signs 8 0x31646453615365823142824132415431423143214380321053a84286a38461846453)) = box36653_11_gram578_run8 := by decide +kernel

private def box36653_11_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram578_run8.bind (run row36653Orientation.signs 8 0x316464536153658231428241324154314231))).map Grid.toRows)
private def box36653_11_gram578_run16 : Option (Grid 11) := box36653_11_gram578_run16Rows.map Grid.ofRows
private theorem box36653_11_gram578_run16_eq : (box36653_11_gram578_run8.bind (run row36653Orientation.signs 8 0x316464536153658231428241324154314231)) = box36653_11_gram578_run16 := by decide +kernel

private def box36653_11_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram578_run16.bind (run row36653Orientation.signs 1 0x3164))).map Grid.toRows)
private def box36653_11_gram578_run24 : Option (Grid 11) := box36653_11_gram578_run24Rows.map Grid.ofRows
private theorem box36653_11_gram578_run24_eq : (box36653_11_gram578_run16.bind (run row36653Orientation.signs 1 0x3164)) = box36653_11_gram578_run24 := by decide +kernel

private theorem box36653_11_gram578_run : box36653_11_gram576_right.bind (run row36653Orientation.signs 25 0x31646453615365823142824132415431423143214380321053a84286a3846184645365824051543153804380318082508150) = box36653_11_gram578_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x31646453615365823142824132415431423143214380321053a84286a3846184645365824051543153804380318082508150 box36653_11_gram578_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x31646453615365823142824132415431423143214380321053a84286a38461846453 box36653_11_gram578_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x316464536153658231428241324154314231 box36653_11_gram578_run16_eq (box36653_11_gram578_run24_eq)))

def box36653_11_gram578 : Tree 11 := .close 25 0x31646453615365823142824132415431423143214380321053a84286a3846184645365824051543153804380318082508150
private theorem box36653_11_gram578_checked : box36653_11_gram578.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram576_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram578_run (by decide +kernel)

def box36653_11_gram576 : Tree 11 := .split 7 0x6120531042104051318081502150 0 8 (112041907122222) box36653_11_gram577 box36653_11_gram578
private theorem box36653_11_gram576_checked : box36653_11_gram576.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram575_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram576_run box36653_11_gram576_left_eq box36653_11_gram576_right_eq box36653_11_gram577_checked box36653_11_gram578_checked

private def box36653_11_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram575_right.bind (run row36653Orientation.signs 8 0x5310652061203120603242103210318081502150))).map Grid.toRows)
private def box36653_11_gram579_run0 : Option (Grid 11) := box36653_11_gram579_run0Rows.map Grid.ofRows
private theorem box36653_11_gram579_run0_eq : (box36653_11_gram575_right.bind (run row36653Orientation.signs 8 0x5310652061203120603242103210318081502150)) = box36653_11_gram579_run0 := by decide +kernel

private def box36653_11_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram579_run0.bind (run row36653Orientation.signs 2 0x53106520))).map Grid.toRows)
private def box36653_11_gram579_run8 : Option (Grid 11) := box36653_11_gram579_run8Rows.map Grid.ofRows
private theorem box36653_11_gram579_run8_eq : (box36653_11_gram579_run0.bind (run row36653Orientation.signs 2 0x53106520)) = box36653_11_gram579_run8 := by decide +kernel

private theorem box36653_11_gram579_run : box36653_11_gram575_right.bind (run row36653Orientation.signs 10 0x5310652061203120603242103210318081502150) = box36653_11_gram579_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x5310652061203120603242103210318081502150 box36653_11_gram579_run0_eq (box36653_11_gram579_run8_eq)

private def box36653_11_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram579_run8 0 0 0 8 (112041907122222) false).map Grid.toRows)
private def box36653_11_gram579_left : Option (Grid 11) := box36653_11_gram579_leftRows.map Grid.ofRows
private theorem box36653_11_gram579_left_eq : splitChild? row36653Orientation.signs box36653_11_gram579_run8 0 0 0 8 (112041907122222) false = box36653_11_gram579_left := by decide +kernel

private def box36653_11_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram579_run8 0 0 0 8 (112041907122222) true).map Grid.toRows)
private def box36653_11_gram579_right : Option (Grid 11) := box36653_11_gram579_rightRows.map Grid.ofRows
private theorem box36653_11_gram579_right_eq : splitChild? row36653Orientation.signs box36653_11_gram579_run8 0 0 0 8 (112041907122222) true = box36653_11_gram579_right := by decide +kernel

private def box36653_11_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram579_left.bind (run row36653Orientation.signs 8 0x43214380328042864085316561845463645365828241423143804286645365824051543153804380318082508150))).map Grid.toRows)
private def box36653_11_gram580_run0 : Option (Grid 11) := box36653_11_gram580_run0Rows.map Grid.ofRows
private theorem box36653_11_gram580_run0_eq : (box36653_11_gram579_left.bind (run row36653Orientation.signs 8 0x43214380328042864085316561845463645365828241423143804286645365824051543153804380318082508150)) = box36653_11_gram580_run0 := by decide +kernel

private def box36653_11_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram580_run0.bind (run row36653Orientation.signs 8 0x432143803280428640853165618454636453658282414231438042866453))).map Grid.toRows)
private def box36653_11_gram580_run8 : Option (Grid 11) := box36653_11_gram580_run8Rows.map Grid.ofRows
private theorem box36653_11_gram580_run8_eq : (box36653_11_gram580_run0.bind (run row36653Orientation.signs 8 0x432143803280428640853165618454636453658282414231438042866453)) = box36653_11_gram580_run8 := by decide +kernel

private def box36653_11_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram580_run8.bind (run row36653Orientation.signs 7 0x4321438032804286408531656184))).map Grid.toRows)
private def box36653_11_gram580_run16 : Option (Grid 11) := box36653_11_gram580_run16Rows.map Grid.ofRows
private theorem box36653_11_gram580_run16_eq : (box36653_11_gram580_run8.bind (run row36653Orientation.signs 7 0x4321438032804286408531656184)) = box36653_11_gram580_run16 := by decide +kernel

private theorem box36653_11_gram580_run : box36653_11_gram579_left.bind (run row36653Orientation.signs 23 0x43214380328042864085316561845463645365828241423143804286645365824051543153804380318082508150) = box36653_11_gram580_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x43214380328042864085316561845463645365828241423143804286645365824051543153804380318082508150 box36653_11_gram580_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x432143803280428640853165618454636453658282414231438042866453 box36653_11_gram580_run8_eq (box36653_11_gram580_run16_eq))

def box36653_11_gram580 : Tree 11 := .close 23 0x43214380328042864085316561845463645365828241423143804286645365824051543153804380318082508150
private theorem box36653_11_gram580_checked : box36653_11_gram580.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram579_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram580_run (by decide +kernel)

private def box36653_11_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram579_right.bind (run row36653Orientation.signs 8 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a354645340515431423153804380318082508150))).map Grid.toRows)
private def box36653_11_gram581_run0 : Option (Grid 11) := box36653_11_gram581_run0Rows.map Grid.ofRows
private theorem box36653_11_gram581_run0_eq : (box36653_11_gram579_right.bind (run row36653Orientation.signs 8 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a354645340515431423153804380318082508150)) = box36653_11_gram581_run0 := by decide +kernel

private def box36653_11_gram581_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram581_run0.bind (run row36653Orientation.signs 8 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a3546453))).map Grid.toRows)
private def box36653_11_gram581_run8 : Option (Grid 11) := box36653_11_gram581_run8Rows.map Grid.ofRows
private theorem box36653_11_gram581_run8_eq : (box36653_11_gram581_run0.bind (run row36653Orientation.signs 8 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a3546453)) = box36653_11_gram581_run8 := by decide +kernel

private def box36653_11_gram581_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram581_run8.bind (run row36653Orientation.signs 8 0x316464536153314232615431438031808140652053a84286a35440836453605240516531))).map Grid.toRows)
private def box36653_11_gram581_run16 : Option (Grid 11) := box36653_11_gram581_run16Rows.map Grid.ofRows
private theorem box36653_11_gram581_run16_eq : (box36653_11_gram581_run8.bind (run row36653Orientation.signs 8 0x316464536153314232615431438031808140652053a84286a35440836453605240516531)) = box36653_11_gram581_run16 := by decide +kernel

private def box36653_11_gram581_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram581_run16.bind (run row36653Orientation.signs 8 0x3164645361533142326154314380318081406520))).map Grid.toRows)
private def box36653_11_gram581_run24 : Option (Grid 11) := box36653_11_gram581_run24Rows.map Grid.ofRows
private theorem box36653_11_gram581_run24_eq : (box36653_11_gram581_run16.bind (run row36653Orientation.signs 8 0x3164645361533142326154314380318081406520)) = box36653_11_gram581_run24 := by decide +kernel

private def box36653_11_gram581_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram581_run24.bind (run row36653Orientation.signs 2 0x31646453))).map Grid.toRows)
private def box36653_11_gram581_run32 : Option (Grid 11) := box36653_11_gram581_run32Rows.map Grid.ofRows
private theorem box36653_11_gram581_run32_eq : (box36653_11_gram581_run24.bind (run row36653Orientation.signs 2 0x31646453)) = box36653_11_gram581_run32 := by decide +kernel

private theorem box36653_11_gram581_run : box36653_11_gram579_right.bind (run row36653Orientation.signs 34 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a354645340515431423153804380318082508150) = box36653_11_gram581_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a354645340515431423153804380318082508150 box36653_11_gram581_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a3546453 box36653_11_gram581_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x316464536153314232615431438031808140652053a84286a35440836453605240516531 box36653_11_gram581_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x3164645361533142326154314380318081406520 box36653_11_gram581_run24_eq (box36653_11_gram581_run32_eq))))

def box36653_11_gram581 : Tree 11 := .close 34 0x316464536153314232615431438031808140652053a84286a3544083645360524051653154314321438053a842866184a354645340515431423153804380318082508150
private theorem box36653_11_gram581_checked : box36653_11_gram581.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram579_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram581_run (by decide +kernel)

def box36653_11_gram579 : Tree 11 := .split 10 0x5310652061203120603242103210318081502150 0 8 (112041907122222) box36653_11_gram580 box36653_11_gram581
private theorem box36653_11_gram579_checked : box36653_11_gram579.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram575_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram579_run box36653_11_gram579_left_eq box36653_11_gram579_right_eq box36653_11_gram580_checked box36653_11_gram581_checked

def box36653_11_gram575 : Tree 11 := .split 0 0x0 0 5 (186899799350856) box36653_11_gram576 box36653_11_gram579
private theorem box36653_11_gram575_checked : box36653_11_gram575.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram569_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram575_run box36653_11_gram575_left_eq box36653_11_gram575_right_eq box36653_11_gram576_checked box36653_11_gram579_checked

def box36653_11_gram569 : Tree 11 := .split 0 0x0 5 8 (-74612961007905) box36653_11_gram570 box36653_11_gram575
private theorem box36653_11_gram569_checked : box36653_11_gram569.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram568_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram569_run box36653_11_gram569_left_eq box36653_11_gram569_right_eq box36653_11_gram570_checked box36653_11_gram575_checked

private def box36653_11_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram568_right.bind (run row36653Orientation.signs 8 0x81303120a38464834380326032104083605265803180))).map Grid.toRows)
private def box36653_11_gram582_run0 : Option (Grid 11) := box36653_11_gram582_run0Rows.map Grid.ofRows
private theorem box36653_11_gram582_run0_eq : (box36653_11_gram568_right.bind (run row36653Orientation.signs 8 0x81303120a38464834380326032104083605265803180)) = box36653_11_gram582_run0 := by decide +kernel

private def box36653_11_gram582_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram582_run0.bind (run row36653Orientation.signs 3 0x81303120a384))).map Grid.toRows)
private def box36653_11_gram582_run8 : Option (Grid 11) := box36653_11_gram582_run8Rows.map Grid.ofRows
private theorem box36653_11_gram582_run8_eq : (box36653_11_gram582_run0.bind (run row36653Orientation.signs 3 0x81303120a384)) = box36653_11_gram582_run8 := by decide +kernel

private theorem box36653_11_gram582_run : box36653_11_gram568_right.bind (run row36653Orientation.signs 11 0x81303120a38464834380326032104083605265803180) = box36653_11_gram582_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x81303120a38464834380326032104083605265803180 box36653_11_gram582_run0_eq (box36653_11_gram582_run8_eq)

private def box36653_11_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram582_run8 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram582_left : Option (Grid 11) := box36653_11_gram582_leftRows.map Grid.ofRows
private theorem box36653_11_gram582_left_eq : splitChild? row36653Orientation.signs box36653_11_gram582_run8 0 0 5 8 (-74612961007905) false = box36653_11_gram582_left := by decide +kernel

private def box36653_11_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram582_run8 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram582_right : Option (Grid 11) := box36653_11_gram582_rightRows.map Grid.ofRows
private theorem box36653_11_gram582_right_eq : splitChild? row36653Orientation.signs box36653_11_gram582_run8 0 0 5 8 (-74612961007905) true = box36653_11_gram582_right := by decide +kernel

private def box36653_11_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram582_left.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a643605240515431438065205320321053a84085605240516580548031808150))).map Grid.toRows)
private def box36653_11_gram583_run0 : Option (Grid 11) := box36653_11_gram583_run0Rows.map Grid.ofRows
private theorem box36653_11_gram583_run0_eq : (box36653_11_gram582_left.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a643605240515431438065205320321053a84085605240516580548031808150)) = box36653_11_gram583_run0 := by decide +kernel

private def box36653_11_gram583_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram583_run0.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a6436052405154314380652053203210))).map Grid.toRows)
private def box36653_11_gram583_run8 : Option (Grid 11) := box36653_11_gram583_run8Rows.map Grid.ofRows
private theorem box36653_11_gram583_run8_eq : (box36653_11_gram583_run0.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a6436052405154314380652053203210)) = box36653_11_gram583_run8 := by decide +kernel

private def box36653_11_gram583_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram583_run8.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354))).map Grid.toRows)
private def box36653_11_gram583_run16 : Option (Grid 11) := box36653_11_gram583_run16Rows.map Grid.ofRows
private theorem box36653_11_gram583_run16_eq : (box36653_11_gram583_run8.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354)) = box36653_11_gram583_run16 := by decide +kernel

private def box36653_11_gram583_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram583_run16.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a64365436052))).map Grid.toRows)
private def box36653_11_gram583_run24 : Option (Grid 11) := box36653_11_gram583_run24Rows.map Grid.ofRows
private theorem box36653_11_gram583_run24_eq : (box36653_11_gram583_run16.bind (run row36653Orientation.signs 8 0x504140a6a685a054a0835463a64365436052)) = box36653_11_gram583_run24 := by decide +kernel

private def box36653_11_gram583_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram583_run24.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_11_gram583_run32 : Option (Grid 11) := box36653_11_gram583_run32Rows.map Grid.ofRows
private theorem box36653_11_gram583_run32_eq : (box36653_11_gram583_run24.bind (run row36653Orientation.signs 1 0x5041)) = box36653_11_gram583_run32 := by decide +kernel

private theorem box36653_11_gram583_run : box36653_11_gram582_left.bind (run row36653Orientation.signs 33 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a643605240515431438065205320321053a84085605240516580548031808150) = box36653_11_gram583_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a643605240515431438065205320321053a84085605240516580548031808150 box36653_11_gram583_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a6436052405154314380652053203210 box36653_11_gram583_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354 box36653_11_gram583_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x504140a6a685a054a0835463a64365436052 box36653_11_gram583_run24_eq (box36653_11_gram583_run32_eq))))

def box36653_11_gram583 : Tree 11 := .close 33 0x504140a6a685a054a0835463a643654360524051543143805360652065a853a8a354a643605240515431438065205320321053a84085605240516580548031808150
private theorem box36653_11_gram583_checked : box36653_11_gram583.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram582_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram583_run (by decide +kernel)

private def box36653_11_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram582_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram584_run0 : Option (Grid 11) := box36653_11_gram584_run0Rows.map Grid.ofRows
private theorem box36653_11_gram584_run0_eq : (box36653_11_gram582_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram584_run0 := by decide +kernel

private theorem box36653_11_gram584_run : box36653_11_gram582_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram584_run0 :=
  box36653_11_gram584_run0_eq

private def box36653_11_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram584_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram584_left : Option (Grid 11) := box36653_11_gram584_leftRows.map Grid.ofRows
private theorem box36653_11_gram584_left_eq : splitChild? row36653Orientation.signs box36653_11_gram584_run0 0 0 0 5 (186899799350856) false = box36653_11_gram584_left := by decide +kernel

private def box36653_11_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram584_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram584_right : Option (Grid 11) := box36653_11_gram584_rightRows.map Grid.ofRows
private theorem box36653_11_gram584_right_eq : splitChild? row36653Orientation.signs box36653_11_gram584_run0 0 0 0 5 (186899799350856) true = box36653_11_gram584_right := by decide +kernel

private def box36653_11_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram584_left.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a3546453654360524051543143808130652053203120321060524051543131808150215065205320))).map Grid.toRows)
private def box36653_11_gram585_run0 : Option (Grid 11) := box36653_11_gram585_run0Rows.map Grid.ofRows
private theorem box36653_11_gram585_run0_eq : (box36653_11_gram584_left.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a3546453654360524051543143808130652053203120321060524051543131808150215065205320)) = box36653_11_gram585_run0 := by decide +kernel

private def box36653_11_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram585_run0.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a35464536543605240515431438081306520532031203210))).map Grid.toRows)
private def box36653_11_gram585_run8 : Option (Grid 11) := box36653_11_gram585_run8Rows.map Grid.ofRows
private theorem box36653_11_gram585_run8_eq : (box36653_11_gram585_run0.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a35464536543605240515431438081306520532031203210)) = box36653_11_gram585_run8 := by decide +kernel

private def box36653_11_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram585_run8.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a354645365436052))).map Grid.toRows)
private def box36653_11_gram585_run16 : Option (Grid 11) := box36653_11_gram585_run16Rows.map Grid.ofRows
private theorem box36653_11_gram585_run16_eq : (box36653_11_gram585_run8.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a354645365436052)) = box36653_11_gram585_run16 := by decide +kernel

private def box36653_11_gram585_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram585_run16.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a35465436052405164315431))).map Grid.toRows)
private def box36653_11_gram585_run24 : Option (Grid 11) := box36653_11_gram585_run24Rows.map Grid.ofRows
private theorem box36653_11_gram585_run24_eq : (box36653_11_gram585_run16.bind (run row36653Orientation.signs 8 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a35465436052405164315431)) = box36653_11_gram585_run24 := by decide +kernel

private def box36653_11_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram585_run24.bind (run row36653Orientation.signs 8 0x6043605243616341653143803160612040636143605265206584654360526431543143806120))).map Grid.toRows)
private def box36653_11_gram585_run32 : Option (Grid 11) := box36653_11_gram585_run32Rows.map Grid.ofRows
private theorem box36653_11_gram585_run32_eq : (box36653_11_gram585_run24.bind (run row36653Orientation.signs 8 0x6043605243616341653143803160612040636143605265206584654360526431543143806120)) = box36653_11_gram585_run32 := by decide +kernel

private def box36653_11_gram585_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram585_run32.bind (run row36653Orientation.signs 8 0x60436052436163416531438031606120406361436052))).map Grid.toRows)
private def box36653_11_gram585_run40 : Option (Grid 11) := box36653_11_gram585_run40Rows.map Grid.ofRows
private theorem box36653_11_gram585_run40_eq : (box36653_11_gram585_run32.bind (run row36653Orientation.signs 8 0x60436052436163416531438031606120406361436052)) = box36653_11_gram585_run40 := by decide +kernel

private def box36653_11_gram585_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram585_run40.bind (run row36653Orientation.signs 3 0x604360524361))).map Grid.toRows)
private def box36653_11_gram585_run48 : Option (Grid 11) := box36653_11_gram585_run48Rows.map Grid.ofRows
private theorem box36653_11_gram585_run48_eq : (box36653_11_gram585_run40.bind (run row36653Orientation.signs 3 0x604360524361)) = box36653_11_gram585_run48 := by decide +kernel

private theorem box36653_11_gram585_run : box36653_11_gram584_left.bind (run row36653Orientation.signs 51 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a3546453654360524051543143808130652053203120321060524051543131808150215065205320) = box36653_11_gram585_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a3546453654360524051543143808130652053203120321060524051543131808150215065205320 box36653_11_gram585_run0_eq (run_from_eq row36653Orientation.signs 8 35 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a35464536543605240515431438081306520532031203210 box36653_11_gram585_run8_eq (run_from_eq row36653Orientation.signs 8 27 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a354645365436052 box36653_11_gram585_run16_eq (run_from_eq row36653Orientation.signs 8 19 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a35465436052405164315431 box36653_11_gram585_run24_eq (run_from_eq row36653Orientation.signs 8 11 0x6043605243616341653143803160612040636143605265206584654360526431543143806120 box36653_11_gram585_run32_eq (run_from_eq row36653Orientation.signs 8 3 0x60436052436163416531438031606120406361436052 box36653_11_gram585_run40_eq (box36653_11_gram585_run48_eq))))))

def box36653_11_gram585 : Tree 11 := .close 51 0x604360524361634165314380316061204063614360526520658465436052643154314380612053a86184a354654360524051643154314380612053a86184a3546453654360524051543143808130652053203120321060524051543131808150215065205320
private theorem box36653_11_gram585_checked : box36653_11_gram585.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram584_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram585_run (by decide +kernel)

private def box36653_11_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram584_right.bind (run row36653Orientation.signs 8 0x50415486648565844063605265315431652053a86184a354605264315431438081306520532061203120321040856184605240515431658031808150215065205320))).map Grid.toRows)
private def box36653_11_gram586_run0 : Option (Grid 11) := box36653_11_gram586_run0Rows.map Grid.ofRows
private theorem box36653_11_gram586_run0_eq : (box36653_11_gram584_right.bind (run row36653Orientation.signs 8 0x50415486648565844063605265315431652053a86184a354605264315431438081306520532061203120321040856184605240515431658031808150215065205320)) = box36653_11_gram586_run0 := by decide +kernel

private def box36653_11_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram586_run0.bind (run row36653Orientation.signs 8 0x50415486648565844063605265315431652053a86184a3546052643154314380813065205320612031203210408561846052))).map Grid.toRows)
private def box36653_11_gram586_run8 : Option (Grid 11) := box36653_11_gram586_run8Rows.map Grid.ofRows
private theorem box36653_11_gram586_run8_eq : (box36653_11_gram586_run0.bind (run row36653Orientation.signs 8 0x50415486648565844063605265315431652053a86184a3546052643154314380813065205320612031203210408561846052)) = box36653_11_gram586_run8 := by decide +kernel

private def box36653_11_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram586_run8.bind (run row36653Orientation.signs 8 0x50415486648565844063605265315431652053a86184a35460526431543143808130))).map Grid.toRows)
private def box36653_11_gram586_run16 : Option (Grid 11) := box36653_11_gram586_run16Rows.map Grid.ofRows
private theorem box36653_11_gram586_run16_eq : (box36653_11_gram586_run8.bind (run row36653Orientation.signs 8 0x50415486648565844063605265315431652053a86184a35460526431543143808130)) = box36653_11_gram586_run16 := by decide +kernel

private def box36653_11_gram586_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram586_run16.bind (run row36653Orientation.signs 8 0x504154866485658440636052653154316520))).map Grid.toRows)
private def box36653_11_gram586_run24 : Option (Grid 11) := box36653_11_gram586_run24Rows.map Grid.ofRows
private theorem box36653_11_gram586_run24_eq : (box36653_11_gram586_run16.bind (run row36653Orientation.signs 8 0x504154866485658440636052653154316520)) = box36653_11_gram586_run24 := by decide +kernel

private def box36653_11_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram586_run24.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_11_gram586_run32 : Option (Grid 11) := box36653_11_gram586_run32Rows.map Grid.ofRows
private theorem box36653_11_gram586_run32_eq : (box36653_11_gram586_run24.bind (run row36653Orientation.signs 1 0x5041)) = box36653_11_gram586_run32 := by decide +kernel

private theorem box36653_11_gram586_run : box36653_11_gram584_right.bind (run row36653Orientation.signs 33 0x50415486648565844063605265315431652053a86184a354605264315431438081306520532061203120321040856184605240515431658031808150215065205320) = box36653_11_gram586_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x50415486648565844063605265315431652053a86184a354605264315431438081306520532061203120321040856184605240515431658031808150215065205320 box36653_11_gram586_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x50415486648565844063605265315431652053a86184a3546052643154314380813065205320612031203210408561846052 box36653_11_gram586_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x50415486648565844063605265315431652053a86184a35460526431543143808130 box36653_11_gram586_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x504154866485658440636052653154316520 box36653_11_gram586_run24_eq (box36653_11_gram586_run32_eq))))

def box36653_11_gram586 : Tree 11 := .close 33 0x50415486648565844063605265315431652053a86184a354605264315431438081306520532061203120321040856184605240515431658031808150215065205320
private theorem box36653_11_gram586_checked : box36653_11_gram586.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram584_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram586_run (by decide +kernel)

def box36653_11_gram584 : Tree 11 := .split 1 0x53a8 0 5 (186899799350856) box36653_11_gram585 box36653_11_gram586
private theorem box36653_11_gram584_checked : box36653_11_gram584.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram582_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram584_run box36653_11_gram584_left_eq box36653_11_gram584_right_eq box36653_11_gram585_checked box36653_11_gram586_checked

def box36653_11_gram582 : Tree 11 := .split 11 0x81303120a38464834380326032104083605265803180 5 8 (-74612961007905) box36653_11_gram583 box36653_11_gram584
private theorem box36653_11_gram582_checked : box36653_11_gram582.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram568_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram582_run box36653_11_gram582_left_eq box36653_11_gram582_right_eq box36653_11_gram583_checked box36653_11_gram584_checked

def box36653_11_gram568 : Tree 11 := .split 1 0x2150 0 8 (124518222493661) box36653_11_gram569 box36653_11_gram582
private theorem box36653_11_gram568_checked : box36653_11_gram568.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram546_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram568_run box36653_11_gram568_left_eq box36653_11_gram568_right_eq box36653_11_gram569_checked box36653_11_gram582_checked

def box36653_11_gram546 : Tree 11 := .split 0 0x0 0 5 (174423483979417) box36653_11_gram547 box36653_11_gram568
theorem box36653_11_gram546_checked : box36653_11_gram546.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram545_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram546_run box36653_11_gram546_left_eq box36653_11_gram546_right_eq box36653_11_gram547_checked box36653_11_gram568_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

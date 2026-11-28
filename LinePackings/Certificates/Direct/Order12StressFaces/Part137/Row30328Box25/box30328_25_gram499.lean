module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram163_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
private def box30328_25_gram499_run0 : Option (Grid 12) := box30328_25_gram499_run0Rows.map Grid.ofRows
private theorem box30328_25_gram499_run0_eq : (box30328_25_gram163_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_25_gram499_run0 := by decide +kernel

private theorem box30328_25_gram499_run : box30328_25_gram163_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_25_gram499_run0 :=
  box30328_25_gram499_run0_eq

private def box30328_25_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram499_run0 0 0 0 5 (163226658534249) false).map Grid.toRows)
private def box30328_25_gram499_left : Option (Grid 12) := box30328_25_gram499_leftRows.map Grid.ofRows
private theorem box30328_25_gram499_left_eq : splitChild? row30328Orientation.signs box30328_25_gram499_run0 0 0 0 5 (163226658534249) false = box30328_25_gram499_left := by decide +kernel

private def box30328_25_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram499_run0 0 0 0 5 (163226658534249) true).map Grid.toRows)
private def box30328_25_gram499_right : Option (Grid 12) := box30328_25_gram499_rightRows.map Grid.ofRows
private theorem box30328_25_gram499_right_eq : splitChild? row30328Orientation.signs box30328_25_gram499_run0 0 0 0 5 (163226658534249) true = box30328_25_gram499_right := by decide +kernel

private def box30328_25_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram499_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_25_gram500_run0 : Option (Grid 12) := box30328_25_gram500_run0Rows.map Grid.ofRows
private theorem box30328_25_gram500_run0_eq : (box30328_25_gram499_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_25_gram500_run0 := by decide +kernel

private theorem box30328_25_gram500_run : box30328_25_gram499_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_25_gram500_run0 :=
  box30328_25_gram500_run0_eq

private def box30328_25_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram500_run0 0 0 0 7 (72498875745468) false).map Grid.toRows)
private def box30328_25_gram500_left : Option (Grid 12) := box30328_25_gram500_leftRows.map Grid.ofRows
private theorem box30328_25_gram500_left_eq : splitChild? row30328Orientation.signs box30328_25_gram500_run0 0 0 0 7 (72498875745468) false = box30328_25_gram500_left := by decide +kernel

private def box30328_25_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram500_run0 0 0 0 7 (72498875745468) true).map Grid.toRows)
private def box30328_25_gram500_right : Option (Grid 12) := box30328_25_gram500_rightRows.map Grid.ofRows
private theorem box30328_25_gram500_right_eq : splitChild? row30328Orientation.signs box30328_25_gram500_run0 0 0 0 7 (72498875745468) true = box30328_25_gram500_right := by decide +kernel

private def box30328_25_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram500_left.bind (run row30328Orientation.signs 5 0x70656052657075607650))).map Grid.toRows)
private def box30328_25_gram501_run0 : Option (Grid 12) := box30328_25_gram501_run0Rows.map Grid.ofRows
private theorem box30328_25_gram501_run0_eq : (box30328_25_gram500_left.bind (run row30328Orientation.signs 5 0x70656052657075607650)) = box30328_25_gram501_run0 := by decide +kernel

private theorem box30328_25_gram501_run : box30328_25_gram500_left.bind (run row30328Orientation.signs 5 0x70656052657075607650) = box30328_25_gram501_run0 :=
  box30328_25_gram501_run0_eq

def box30328_25_gram501 : Tree 12 := .close 5 0x70656052657075607650
private theorem box30328_25_gram501_checked : box30328_25_gram501.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram500_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram501_run (by decide +kernel)

private theorem box30328_25_gram502_run : box30328_25_gram500_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram500_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram500_right

private def box30328_25_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram500_right 0 0 5 7 (-88720647377406) false).map Grid.toRows)
private def box30328_25_gram502_left : Option (Grid 12) := box30328_25_gram502_leftRows.map Grid.ofRows
private theorem box30328_25_gram502_left_eq : splitChild? row30328Orientation.signs box30328_25_gram500_right 0 0 5 7 (-88720647377406) false = box30328_25_gram502_left := by decide +kernel

private def box30328_25_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram500_right 0 0 5 7 (-88720647377406) true).map Grid.toRows)
private def box30328_25_gram502_right : Option (Grid 12) := box30328_25_gram502_rightRows.map Grid.ofRows
private theorem box30328_25_gram502_right_eq : splitChild? row30328Orientation.signs box30328_25_gram500_right 0 0 5 7 (-88720647377406) true = box30328_25_gram502_right := by decide +kernel

private def box30328_25_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram502_left.bind (run row30328Orientation.signs 5 0x605265b7a6b5ba758765))).map Grid.toRows)
private def box30328_25_gram503_run0 : Option (Grid 12) := box30328_25_gram503_run0Rows.map Grid.ofRows
private theorem box30328_25_gram503_run0_eq : (box30328_25_gram502_left.bind (run row30328Orientation.signs 5 0x605265b7a6b5ba758765)) = box30328_25_gram503_run0 := by decide +kernel

private theorem box30328_25_gram503_run : box30328_25_gram502_left.bind (run row30328Orientation.signs 5 0x605265b7a6b5ba758765) = box30328_25_gram503_run0 :=
  box30328_25_gram503_run0_eq

private def box30328_25_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram503_run0 0 0 0 7 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram503_left : Option (Grid 12) := box30328_25_gram503_leftRows.map Grid.ofRows
private theorem box30328_25_gram503_left_eq : splitChild? row30328Orientation.signs box30328_25_gram503_run0 0 0 0 7 (95180821442663) false = box30328_25_gram503_left := by decide +kernel

private def box30328_25_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram503_run0 0 0 0 7 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram503_right : Option (Grid 12) := box30328_25_gram503_rightRows.map Grid.ofRows
private theorem box30328_25_gram503_right_eq : splitChild? row30328Orientation.signs box30328_25_gram503_run0 0 0 0 7 (95180821442663) true = box30328_25_gram503_right := by decide +kernel

private def box30328_25_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram503_left.bind (run row30328Orientation.signs 11 0xa075a05175607650a120a0765076a6b5a06260526570))).map Grid.toRows)
private def box30328_25_gram504_run0 : Option (Grid 12) := box30328_25_gram504_run0Rows.map Grid.ofRows
private theorem box30328_25_gram504_run0_eq : (box30328_25_gram503_left.bind (run row30328Orientation.signs 11 0xa075a05175607650a120a0765076a6b5a06260526570)) = box30328_25_gram504_run0 := by decide +kernel

private theorem box30328_25_gram504_run : box30328_25_gram503_left.bind (run row30328Orientation.signs 11 0xa075a05175607650a120a0765076a6b5a06260526570) = box30328_25_gram504_run0 :=
  box30328_25_gram504_run0_eq

def box30328_25_gram504 : Tree 12 := .close 11 0xa075a05175607650a120a0765076a6b5a06260526570
private theorem box30328_25_gram504_checked : box30328_25_gram504.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram503_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram504_run (by decide +kernel)

private def box30328_25_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram503_right.bind (run row30328Orientation.signs 2 0xa0738073))).map Grid.toRows)
private def box30328_25_gram505_run0 : Option (Grid 12) := box30328_25_gram505_run0Rows.map Grid.ofRows
private theorem box30328_25_gram505_run0_eq : (box30328_25_gram503_right.bind (run row30328Orientation.signs 2 0xa0738073)) = box30328_25_gram505_run0 := by decide +kernel

private theorem box30328_25_gram505_run : box30328_25_gram503_right.bind (run row30328Orientation.signs 2 0xa0738073) = box30328_25_gram505_run0 :=
  box30328_25_gram505_run0_eq

private def box30328_25_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram505_run0 0 0 0 5 (140544712837054) false).map Grid.toRows)
private def box30328_25_gram505_left : Option (Grid 12) := box30328_25_gram505_leftRows.map Grid.ofRows
private theorem box30328_25_gram505_left_eq : splitChild? row30328Orientation.signs box30328_25_gram505_run0 0 0 0 5 (140544712837054) false = box30328_25_gram505_left := by decide +kernel

private def box30328_25_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram505_run0 0 0 0 5 (140544712837054) true).map Grid.toRows)
private def box30328_25_gram505_right : Option (Grid 12) := box30328_25_gram505_rightRows.map Grid.ofRows
private theorem box30328_25_gram505_right_eq : splitChild? row30328Orientation.signs box30328_25_gram505_run0 0 0 0 5 (140544712837054) true = box30328_25_gram505_right := by decide +kernel

private def box30328_25_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram505_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_25_gram506_run0 : Option (Grid 12) := box30328_25_gram506_run0Rows.map Grid.ofRows
private theorem box30328_25_gram506_run0_eq : (box30328_25_gram505_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_25_gram506_run0 := by decide +kernel

private theorem box30328_25_gram506_run : box30328_25_gram505_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_25_gram506_run0 :=
  box30328_25_gram506_run0_eq

def box30328_25_gram506 : Tree 12 := .close 2 0x60756570
private theorem box30328_25_gram506_checked : box30328_25_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram505_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram506_run (by decide +kernel)

private def box30328_25_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram505_right.bind (run row30328Orientation.signs 4 0x72b5b2a660522150))).map Grid.toRows)
private def box30328_25_gram507_run0 : Option (Grid 12) := box30328_25_gram507_run0Rows.map Grid.ofRows
private theorem box30328_25_gram507_run0_eq : (box30328_25_gram505_right.bind (run row30328Orientation.signs 4 0x72b5b2a660522150)) = box30328_25_gram507_run0 := by decide +kernel

private theorem box30328_25_gram507_run : box30328_25_gram505_right.bind (run row30328Orientation.signs 4 0x72b5b2a660522150) = box30328_25_gram507_run0 :=
  box30328_25_gram507_run0_eq

private def box30328_25_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram507_run0 0 0 5 7 (-107639971673138) false).map Grid.toRows)
private def box30328_25_gram507_left : Option (Grid 12) := box30328_25_gram507_leftRows.map Grid.ofRows
private theorem box30328_25_gram507_left_eq : splitChild? row30328Orientation.signs box30328_25_gram507_run0 0 0 5 7 (-107639971673138) false = box30328_25_gram507_left := by decide +kernel

private def box30328_25_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram507_run0 0 0 5 7 (-107639971673138) true).map Grid.toRows)
private def box30328_25_gram507_right : Option (Grid 12) := box30328_25_gram507_rightRows.map Grid.ofRows
private theorem box30328_25_gram507_right_eq : splitChild? row30328Orientation.signs box30328_25_gram507_run0 0 0 5 7 (-107639971673138) true = box30328_25_gram507_right := by decide +kernel

private def box30328_25_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram507_left.bind (run row30328Orientation.signs 32 0x653232a065707630531063b8a3b753b731b76587b387867587656572a05172a08730a120a0b7a2b572b5b1a571a58073b05280526052a05182a08230a1207120a8b765b7a0b7b3a782b6b2a6a2b5ba7586758765b052a0513270))).map Grid.toRows)
private def box30328_25_gram508_run0 : Option (Grid 12) := box30328_25_gram508_run0Rows.map Grid.ofRows
private theorem box30328_25_gram508_run0_eq : (box30328_25_gram507_left.bind (run row30328Orientation.signs 32 0x653232a065707630531063b8a3b753b731b76587b387867587656572a05172a08730a120a0b7a2b572b5b1a571a58073b05280526052a05182a08230a1207120a8b765b7a0b7b3a782b6b2a6a2b5ba7586758765b052a0513270)) = box30328_25_gram508_run0 := by decide +kernel

private def box30328_25_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram508_run0.bind (run row30328Orientation.signs 13 0x653232a065707630531063b8a3b753b731b76587b38786758765))).map Grid.toRows)
private def box30328_25_gram508_run32 : Option (Grid 12) := box30328_25_gram508_run32Rows.map Grid.ofRows
private theorem box30328_25_gram508_run32_eq : (box30328_25_gram508_run0.bind (run row30328Orientation.signs 13 0x653232a065707630531063b8a3b753b731b76587b38786758765)) = box30328_25_gram508_run32 := by decide +kernel

private theorem box30328_25_gram508_run : box30328_25_gram507_left.bind (run row30328Orientation.signs 45 0x653232a065707630531063b8a3b753b731b76587b387867587656572a05172a08730a120a0b7a2b572b5b1a571a58073b05280526052a05182a08230a1207120a8b765b7a0b7b3a782b6b2a6a2b5ba7586758765b052a0513270) = box30328_25_gram508_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x653232a065707630531063b8a3b753b731b76587b387867587656572a05172a08730a120a0b7a2b572b5b1a571a58073b05280526052a05182a08230a1207120a8b765b7a0b7b3a782b6b2a6a2b5ba7586758765b052a0513270 box30328_25_gram508_run0_eq (box30328_25_gram508_run32_eq)

def box30328_25_gram508 : Tree 12 := .close 45 0x653232a065707630531063b8a3b753b731b76587b387867587656572a05172a08730a120a0b7a2b572b5b1a571a58073b05280526052a05182a08230a1207120a8b765b7a0b7b3a782b6b2a6a2b5ba7586758765b052a0513270
private theorem box30328_25_gram508_checked : box30328_25_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram507_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram508_run (by decide +kernel)

private def box30328_25_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram507_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570))).map Grid.toRows)
private def box30328_25_gram509_run0 : Option (Grid 12) := box30328_25_gram509_run0Rows.map Grid.ofRows
private theorem box30328_25_gram509_run0_eq : (box30328_25_gram507_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570)) = box30328_25_gram509_run0 := by decide +kernel

private theorem box30328_25_gram509_run : box30328_25_gram507_right.bind (run row30328Orientation.signs 3 0xb5a6ba756570) = box30328_25_gram509_run0 :=
  box30328_25_gram509_run0_eq

def box30328_25_gram509 : Tree 12 := .close 3 0xb5a6ba756570
private theorem box30328_25_gram509_checked : box30328_25_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram507_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram509_run (by decide +kernel)

def box30328_25_gram507 : Tree 12 := .split 4 0x72b5b2a660522150 5 7 (-107639971673138) box30328_25_gram508 box30328_25_gram509
private theorem box30328_25_gram507_checked : box30328_25_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram505_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram507_run box30328_25_gram507_left_eq box30328_25_gram507_right_eq box30328_25_gram508_checked box30328_25_gram509_checked

def box30328_25_gram505 : Tree 12 := .split 2 0xa0738073 0 5 (140544712837054) box30328_25_gram506 box30328_25_gram507
private theorem box30328_25_gram505_checked : box30328_25_gram505.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram503_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram505_run box30328_25_gram505_left_eq box30328_25_gram505_right_eq box30328_25_gram506_checked box30328_25_gram507_checked

def box30328_25_gram503 : Tree 12 := .split 5 0x605265b7a6b5ba758765 0 7 (95180821442663) box30328_25_gram504 box30328_25_gram505
private theorem box30328_25_gram503_checked : box30328_25_gram503.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram502_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram503_run box30328_25_gram503_left_eq box30328_25_gram503_right_eq box30328_25_gram504_checked box30328_25_gram505_checked

private def box30328_25_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram502_right.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_25_gram510_run0 : Option (Grid 12) := box30328_25_gram510_run0Rows.map Grid.ofRows
private theorem box30328_25_gram510_run0_eq : (box30328_25_gram502_right.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_25_gram510_run0 := by decide +kernel

private theorem box30328_25_gram510_run : box30328_25_gram502_right.bind (run row30328Orientation.signs 2 0x60756570) = box30328_25_gram510_run0 :=
  box30328_25_gram510_run0_eq

def box30328_25_gram510 : Tree 12 := .close 2 0x60756570
private theorem box30328_25_gram510_checked : box30328_25_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram502_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram510_run (by decide +kernel)

def box30328_25_gram502 : Tree 12 := .split 0 0x0 5 7 (-88720647377406) box30328_25_gram503 box30328_25_gram510
private theorem box30328_25_gram502_checked : box30328_25_gram502.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram500_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram502_run box30328_25_gram502_left_eq box30328_25_gram502_right_eq box30328_25_gram503_checked box30328_25_gram510_checked

def box30328_25_gram500 : Tree 12 := .split 2 0x60522150 0 7 (72498875745468) box30328_25_gram501 box30328_25_gram502
private theorem box30328_25_gram500_checked : box30328_25_gram500.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram499_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram500_run box30328_25_gram500_left_eq box30328_25_gram500_right_eq box30328_25_gram501_checked box30328_25_gram502_checked

private def box30328_25_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram499_right.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_25_gram511_run0 : Option (Grid 12) := box30328_25_gram511_run0Rows.map Grid.ofRows
private theorem box30328_25_gram511_run0_eq : (box30328_25_gram499_right.bind (run row30328Orientation.signs 1 0x6052)) = box30328_25_gram511_run0 := by decide +kernel

private theorem box30328_25_gram511_run : box30328_25_gram499_right.bind (run row30328Orientation.signs 1 0x6052) = box30328_25_gram511_run0 :=
  box30328_25_gram511_run0_eq

private def box30328_25_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram511_run0 0 0 0 7 (72498875745468) false).map Grid.toRows)
private def box30328_25_gram511_left : Option (Grid 12) := box30328_25_gram511_leftRows.map Grid.ofRows
private theorem box30328_25_gram511_left_eq : splitChild? row30328Orientation.signs box30328_25_gram511_run0 0 0 0 7 (72498875745468) false = box30328_25_gram511_left := by decide +kernel

private def box30328_25_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram511_run0 0 0 0 7 (72498875745468) true).map Grid.toRows)
private def box30328_25_gram511_right : Option (Grid 12) := box30328_25_gram511_rightRows.map Grid.ofRows
private theorem box30328_25_gram511_right_eq : splitChild? row30328Orientation.signs box30328_25_gram511_run0 0 0 0 7 (72498875745468) true = box30328_25_gram511_right := by decide +kernel

private theorem box30328_25_gram512_run : box30328_25_gram511_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram511_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram511_left

private def box30328_25_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram511_left 0 0 5 7 (-88720647377406) false).map Grid.toRows)
private def box30328_25_gram512_left : Option (Grid 12) := box30328_25_gram512_leftRows.map Grid.ofRows
private theorem box30328_25_gram512_left_eq : splitChild? row30328Orientation.signs box30328_25_gram511_left 0 0 5 7 (-88720647377406) false = box30328_25_gram512_left := by decide +kernel

private def box30328_25_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram511_left 0 0 5 7 (-88720647377406) true).map Grid.toRows)
private def box30328_25_gram512_right : Option (Grid 12) := box30328_25_gram512_rightRows.map Grid.ofRows
private theorem box30328_25_gram512_right_eq : splitChild? row30328Orientation.signs box30328_25_gram511_left 0 0 5 7 (-88720647377406) true = box30328_25_gram512_right := by decide +kernel

private def box30328_25_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram512_left.bind (run row30328Orientation.signs 6 0x72b5605265b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_25_gram513_run0 : Option (Grid 12) := box30328_25_gram513_run0Rows.map Grid.ofRows
private theorem box30328_25_gram513_run0_eq : (box30328_25_gram512_left.bind (run row30328Orientation.signs 6 0x72b5605265b7b2a6a6b5ba75)) = box30328_25_gram513_run0 := by decide +kernel

private theorem box30328_25_gram513_run : box30328_25_gram512_left.bind (run row30328Orientation.signs 6 0x72b5605265b7b2a6a6b5ba75) = box30328_25_gram513_run0 :=
  box30328_25_gram513_run0_eq

private def box30328_25_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram513_run0 0 0 0 5 (185908604231444) false).map Grid.toRows)
private def box30328_25_gram513_left : Option (Grid 12) := box30328_25_gram513_leftRows.map Grid.ofRows
private theorem box30328_25_gram513_left_eq : splitChild? row30328Orientation.signs box30328_25_gram513_run0 0 0 0 5 (185908604231444) false = box30328_25_gram513_left := by decide +kernel

private def box30328_25_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram513_run0 0 0 0 5 (185908604231444) true).map Grid.toRows)
private def box30328_25_gram513_right : Option (Grid 12) := box30328_25_gram513_rightRows.map Grid.ofRows
private theorem box30328_25_gram513_right_eq : splitChild? row30328Orientation.signs box30328_25_gram513_run0 0 0 0 5 (185908604231444) true = box30328_25_gram513_right := by decide +kernel

private def box30328_25_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram513_left.bind (run row30328Orientation.signs 12 0x50616570617076506520712071a5a1656152605265702150))).map Grid.toRows)
private def box30328_25_gram514_run0 : Option (Grid 12) := box30328_25_gram514_run0Rows.map Grid.ofRows
private theorem box30328_25_gram514_run0_eq : (box30328_25_gram513_left.bind (run row30328Orientation.signs 12 0x50616570617076506520712071a5a1656152605265702150)) = box30328_25_gram514_run0 := by decide +kernel

private theorem box30328_25_gram514_run : box30328_25_gram513_left.bind (run row30328Orientation.signs 12 0x50616570617076506520712071a5a1656152605265702150) = box30328_25_gram514_run0 :=
  box30328_25_gram514_run0_eq

def box30328_25_gram514 : Tree 12 := .close 12 0x50616570617076506520712071a5a1656152605265702150
private theorem box30328_25_gram514_checked : box30328_25_gram514.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram513_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram514_run (by decide +kernel)

private def box30328_25_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram513_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150))).map Grid.toRows)
private def box30328_25_gram515_run0 : Option (Grid 12) := box30328_25_gram515_run0Rows.map Grid.ofRows
private theorem box30328_25_gram515_run0_eq : (box30328_25_gram513_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150)) = box30328_25_gram515_run0 := by decide +kernel

private theorem box30328_25_gram515_run : box30328_25_gram513_right.bind (run row30328Orientation.signs 4 0x612071a5a1522150) = box30328_25_gram515_run0 :=
  box30328_25_gram515_run0_eq

private def box30328_25_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram515_run0 0 0 0 7 (49816930048273) false).map Grid.toRows)
private def box30328_25_gram515_left : Option (Grid 12) := box30328_25_gram515_leftRows.map Grid.ofRows
private theorem box30328_25_gram515_left_eq : splitChild? row30328Orientation.signs box30328_25_gram515_run0 0 0 0 7 (49816930048273) false = box30328_25_gram515_left := by decide +kernel

private def box30328_25_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram515_run0 0 0 0 7 (49816930048273) true).map Grid.toRows)
private def box30328_25_gram515_right : Option (Grid 12) := box30328_25_gram515_rightRows.map Grid.ofRows
private theorem box30328_25_gram515_right_eq : splitChild? row30328Orientation.signs box30328_25_gram515_run0 0 0 0 7 (49816930048273) true = box30328_25_gram515_right := by decide +kernel

private def box30328_25_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram515_left.bind (run row30328Orientation.signs 12 0x71607650715061506520712071a5a1655062605265706170))).map Grid.toRows)
private def box30328_25_gram516_run0 : Option (Grid 12) := box30328_25_gram516_run0Rows.map Grid.ofRows
private theorem box30328_25_gram516_run0_eq : (box30328_25_gram515_left.bind (run row30328Orientation.signs 12 0x71607650715061506520712071a5a1655062605265706170)) = box30328_25_gram516_run0 := by decide +kernel

private theorem box30328_25_gram516_run : box30328_25_gram515_left.bind (run row30328Orientation.signs 12 0x71607650715061506520712071a5a1655062605265706170) = box30328_25_gram516_run0 :=
  box30328_25_gram516_run0_eq

def box30328_25_gram516 : Tree 12 := .close 12 0x71607650715061506520712071a5a1655062605265706170
private theorem box30328_25_gram516_checked : box30328_25_gram516.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram515_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram516_run (by decide +kernel)

private theorem box30328_25_gram517_run : box30328_25_gram515_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram515_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram515_right

private def box30328_25_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram515_right 0 0 5 7 (-107639971673138) false).map Grid.toRows)
private def box30328_25_gram517_left : Option (Grid 12) := box30328_25_gram517_leftRows.map Grid.ofRows
private theorem box30328_25_gram517_left_eq : splitChild? row30328Orientation.signs box30328_25_gram515_right 0 0 5 7 (-107639971673138) false = box30328_25_gram517_left := by decide +kernel

private def box30328_25_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram515_right 0 0 5 7 (-107639971673138) true).map Grid.toRows)
private def box30328_25_gram517_right : Option (Grid 12) := box30328_25_gram517_rightRows.map Grid.ofRows
private theorem box30328_25_gram517_right_eq : splitChild? row30328Orientation.signs box30328_25_gram515_right 0 0 5 7 (-107639971673138) true = box30328_25_gram517_right := by decide +kernel

private def box30328_25_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram517_left.bind (run row30328Orientation.signs 13 0x71a5a152b052a2b572b5b1a5a152b3a7b2a672a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_25_gram518_run0 : Option (Grid 12) := box30328_25_gram518_run0Rows.map Grid.ofRows
private theorem box30328_25_gram518_run0_eq : (box30328_25_gram517_left.bind (run row30328Orientation.signs 13 0x71a5a152b052a2b572b5b1a5a152b3a7b2a672a6a6b5a2b5ba75)) = box30328_25_gram518_run0 := by decide +kernel

private theorem box30328_25_gram518_run : box30328_25_gram517_left.bind (run row30328Orientation.signs 13 0x71a5a152b052a2b572b5b1a5a152b3a7b2a672a6a6b5a2b5ba75) = box30328_25_gram518_run0 :=
  box30328_25_gram518_run0_eq

private def box30328_25_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram518_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram518_left : Option (Grid 12) := box30328_25_gram518_leftRows.map Grid.ofRows
private theorem box30328_25_gram518_left_eq : splitChild? row30328Orientation.signs box30328_25_gram518_run0 0 0 0 5 (197249577080042) false = box30328_25_gram518_left := by decide +kernel

private def box30328_25_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram518_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram518_right : Option (Grid 12) := box30328_25_gram518_rightRows.map Grid.ofRows
private theorem box30328_25_gram518_right_eq : splitChild? row30328Orientation.signs box30328_25_gram518_run0 0 0 0 5 (197249577080042) true = box30328_25_gram518_right := by decide +kernel

private def box30328_25_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram518_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_25_gram519_run0 : Option (Grid 12) := box30328_25_gram519_run0Rows.map Grid.ofRows
private theorem box30328_25_gram519_run0_eq : (box30328_25_gram518_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_25_gram519_run0 := by decide +kernel

private theorem box30328_25_gram519_run : box30328_25_gram518_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_25_gram519_run0 :=
  box30328_25_gram519_run0_eq

def box30328_25_gram519 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_25_gram519_checked : box30328_25_gram519.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram518_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram519_run (by decide +kernel)

private def box30328_25_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram518_right.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a05171b063b8b3768675b275a175b07171b072a06370876565726372a0726072b052b071a0513270b275a17571b072a0b052a051b275a175a072b071712072102150))).map Grid.toRows)
private def box30328_25_gram520_run0 : Option (Grid 12) := box30328_25_gram520_run0Rows.map Grid.ofRows
private theorem box30328_25_gram520_run0_eq : (box30328_25_gram518_right.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a05171b063b8b3768675b275a175b07171b072a06370876565726372a0726072b052b071a0513270b275a17571b072a0b052a051b275a175a072b071712072102150)) = box30328_25_gram520_run0 := by decide +kernel

private def box30328_25_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram520_run0.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a051))).map Grid.toRows)
private def box30328_25_gram520_run32 : Option (Grid 12) := box30328_25_gram520_run32Rows.map Grid.ofRows
private theorem box30328_25_gram520_run32_eq : (box30328_25_gram520_run0.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a051)) = box30328_25_gram520_run32 := by decide +kernel

private def box30328_25_gram520_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram520_run32.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a2))).map Grid.toRows)
private def box30328_25_gram520_run64 : Option (Grid 12) := box30328_25_gram520_run64Rows.map Grid.ofRows
private theorem box30328_25_gram520_run64_eq : (box30328_25_gram520_run32.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a2)) = box30328_25_gram520_run64 := by decide +kernel

private def box30328_25_gram520_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram520_run64.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370))).map Grid.toRows)
private def box30328_25_gram520_run96 : Option (Grid 12) := box30328_25_gram520_run96Rows.map Grid.ofRows
private theorem box30328_25_gram520_run96_eq : (box30328_25_gram520_run64.bind (run row30328Orientation.signs 32 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370)) = box30328_25_gram520_run96 := by decide +kernel

private def box30328_25_gram520_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram520_run96.bind (run row30328Orientation.signs 2 0x63b8a8b7))).map Grid.toRows)
private def box30328_25_gram520_run128 : Option (Grid 12) := box30328_25_gram520_run128Rows.map Grid.ofRows
private theorem box30328_25_gram520_run128_eq : (box30328_25_gram520_run96.bind (run row30328Orientation.signs 2 0x63b8a8b7)) = box30328_25_gram520_run128 := by decide +kernel

private theorem box30328_25_gram520_run : box30328_25_gram518_right.bind (run row30328Orientation.signs 130 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a05171b063b8b3768675b275a175b07171b072a06370876565726372a0726072b052b071a0513270b275a17571b072a0b052a051b275a175a072b071712072102150) = box30328_25_gram520_run128 :=
  run_from_eq row30328Orientation.signs 32 98 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a05171b063b8b3768675b275a175b07171b072a06370876565726372a0726072b052b071a0513270b275a17571b072a0b052a051b275a175a072b071712072102150 box30328_25_gram520_run0_eq (run_from_eq row30328Orientation.signs 32 66 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a051 box30328_25_gram520_run32_eq (run_from_eq row30328Orientation.signs 32 34 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a2 box30328_25_gram520_run64_eq (run_from_eq row30328Orientation.signs 32 2 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370 box30328_25_gram520_run96_eq (box30328_25_gram520_run128_eq))))

private def box30328_25_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram520_run128 0 0 0 7 (61157902896870) false).map Grid.toRows)
private def box30328_25_gram520_left : Option (Grid 12) := box30328_25_gram520_leftRows.map Grid.ofRows
private theorem box30328_25_gram520_left_eq : splitChild? row30328Orientation.signs box30328_25_gram520_run128 0 0 0 7 (61157902896870) false = box30328_25_gram520_left := by decide +kernel

private def box30328_25_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram520_run128 0 0 0 7 (61157902896870) true).map Grid.toRows)
private def box30328_25_gram520_right : Option (Grid 12) := box30328_25_gram520_rightRows.map Grid.ofRows
private theorem box30328_25_gram520_right_eq : splitChild? row30328Orientation.signs box30328_25_gram520_run128 0 0 0 7 (61157902896870) true = box30328_25_gram520_right := by decide +kernel

private def box30328_25_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram520_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_25_gram521_run0 : Option (Grid 12) := box30328_25_gram521_run0Rows.map Grid.ofRows
private theorem box30328_25_gram521_run0_eq : (box30328_25_gram520_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_25_gram521_run0 := by decide +kernel

private theorem box30328_25_gram521_run : box30328_25_gram520_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_25_gram521_run0 :=
  box30328_25_gram521_run0_eq

def box30328_25_gram521 : Tree 12 := .close 3 0x217072507150
private theorem box30328_25_gram521_checked : box30328_25_gram521.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram520_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram521_run (by decide +kernel)

private def box30328_25_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram520_right.bind (run row30328Orientation.signs 20 0x873282a07280a87032708760873082b672858673807380a2a87260728752a05182a072a063708730))).map Grid.toRows)
private def box30328_25_gram522_run0 : Option (Grid 12) := box30328_25_gram522_run0Rows.map Grid.ofRows
private theorem box30328_25_gram522_run0_eq : (box30328_25_gram520_right.bind (run row30328Orientation.signs 20 0x873282a07280a87032708760873082b672858673807380a2a87260728752a05182a072a063708730)) = box30328_25_gram522_run0 := by decide +kernel

private theorem box30328_25_gram522_run : box30328_25_gram520_right.bind (run row30328Orientation.signs 20 0x873282a07280a87032708760873082b672858673807380a2a87260728752a05182a072a063708730) = box30328_25_gram522_run0 :=
  box30328_25_gram522_run0_eq

def box30328_25_gram522 : Tree 12 := .close 20 0x873282a07280a87032708760873082b672858673807380a2a87260728752a05182a072a063708730
private theorem box30328_25_gram522_checked : box30328_25_gram522.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram520_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram522_run (by decide +kernel)

def box30328_25_gram520 : Tree 12 := .split 130 0x63b8a8b782b6b376a1758673807380a2a07260728752a05171b082a072a06370873063b8a8b782b6b376a17587658673807380a265726072b052a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a26572a0726072b052b071a05171b082a072a06370873063b8a8b782b6b376b275a17587658673807380a265726072b052a05171b082a072a0637063b8a8b782b6b376b275a1758765867380736572a0726072b071a05171b072a0637063b8b376a17586736072b052a05171b063b8b3768675b275a175b07171b072a06370876565726372a0726072b052b071a0513270b275a17571b072a0b052a051b275a175a072b071712072102150 0 7 (61157902896870) box30328_25_gram521 box30328_25_gram522
private theorem box30328_25_gram520_checked : box30328_25_gram520.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram518_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram520_run box30328_25_gram520_left_eq box30328_25_gram520_right_eq box30328_25_gram521_checked box30328_25_gram522_checked

def box30328_25_gram518 : Tree 12 := .split 13 0x71a5a152b052a2b572b5b1a5a152b3a7b2a672a6a6b5a2b5ba75 0 5 (197249577080042) box30328_25_gram519 box30328_25_gram520
private theorem box30328_25_gram518_checked : box30328_25_gram518.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram517_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram518_run box30328_25_gram518_left_eq box30328_25_gram518_right_eq box30328_25_gram519_checked box30328_25_gram520_checked

private def box30328_25_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram517_right.bind (run row30328Orientation.signs 7 0x7650652060755062657065b765a7))).map Grid.toRows)
private def box30328_25_gram523_run0 : Option (Grid 12) := box30328_25_gram523_run0Rows.map Grid.ofRows
private theorem box30328_25_gram523_run0_eq : (box30328_25_gram517_right.bind (run row30328Orientation.signs 7 0x7650652060755062657065b765a7)) = box30328_25_gram523_run0 := by decide +kernel

private theorem box30328_25_gram523_run : box30328_25_gram517_right.bind (run row30328Orientation.signs 7 0x7650652060755062657065b765a7) = box30328_25_gram523_run0 :=
  box30328_25_gram523_run0_eq

def box30328_25_gram523 : Tree 12 := .close 7 0x7650652060755062657065b765a7
private theorem box30328_25_gram523_checked : box30328_25_gram523.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram517_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram523_run (by decide +kernel)

def box30328_25_gram517 : Tree 12 := .split 0 0x0 5 7 (-107639971673138) box30328_25_gram518 box30328_25_gram523
private theorem box30328_25_gram517_checked : box30328_25_gram517.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram515_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram517_run box30328_25_gram517_left_eq box30328_25_gram517_right_eq box30328_25_gram518_checked box30328_25_gram523_checked

def box30328_25_gram515 : Tree 12 := .split 4 0x612071a5a1522150 0 7 (49816930048273) box30328_25_gram516 box30328_25_gram517
private theorem box30328_25_gram515_checked : box30328_25_gram515.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram513_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram515_run box30328_25_gram515_left_eq box30328_25_gram515_right_eq box30328_25_gram516_checked box30328_25_gram517_checked

def box30328_25_gram513 : Tree 12 := .split 6 0x72b5605265b7b2a6a6b5ba75 0 5 (185908604231444) box30328_25_gram514 box30328_25_gram515
private theorem box30328_25_gram513_checked : box30328_25_gram513.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram512_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram513_run box30328_25_gram513_left_eq box30328_25_gram513_right_eq box30328_25_gram514_checked box30328_25_gram515_checked

private def box30328_25_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram512_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_25_gram524_run0 : Option (Grid 12) := box30328_25_gram524_run0Rows.map Grid.ofRows
private theorem box30328_25_gram524_run0_eq : (box30328_25_gram512_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_25_gram524_run0 := by decide +kernel

private theorem box30328_25_gram524_run : box30328_25_gram512_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_25_gram524_run0 :=
  box30328_25_gram524_run0_eq

def box30328_25_gram524 : Tree 12 := .close 3 0x607550626570
private theorem box30328_25_gram524_checked : box30328_25_gram524.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram512_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram524_run (by decide +kernel)

def box30328_25_gram512 : Tree 12 := .split 0 0x0 5 7 (-88720647377406) box30328_25_gram513 box30328_25_gram524
private theorem box30328_25_gram512_checked : box30328_25_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram511_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram512_run box30328_25_gram512_left_eq box30328_25_gram512_right_eq box30328_25_gram513_checked box30328_25_gram524_checked

private def box30328_25_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram511_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_25_gram525_run0 : Option (Grid 12) := box30328_25_gram525_run0Rows.map Grid.ofRows
private theorem box30328_25_gram525_run0_eq : (box30328_25_gram511_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_25_gram525_run0 := by decide +kernel

private theorem box30328_25_gram525_run : box30328_25_gram511_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_25_gram525_run0 :=
  box30328_25_gram525_run0_eq

private def box30328_25_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram525_run0 0 0 5 7 (-88720647377406) false).map Grid.toRows)
private def box30328_25_gram525_left : Option (Grid 12) := box30328_25_gram525_leftRows.map Grid.ofRows
private theorem box30328_25_gram525_left_eq : splitChild? row30328Orientation.signs box30328_25_gram525_run0 0 0 5 7 (-88720647377406) false = box30328_25_gram525_left := by decide +kernel

private def box30328_25_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram525_run0 0 0 5 7 (-88720647377406) true).map Grid.toRows)
private def box30328_25_gram525_right : Option (Grid 12) := box30328_25_gram525_rightRows.map Grid.ofRows
private theorem box30328_25_gram525_right_eq : splitChild? row30328Orientation.signs box30328_25_gram525_run0 0 0 5 7 (-88720647377406) true = box30328_25_gram525_right := by decide +kernel

private def box30328_25_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram525_left.bind (run row30328Orientation.signs 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_25_gram526_run0 : Option (Grid 12) := box30328_25_gram526_run0Rows.map Grid.ofRows
private theorem box30328_25_gram526_run0_eq : (box30328_25_gram525_left.bind (run row30328Orientation.signs 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75)) = box30328_25_gram526_run0 := by decide +kernel

private theorem box30328_25_gram526_run : box30328_25_gram525_left.bind (run row30328Orientation.signs 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75) = box30328_25_gram526_run0 :=
  box30328_25_gram526_run0_eq

private def box30328_25_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram526_run0 0 0 0 5 (185908604231444) false).map Grid.toRows)
private def box30328_25_gram526_left : Option (Grid 12) := box30328_25_gram526_leftRows.map Grid.ofRows
private theorem box30328_25_gram526_left_eq : splitChild? row30328Orientation.signs box30328_25_gram526_run0 0 0 0 5 (185908604231444) false = box30328_25_gram526_left := by decide +kernel

private def box30328_25_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram526_run0 0 0 0 5 (185908604231444) true).map Grid.toRows)
private def box30328_25_gram526_right : Option (Grid 12) := box30328_25_gram526_rightRows.map Grid.ofRows
private theorem box30328_25_gram526_right_eq : splitChild? row30328Orientation.signs box30328_25_gram526_run0 0 0 0 5 (185908604231444) true = box30328_25_gram526_right := by decide +kernel

private def box30328_25_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram526_left.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_25_gram527_run0 : Option (Grid 12) := box30328_25_gram527_run0Rows.map Grid.ofRows
private theorem box30328_25_gram527_run0_eq : (box30328_25_gram526_left.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_25_gram527_run0 := by decide +kernel

private theorem box30328_25_gram527_run : box30328_25_gram526_left.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_25_gram527_run0 :=
  box30328_25_gram527_run0_eq

private def box30328_25_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram527_run0 0 0 0 7 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram527_left : Option (Grid 12) := box30328_25_gram527_leftRows.map Grid.ofRows
private theorem box30328_25_gram527_left_eq : splitChild? row30328Orientation.signs box30328_25_gram527_run0 0 0 0 7 (95180821442663) false = box30328_25_gram527_left := by decide +kernel

private def box30328_25_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram527_run0 0 0 0 7 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram527_right : Option (Grid 12) := box30328_25_gram527_rightRows.map Grid.ofRows
private theorem box30328_25_gram527_right_eq : splitChild? row30328Orientation.signs box30328_25_gram527_run0 0 0 0 7 (95180821442663) true = box30328_25_gram527_right := by decide +kernel

private def box30328_25_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram527_left.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_25_gram528_run0 : Option (Grid 12) := box30328_25_gram528_run0Rows.map Grid.ofRows
private theorem box30328_25_gram528_run0_eq : (box30328_25_gram527_left.bind (run row30328Orientation.signs 1 0xa072)) = box30328_25_gram528_run0 := by decide +kernel

private theorem box30328_25_gram528_run : box30328_25_gram527_left.bind (run row30328Orientation.signs 1 0xa072) = box30328_25_gram528_run0 :=
  box30328_25_gram528_run0_eq

private def box30328_25_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram528_run0 0 0 5 7 (-107639971673138) false).map Grid.toRows)
private def box30328_25_gram528_left : Option (Grid 12) := box30328_25_gram528_leftRows.map Grid.ofRows
private theorem box30328_25_gram528_left_eq : splitChild? row30328Orientation.signs box30328_25_gram528_run0 0 0 5 7 (-107639971673138) false = box30328_25_gram528_left := by decide +kernel

private def box30328_25_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram528_run0 0 0 5 7 (-107639971673138) true).map Grid.toRows)
private def box30328_25_gram528_right : Option (Grid 12) := box30328_25_gram528_rightRows.map Grid.ofRows
private theorem box30328_25_gram528_right_eq : splitChild? row30328Orientation.signs box30328_25_gram528_run0 0 0 5 7 (-107639971673138) true = box30328_25_gram528_right := by decide +kernel

private def box30328_25_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram528_left.bind (run row30328Orientation.signs 32 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b072a06370a1b7a0b7b0a7b1a5807363a26372b052a0513270a12071207210a0b7b2a6a2b572b571a5b0526052a051a120a6b765b7a0b7b3a7b2a6a6b5a2b5ba75))).map Grid.toRows)
private def box30328_25_gram529_run0 : Option (Grid 12) := box30328_25_gram529_run0Rows.map Grid.ofRows
private theorem box30328_25_gram529_run0_eq : (box30328_25_gram528_left.bind (run row30328Orientation.signs 32 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b072a06370a1b7a0b7b0a7b1a5807363a26372b052a0513270a12071207210a0b7b2a6a2b572b571a5b0526052a051a120a6b765b7a0b7b3a7b2a6a6b5a2b5ba75)) = box30328_25_gram529_run0 := by decide +kernel

private def box30328_25_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram529_run0.bind (run row30328Orientation.signs 32 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b0))).map Grid.toRows)
private def box30328_25_gram529_run32 : Option (Grid 12) := box30328_25_gram529_run32Rows.map Grid.ofRows
private theorem box30328_25_gram529_run32_eq : (box30328_25_gram529_run0.bind (run row30328Orientation.signs 32 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b0)) = box30328_25_gram529_run32 := by decide +kernel

private def box30328_25_gram529_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram529_run32.bind (run row30328Orientation.signs 13 0x8760765087307620652060b8b0a770838673807360728752b052))).map Grid.toRows)
private def box30328_25_gram529_run64 : Option (Grid 12) := box30328_25_gram529_run64Rows.map Grid.ofRows
private theorem box30328_25_gram529_run64_eq : (box30328_25_gram529_run32.bind (run row30328Orientation.signs 13 0x8760765087307620652060b8b0a770838673807360728752b052)) = box30328_25_gram529_run64 := by decide +kernel

private theorem box30328_25_gram529_run : box30328_25_gram528_left.bind (run row30328Orientation.signs 77 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b072a06370a1b7a0b7b0a7b1a5807363a26372b052a0513270a12071207210a0b7b2a6a2b572b571a5b0526052a051a120a6b765b7a0b7b3a7b2a6a6b5a2b5ba75) = box30328_25_gram529_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b072a06370a1b7a0b7b0a7b1a5807363a26372b052a0513270a12071207210a0b7b2a6a2b572b571a5b0526052a051a120a6b765b7a0b7b3a7b2a6a6b5a2b5ba75 box30328_25_gram529_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b0 box30328_25_gram529_run32_eq (box30328_25_gram529_run64_eq))

def box30328_25_gram529 : Tree 12 := .close 77 0x8760765087307620652060b8b0a770838673807360728752b052805282a072a0873063b8a8b7a0b782b6b376b2758765867380736572b0528052a05182a072a0637063b8a8b782b6b3768675b275a175876565726072a05171b072a06370a1b7a0b7b0a7b1a5807363a26372b052a0513270a12071207210a0b7b2a6a2b572b571a5b0526052a051a120a6b765b7a0b7b3a7b2a6a6b5a2b5ba75
private theorem box30328_25_gram529_checked : box30328_25_gram529.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram528_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram529_run (by decide +kernel)

private def box30328_25_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram528_right.bind (run row30328Orientation.signs 4 0x765065a776a56570))).map Grid.toRows)
private def box30328_25_gram530_run0 : Option (Grid 12) := box30328_25_gram530_run0Rows.map Grid.ofRows
private theorem box30328_25_gram530_run0_eq : (box30328_25_gram528_right.bind (run row30328Orientation.signs 4 0x765065a776a56570)) = box30328_25_gram530_run0 := by decide +kernel

private theorem box30328_25_gram530_run : box30328_25_gram528_right.bind (run row30328Orientation.signs 4 0x765065a776a56570) = box30328_25_gram530_run0 :=
  box30328_25_gram530_run0_eq

def box30328_25_gram530 : Tree 12 := .close 4 0x765065a776a56570
private theorem box30328_25_gram530_checked : box30328_25_gram530.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram528_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram530_run (by decide +kernel)

def box30328_25_gram528 : Tree 12 := .split 1 0xa072 5 7 (-107639971673138) box30328_25_gram529 box30328_25_gram530
private theorem box30328_25_gram528_checked : box30328_25_gram528.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram527_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram528_run box30328_25_gram528_left_eq box30328_25_gram528_right_eq box30328_25_gram529_checked box30328_25_gram530_checked

private def box30328_25_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram527_right.bind (run row30328Orientation.signs 4 0x8230a07380733270))).map Grid.toRows)
private def box30328_25_gram531_run0 : Option (Grid 12) := box30328_25_gram531_run0Rows.map Grid.ofRows
private theorem box30328_25_gram531_run0_eq : (box30328_25_gram527_right.bind (run row30328Orientation.signs 4 0x8230a07380733270)) = box30328_25_gram531_run0 := by decide +kernel

private theorem box30328_25_gram531_run : box30328_25_gram527_right.bind (run row30328Orientation.signs 4 0x8230a07380733270) = box30328_25_gram531_run0 :=
  box30328_25_gram531_run0_eq

private def box30328_25_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram531_run0 0 0 5 7 (-107639971673138) false).map Grid.toRows)
private def box30328_25_gram531_left : Option (Grid 12) := box30328_25_gram531_leftRows.map Grid.ofRows
private theorem box30328_25_gram531_left_eq : splitChild? row30328Orientation.signs box30328_25_gram531_run0 0 0 5 7 (-107639971673138) false = box30328_25_gram531_left := by decide +kernel

private def box30328_25_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram531_run0 0 0 5 7 (-107639971673138) true).map Grid.toRows)
private def box30328_25_gram531_right : Option (Grid 12) := box30328_25_gram531_rightRows.map Grid.ofRows
private theorem box30328_25_gram531_right_eq : splitChild? row30328Orientation.signs box30328_25_gram531_run0 0 0 5 7 (-107639971673138) true = box30328_25_gram531_right := by decide +kernel

private def box30328_25_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram531_left.bind (run row30328Orientation.signs 32 0x7086807676b57685867587658673807387306520876560738052605282a0652063b882b6b3768673607363b8b376807363a2a07272a06370a2b572b586758765637260523270a8b765b7b3a7b2a672b5a0b5ba75))).map Grid.toRows)
private def box30328_25_gram532_run0 : Option (Grid 12) := box30328_25_gram532_run0Rows.map Grid.ofRows
private theorem box30328_25_gram532_run0_eq : (box30328_25_gram531_left.bind (run row30328Orientation.signs 32 0x7086807676b57685867587658673807387306520876560738052605282a0652063b882b6b3768673607363b8b376807363a2a07272a06370a2b572b586758765637260523270a8b765b7b3a7b2a672b5a0b5ba75)) = box30328_25_gram532_run0 := by decide +kernel

private def box30328_25_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram532_run0.bind (run row30328Orientation.signs 10 0x7086807676b57685867587658673807387306520))).map Grid.toRows)
private def box30328_25_gram532_run32 : Option (Grid 12) := box30328_25_gram532_run32Rows.map Grid.ofRows
private theorem box30328_25_gram532_run32_eq : (box30328_25_gram532_run0.bind (run row30328Orientation.signs 10 0x7086807676b57685867587658673807387306520)) = box30328_25_gram532_run32 := by decide +kernel

private theorem box30328_25_gram532_run : box30328_25_gram531_left.bind (run row30328Orientation.signs 42 0x7086807676b57685867587658673807387306520876560738052605282a0652063b882b6b3768673607363b8b376807363a2a07272a06370a2b572b586758765637260523270a8b765b7b3a7b2a672b5a0b5ba75) = box30328_25_gram532_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x7086807676b57685867587658673807387306520876560738052605282a0652063b882b6b3768673607363b8b376807363a2a07272a06370a2b572b586758765637260523270a8b765b7b3a7b2a672b5a0b5ba75 box30328_25_gram532_run0_eq (box30328_25_gram532_run32_eq)

def box30328_25_gram532 : Tree 12 := .close 42 0x7086807676b57685867587658673807387306520876560738052605282a0652063b882b6b3768673607363b8b376807363a2a07272a06370a2b572b586758765637260523270a8b765b7b3a7b2a672b5a0b5ba75
private theorem box30328_25_gram532_checked : box30328_25_gram532.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram531_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram532_run (by decide +kernel)

private def box30328_25_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram531_right.bind (run row30328Orientation.signs 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75))).map Grid.toRows)
private def box30328_25_gram533_run0 : Option (Grid 12) := box30328_25_gram533_run0Rows.map Grid.ofRows
private theorem box30328_25_gram533_run0_eq : (box30328_25_gram531_right.bind (run row30328Orientation.signs 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75)) = box30328_25_gram533_run0 := by decide +kernel

private theorem box30328_25_gram533_run : box30328_25_gram531_right.bind (run row30328Orientation.signs 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75) = box30328_25_gram533_run0 :=
  box30328_25_gram533_run0_eq

def box30328_25_gram533 : Tree 12 := .close 13 0x7680873080b6867587658073b052605265b765a7b2a687b5ba75
private theorem box30328_25_gram533_checked : box30328_25_gram533.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram531_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram533_run (by decide +kernel)

def box30328_25_gram531 : Tree 12 := .split 4 0x8230a07380733270 5 7 (-107639971673138) box30328_25_gram532 box30328_25_gram533
private theorem box30328_25_gram531_checked : box30328_25_gram531.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram527_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram531_run box30328_25_gram531_left_eq box30328_25_gram531_right_eq box30328_25_gram532_checked box30328_25_gram533_checked

def box30328_25_gram527 : Tree 12 := .split 2 0xb0522150 0 7 (95180821442663) box30328_25_gram528 box30328_25_gram531
private theorem box30328_25_gram527_checked : box30328_25_gram527.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram526_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram527_run box30328_25_gram527_left_eq box30328_25_gram527_right_eq box30328_25_gram528_checked box30328_25_gram531_checked

private theorem box30328_25_gram534_run : box30328_25_gram526_right.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram526_right :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram526_right

private def box30328_25_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram526_right 0 0 0 7 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram534_left : Option (Grid 12) := box30328_25_gram534_leftRows.map Grid.ofRows
private theorem box30328_25_gram534_left_eq : splitChild? row30328Orientation.signs box30328_25_gram526_right 0 0 0 7 (95180821442663) false = box30328_25_gram534_left := by decide +kernel

private def box30328_25_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram526_right 0 0 0 7 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram534_right : Option (Grid 12) := box30328_25_gram534_rightRows.map Grid.ofRows
private theorem box30328_25_gram534_right_eq : splitChild? row30328Orientation.signs box30328_25_gram526_right 0 0 0 7 (95180821442663) true = box30328_25_gram534_right := by decide +kernel

private theorem box30328_25_gram535_run : box30328_25_gram534_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram534_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram534_left

private def box30328_25_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram534_left 0 0 5 7 (-107639971673138) false).map Grid.toRows)
private def box30328_25_gram535_left : Option (Grid 12) := box30328_25_gram535_leftRows.map Grid.ofRows
private theorem box30328_25_gram535_left_eq : splitChild? row30328Orientation.signs box30328_25_gram534_left 0 0 5 7 (-107639971673138) false = box30328_25_gram535_left := by decide +kernel

private def box30328_25_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram534_left 0 0 5 7 (-107639971673138) true).map Grid.toRows)
private def box30328_25_gram535_right : Option (Grid 12) := box30328_25_gram535_rightRows.map Grid.ofRows
private theorem box30328_25_gram535_right_eq : splitChild? row30328Orientation.signs box30328_25_gram534_left 0 0 5 7 (-107639971673138) true = box30328_25_gram535_right := by decide +kernel

private def box30328_25_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram535_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_25_gram536_run0 : Option (Grid 12) := box30328_25_gram536_run0Rows.map Grid.ofRows
private theorem box30328_25_gram536_run0_eq : (box30328_25_gram535_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75)) = box30328_25_gram536_run0 := by decide +kernel

private theorem box30328_25_gram536_run : box30328_25_gram535_left.bind (run row30328Orientation.signs 6 0xa2b572b565b7b3a7b2a6ba75) = box30328_25_gram536_run0 :=
  box30328_25_gram536_run0_eq

private def box30328_25_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram536_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram536_left : Option (Grid 12) := box30328_25_gram536_leftRows.map Grid.ofRows
private theorem box30328_25_gram536_left_eq : splitChild? row30328Orientation.signs box30328_25_gram536_run0 0 0 0 5 (197249577080042) false = box30328_25_gram536_left := by decide +kernel

private def box30328_25_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram536_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram536_right : Option (Grid 12) := box30328_25_gram536_rightRows.map Grid.ofRows
private theorem box30328_25_gram536_right_eq : splitChild? row30328Orientation.signs box30328_25_gram536_run0 0 0 0 5 (197249577080042) true = box30328_25_gram536_right := by decide +kernel

private def box30328_25_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram536_left.bind (run row30328Orientation.signs 32 0x63b882b6b376867363b8b376867363b8b376867363b8b376867363b8b37682a063b8a8b7b376867587658073b052a05163706520876582736372a07260723270721071a5a1522150))).map Grid.toRows)
private def box30328_25_gram537_run0 : Option (Grid 12) := box30328_25_gram537_run0Rows.map Grid.ofRows
private theorem box30328_25_gram537_run0_eq : (box30328_25_gram536_left.bind (run row30328Orientation.signs 32 0x63b882b6b376867363b8b376867363b8b376867363b8b376867363b8b37682a063b8a8b7b376867587658073b052a05163706520876582736372a07260723270721071a5a1522150)) = box30328_25_gram537_run0 := by decide +kernel

private def box30328_25_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram537_run0.bind (run row30328Orientation.signs 4 0x63b882b6b3768673))).map Grid.toRows)
private def box30328_25_gram537_run32 : Option (Grid 12) := box30328_25_gram537_run32Rows.map Grid.ofRows
private theorem box30328_25_gram537_run32_eq : (box30328_25_gram537_run0.bind (run row30328Orientation.signs 4 0x63b882b6b3768673)) = box30328_25_gram537_run32 := by decide +kernel

private theorem box30328_25_gram537_run : box30328_25_gram536_left.bind (run row30328Orientation.signs 36 0x63b882b6b376867363b8b376867363b8b376867363b8b376867363b8b37682a063b8a8b7b376867587658073b052a05163706520876582736372a07260723270721071a5a1522150) = box30328_25_gram537_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x63b882b6b376867363b8b376867363b8b376867363b8b376867363b8b37682a063b8a8b7b376867587658073b052a05163706520876582736372a07260723270721071a5a1522150 box30328_25_gram537_run0_eq (box30328_25_gram537_run32_eq)

private def box30328_25_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram537_run32 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram537_left : Option (Grid 12) := box30328_25_gram537_leftRows.map Grid.ofRows
private theorem box30328_25_gram537_left_eq : splitChild? row30328Orientation.signs box30328_25_gram537_run32 0 0 0 7 (83839848594065) false = box30328_25_gram537_left := by decide +kernel

private def box30328_25_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram537_run32 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram537_right : Option (Grid 12) := box30328_25_gram537_rightRows.map Grid.ofRows
private theorem box30328_25_gram537_right_eq : splitChild? row30328Orientation.signs box30328_25_gram537_run32 0 0 0 7 (83839848594065) true = box30328_25_gram537_right := by decide +kernel

private def box30328_25_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram537_left.bind (run row30328Orientation.signs 31 0xa280a870a860873082b68673807380a2a832a051a6b0637063b8a8b782b6b376a175876586736572a372a07260728752b052b271b0716370327071207210))).map Grid.toRows)
private def box30328_25_gram538_run0 : Option (Grid 12) := box30328_25_gram538_run0Rows.map Grid.ofRows
private theorem box30328_25_gram538_run0_eq : (box30328_25_gram537_left.bind (run row30328Orientation.signs 31 0xa280a870a860873082b68673807380a2a832a051a6b0637063b8a8b782b6b376a175876586736572a372a07260728752b052b271b0716370327071207210)) = box30328_25_gram538_run0 := by decide +kernel

private theorem box30328_25_gram538_run : box30328_25_gram537_left.bind (run row30328Orientation.signs 31 0xa280a870a860873082b68673807380a2a832a051a6b0637063b8a8b782b6b376a175876586736572a372a07260728752b052b271b0716370327071207210) = box30328_25_gram538_run0 :=
  box30328_25_gram538_run0_eq

def box30328_25_gram538 : Tree 12 := .close 31 0xa280a870a860873082b68673807380a2a832a051a6b0637063b8a8b782b6b376a175876586736572a372a07260728752b052b271b0716370327071207210
private theorem box30328_25_gram538_checked : box30328_25_gram538.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram537_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram538_run (by decide +kernel)

private def box30328_25_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram537_right.bind (run row30328Orientation.signs 23 0x608386738073807287526052873282a0637032707260762065206073607272a063b882b6b3768673a07380736370))).map Grid.toRows)
private def box30328_25_gram539_run0 : Option (Grid 12) := box30328_25_gram539_run0Rows.map Grid.ofRows
private theorem box30328_25_gram539_run0_eq : (box30328_25_gram537_right.bind (run row30328Orientation.signs 23 0x608386738073807287526052873282a0637032707260762065206073607272a063b882b6b3768673a07380736370)) = box30328_25_gram539_run0 := by decide +kernel

private theorem box30328_25_gram539_run : box30328_25_gram537_right.bind (run row30328Orientation.signs 23 0x608386738073807287526052873282a0637032707260762065206073607272a063b882b6b3768673a07380736370) = box30328_25_gram539_run0 :=
  box30328_25_gram539_run0_eq

def box30328_25_gram539 : Tree 12 := .close 23 0x608386738073807287526052873282a0637032707260762065206073607272a063b882b6b3768673a07380736370
private theorem box30328_25_gram539_checked : box30328_25_gram539.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram537_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram539_run (by decide +kernel)

def box30328_25_gram537 : Tree 12 := .split 36 0x63b882b6b376867363b8b376867363b8b376867363b8b376867363b8b37682a063b8a8b7b376867587658073b052a05163706520876582736372a07260723270721071a5a1522150 0 7 (83839848594065) box30328_25_gram538 box30328_25_gram539
private theorem box30328_25_gram537_checked : box30328_25_gram537.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram536_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram537_run box30328_25_gram537_left_eq box30328_25_gram537_right_eq box30328_25_gram538_checked box30328_25_gram539_checked

private def box30328_25_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram536_right.bind (run row30328Orientation.signs 13 0x605265206372b052605232706520721071a5a152a05260522150))).map Grid.toRows)
private def box30328_25_gram540_run0 : Option (Grid 12) := box30328_25_gram540_run0Rows.map Grid.ofRows
private theorem box30328_25_gram540_run0_eq : (box30328_25_gram536_right.bind (run row30328Orientation.signs 13 0x605265206372b052605232706520721071a5a152a05260522150)) = box30328_25_gram540_run0 := by decide +kernel

private theorem box30328_25_gram540_run : box30328_25_gram536_right.bind (run row30328Orientation.signs 13 0x605265206372b052605232706520721071a5a152a05260522150) = box30328_25_gram540_run0 :=
  box30328_25_gram540_run0_eq

private def box30328_25_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram540_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram540_left : Option (Grid 12) := box30328_25_gram540_leftRows.map Grid.ofRows
private theorem box30328_25_gram540_left_eq : splitChild? row30328Orientation.signs box30328_25_gram540_run0 0 0 0 7 (83839848594065) false = box30328_25_gram540_left := by decide +kernel

private def box30328_25_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram540_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram540_right : Option (Grid 12) := box30328_25_gram540_rightRows.map Grid.ofRows
private theorem box30328_25_gram540_right_eq : splitChild? row30328Orientation.signs box30328_25_gram540_run0 0 0 0 7 (83839848594065) true = box30328_25_gram540_right := by decide +kernel

private def box30328_25_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram540_left.bind (run row30328Orientation.signs 32 0x7680873080b68765867380736073b0626052652063b8876586736073652063b8b3768673607363b8b376876586736370652063b8b376867587656072b0716370652071207210))).map Grid.toRows)
private def box30328_25_gram541_run0 : Option (Grid 12) := box30328_25_gram541_run0Rows.map Grid.ofRows
private theorem box30328_25_gram541_run0_eq : (box30328_25_gram540_left.bind (run row30328Orientation.signs 32 0x7680873080b68765867380736073b0626052652063b8876586736073652063b8b3768673607363b8b376876586736370652063b8b376867587656072b0716370652071207210)) = box30328_25_gram541_run0 := by decide +kernel

private def box30328_25_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram541_run0.bind (run row30328Orientation.signs 3 0x7680873080b6))).map Grid.toRows)
private def box30328_25_gram541_run32 : Option (Grid 12) := box30328_25_gram541_run32Rows.map Grid.ofRows
private theorem box30328_25_gram541_run32_eq : (box30328_25_gram541_run0.bind (run row30328Orientation.signs 3 0x7680873080b6)) = box30328_25_gram541_run32 := by decide +kernel

private theorem box30328_25_gram541_run : box30328_25_gram540_left.bind (run row30328Orientation.signs 35 0x7680873080b68765867380736073b0626052652063b8876586736073652063b8b3768673607363b8b376876586736370652063b8b376867587656072b0716370652071207210) = box30328_25_gram541_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x7680873080b68765867380736073b0626052652063b8876586736073652063b8b3768673607363b8b376876586736370652063b8b376867587656072b0716370652071207210 box30328_25_gram541_run0_eq (box30328_25_gram541_run32_eq)

def box30328_25_gram541 : Tree 12 := .close 35 0x7680873080b68765867380736073b0626052652063b8876586736073652063b8b3768673607363b8b376876586736370652063b8b376867587656072b0716370652071207210
private theorem box30328_25_gram541_checked : box30328_25_gram541.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram540_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram541_run (by decide +kernel)

private def box30328_25_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram540_right.bind (run row30328Orientation.signs 27 0x60b56073b06250626052652063b8b37686736073637063b8b37687658673607272a06370652063b8b37686758765a073605263706520))).map Grid.toRows)
private def box30328_25_gram542_run0 : Option (Grid 12) := box30328_25_gram542_run0Rows.map Grid.ofRows
private theorem box30328_25_gram542_run0_eq : (box30328_25_gram540_right.bind (run row30328Orientation.signs 27 0x60b56073b06250626052652063b8b37686736073637063b8b37687658673607272a06370652063b8b37686758765a073605263706520)) = box30328_25_gram542_run0 := by decide +kernel

private theorem box30328_25_gram542_run : box30328_25_gram540_right.bind (run row30328Orientation.signs 27 0x60b56073b06250626052652063b8b37686736073637063b8b37687658673607272a06370652063b8b37686758765a073605263706520) = box30328_25_gram542_run0 :=
  box30328_25_gram542_run0_eq

def box30328_25_gram542 : Tree 12 := .close 27 0x60b56073b06250626052652063b8b37686736073637063b8b37687658673607272a06370652063b8b37686758765a073605263706520
private theorem box30328_25_gram542_checked : box30328_25_gram542.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram540_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram542_run (by decide +kernel)

def box30328_25_gram540 : Tree 12 := .split 13 0x605265206372b052605232706520721071a5a152a05260522150 0 7 (83839848594065) box30328_25_gram541 box30328_25_gram542
private theorem box30328_25_gram540_checked : box30328_25_gram540.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram536_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram540_run box30328_25_gram540_left_eq box30328_25_gram540_right_eq box30328_25_gram541_checked box30328_25_gram542_checked

def box30328_25_gram536 : Tree 12 := .split 6 0xa2b572b565b7b3a7b2a6ba75 0 5 (197249577080042) box30328_25_gram537 box30328_25_gram540
private theorem box30328_25_gram536_checked : box30328_25_gram536.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram535_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram536_run box30328_25_gram536_left_eq box30328_25_gram536_right_eq box30328_25_gram537_checked box30328_25_gram540_checked

private def box30328_25_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram535_right.bind (run row30328Orientation.signs 32 0xb086b07676838673b07380736073637087608730763063b8b3a7b376a3768073805282a063708760807363723270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a6ba75))).map Grid.toRows)
private def box30328_25_gram543_run0 : Option (Grid 12) := box30328_25_gram543_run0Rows.map Grid.ofRows
private theorem box30328_25_gram543_run0_eq : (box30328_25_gram535_right.bind (run row30328Orientation.signs 32 0xb086b07676838673b07380736073637087608730763063b8b3a7b376a3768073805282a063708760807363723270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a6ba75)) = box30328_25_gram543_run0 := by decide +kernel

private def box30328_25_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram543_run0.bind (run row30328Orientation.signs 5 0xb086b07676838673b073))).map Grid.toRows)
private def box30328_25_gram543_run32 : Option (Grid 12) := box30328_25_gram543_run32Rows.map Grid.ofRows
private theorem box30328_25_gram543_run32_eq : (box30328_25_gram543_run0.bind (run row30328Orientation.signs 5 0xb086b07676838673b073)) = box30328_25_gram543_run32 := by decide +kernel

private theorem box30328_25_gram543_run : box30328_25_gram535_right.bind (run row30328Orientation.signs 37 0xb086b07676838673b07380736073637087608730763063b8b3a7b376a3768073805282a063708760807363723270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a6ba75) = box30328_25_gram543_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xb086b07676838673b07380736073637087608730763063b8b3a7b376a3768073805282a063708760807363723270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a6ba75 box30328_25_gram543_run0_eq (box30328_25_gram543_run32_eq)

def box30328_25_gram543 : Tree 12 := .close 37 0xb086b07676838673b07380736073637087608730763063b8b3a7b376a3768073805282a063708760807363723270a8b782b6a076a6b5a2b572b586758765a072605265b765a7b2a6ba75
private theorem box30328_25_gram543_checked : box30328_25_gram543.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram535_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram543_run (by decide +kernel)

def box30328_25_gram535 : Tree 12 := .split 0 0x0 5 7 (-107639971673138) box30328_25_gram536 box30328_25_gram543
private theorem box30328_25_gram535_checked : box30328_25_gram535.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram534_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram535_run box30328_25_gram535_left_eq box30328_25_gram535_right_eq box30328_25_gram536_checked box30328_25_gram543_checked

private def box30328_25_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram534_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_25_gram544_run0 : Option (Grid 12) := box30328_25_gram544_run0Rows.map Grid.ofRows
private theorem box30328_25_gram544_run0_eq : (box30328_25_gram534_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_25_gram544_run0 := by decide +kernel

private theorem box30328_25_gram544_run : box30328_25_gram534_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_25_gram544_run0 :=
  box30328_25_gram544_run0_eq

private def box30328_25_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram544_run0 0 0 5 7 (-107639971673138) false).map Grid.toRows)
private def box30328_25_gram544_left : Option (Grid 12) := box30328_25_gram544_leftRows.map Grid.ofRows
private theorem box30328_25_gram544_left_eq : splitChild? row30328Orientation.signs box30328_25_gram544_run0 0 0 5 7 (-107639971673138) false = box30328_25_gram544_left := by decide +kernel

private def box30328_25_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram544_run0 0 0 5 7 (-107639971673138) true).map Grid.toRows)
private def box30328_25_gram544_right : Option (Grid 12) := box30328_25_gram544_rightRows.map Grid.ofRows
private theorem box30328_25_gram544_right_eq : splitChild? row30328Orientation.signs box30328_25_gram544_run0 0 0 5 7 (-107639971673138) true = box30328_25_gram544_right := by decide +kernel

private def box30328_25_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram544_left.bind (run row30328Orientation.signs 32 0x80b6b086b065867380736073b06260526370652063b886758765b26560736052652063b8b3768673607363b8b376867363b8b37663a263706372605272a0327065b7b3a7a2b572b5a0b5ba7586758765))).map Grid.toRows)
private def box30328_25_gram545_run0 : Option (Grid 12) := box30328_25_gram545_run0Rows.map Grid.ofRows
private theorem box30328_25_gram545_run0_eq : (box30328_25_gram544_left.bind (run row30328Orientation.signs 32 0x80b6b086b065867380736073b06260526370652063b886758765b26560736052652063b8b3768673607363b8b376867363b8b37663a263706372605272a0327065b7b3a7a2b572b5a0b5ba7586758765)) = box30328_25_gram545_run0 := by decide +kernel

private def box30328_25_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram545_run0.bind (run row30328Orientation.signs 8 0x80b6b086b065867380736073b0626052))).map Grid.toRows)
private def box30328_25_gram545_run32 : Option (Grid 12) := box30328_25_gram545_run32Rows.map Grid.ofRows
private theorem box30328_25_gram545_run32_eq : (box30328_25_gram545_run0.bind (run row30328Orientation.signs 8 0x80b6b086b065867380736073b0626052)) = box30328_25_gram545_run32 := by decide +kernel

private theorem box30328_25_gram545_run : box30328_25_gram544_left.bind (run row30328Orientation.signs 40 0x80b6b086b065867380736073b06260526370652063b886758765b26560736052652063b8b3768673607363b8b376867363b8b37663a263706372605272a0327065b7b3a7a2b572b5a0b5ba7586758765) = box30328_25_gram545_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x80b6b086b065867380736073b06260526370652063b886758765b26560736052652063b8b3768673607363b8b376867363b8b37663a263706372605272a0327065b7b3a7a2b572b5a0b5ba7586758765 box30328_25_gram545_run0_eq (box30328_25_gram545_run32_eq)

def box30328_25_gram545 : Tree 12 := .close 40 0x80b6b086b065867380736073b06260526370652063b886758765b26560736052652063b8b3768673607363b8b376867363b8b37663a263706372605272a0327065b7b3a7a2b572b5a0b5ba7586758765
private theorem box30328_25_gram545_checked : box30328_25_gram545.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram544_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram545_run (by decide +kernel)

private def box30328_25_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram544_right.bind (run row30328Orientation.signs 14 0x763063b8b376637063b7b3a7a37263726052327065b772b5ba758675))).map Grid.toRows)
private def box30328_25_gram546_run0 : Option (Grid 12) := box30328_25_gram546_run0Rows.map Grid.ofRows
private theorem box30328_25_gram546_run0_eq : (box30328_25_gram544_right.bind (run row30328Orientation.signs 14 0x763063b8b376637063b7b3a7a37263726052327065b772b5ba758675)) = box30328_25_gram546_run0 := by decide +kernel

private theorem box30328_25_gram546_run : box30328_25_gram544_right.bind (run row30328Orientation.signs 14 0x763063b8b376637063b7b3a7a37263726052327065b772b5ba758675) = box30328_25_gram546_run0 :=
  box30328_25_gram546_run0_eq

def box30328_25_gram546 : Tree 12 := .close 14 0x763063b8b376637063b7b3a7a37263726052327065b772b5ba758675
private theorem box30328_25_gram546_checked : box30328_25_gram546.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram544_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram546_run (by decide +kernel)

def box30328_25_gram544 : Tree 12 := .split 1 0xa073 5 7 (-107639971673138) box30328_25_gram545 box30328_25_gram546
private theorem box30328_25_gram544_checked : box30328_25_gram544.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram534_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram544_run box30328_25_gram544_left_eq box30328_25_gram544_right_eq box30328_25_gram545_checked box30328_25_gram546_checked

def box30328_25_gram534 : Tree 12 := .split 0 0x0 0 7 (95180821442663) box30328_25_gram535 box30328_25_gram544
private theorem box30328_25_gram534_checked : box30328_25_gram534.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram526_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram534_run box30328_25_gram534_left_eq box30328_25_gram534_right_eq box30328_25_gram535_checked box30328_25_gram544_checked

def box30328_25_gram526 : Tree 12 := .split 9 0xb2a672a672b58765a6b765b7b2a6a6b5ba75 0 5 (185908604231444) box30328_25_gram527 box30328_25_gram534
private theorem box30328_25_gram526_checked : box30328_25_gram526.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram525_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram526_run box30328_25_gram526_left_eq box30328_25_gram526_right_eq box30328_25_gram527_checked box30328_25_gram534_checked

private def box30328_25_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram525_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_25_gram547_run0 : Option (Grid 12) := box30328_25_gram547_run0Rows.map Grid.ofRows
private theorem box30328_25_gram547_run0_eq : (box30328_25_gram525_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_25_gram547_run0 := by decide +kernel

private theorem box30328_25_gram547_run : box30328_25_gram525_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_25_gram547_run0 :=
  box30328_25_gram547_run0_eq

def box30328_25_gram547 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_25_gram547_checked : box30328_25_gram547.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram525_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram547_run (by decide +kernel)

def box30328_25_gram525 : Tree 12 := .split 1 0xa073 5 7 (-88720647377406) box30328_25_gram526 box30328_25_gram547
private theorem box30328_25_gram525_checked : box30328_25_gram525.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram511_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram525_run box30328_25_gram525_left_eq box30328_25_gram525_right_eq box30328_25_gram526_checked box30328_25_gram547_checked

def box30328_25_gram511 : Tree 12 := .split 1 0x6052 0 7 (72498875745468) box30328_25_gram512 box30328_25_gram525
private theorem box30328_25_gram511_checked : box30328_25_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram499_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram511_run box30328_25_gram511_left_eq box30328_25_gram511_right_eq box30328_25_gram512_checked box30328_25_gram525_checked

def box30328_25_gram499 : Tree 12 := .split 4 0x65b775a665b765a7 0 5 (163226658534249) box30328_25_gram500 box30328_25_gram511
theorem box30328_25_gram499_checked : box30328_25_gram499.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram499_run box30328_25_gram499_left_eq box30328_25_gram499_right_eq box30328_25_gram500_checked box30328_25_gram511_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

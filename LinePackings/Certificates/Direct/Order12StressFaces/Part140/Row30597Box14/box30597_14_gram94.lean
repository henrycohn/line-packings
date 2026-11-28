module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box14.Bounds

/-! # Gram checks for row 30597 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram74_right.bind (run row30597Orientation.signs 8 0xb175b761b5a7b1a7a751b16271526152))).map Grid.toRows)
private def box30597_14_gram94_run0 : Option (Grid 12) := box30597_14_gram94_run0Rows.map Grid.ofRows
private theorem box30597_14_gram94_run0_eq : (box30597_14_gram74_right.bind (run row30597Orientation.signs 8 0xb175b761b5a7b1a7a751b16271526152)) = box30597_14_gram94_run0 := by decide +kernel

private theorem box30597_14_gram94_run : box30597_14_gram74_right.bind (run row30597Orientation.signs 8 0xb175b761b5a7b1a7a751b16271526152) = box30597_14_gram94_run0 :=
  box30597_14_gram94_run0_eq

private def box30597_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram94_run0 0 0 1 10 (193515251209500) false).map Grid.toRows)
private def box30597_14_gram94_left : Option (Grid 12) := box30597_14_gram94_leftRows.map Grid.ofRows
private theorem box30597_14_gram94_left_eq : splitChild? row30597Orientation.signs box30597_14_gram94_run0 0 0 1 10 (193515251209500) false = box30597_14_gram94_left := by decide +kernel

private def box30597_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram94_run0 0 0 1 10 (193515251209500) true).map Grid.toRows)
private def box30597_14_gram94_right : Option (Grid 12) := box30597_14_gram94_rightRows.map Grid.ofRows
private theorem box30597_14_gram94_right_eq : splitChild? row30597Orientation.signs box30597_14_gram94_run0 0 0 1 10 (193515251209500) true = box30597_14_gram94_right := by decide +kernel

private def box30597_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram94_left.bind (run row30597Orientation.signs 7 0x81a5b761b5a785a7b1a2a751a251))).map Grid.toRows)
private def box30597_14_gram95_run0 : Option (Grid 12) := box30597_14_gram95_run0Rows.map Grid.ofRows
private theorem box30597_14_gram95_run0_eq : (box30597_14_gram94_left.bind (run row30597Orientation.signs 7 0x81a5b761b5a785a7b1a2a751a251)) = box30597_14_gram95_run0 := by decide +kernel

private theorem box30597_14_gram95_run : box30597_14_gram94_left.bind (run row30597Orientation.signs 7 0x81a5b761b5a785a7b1a2a751a251) = box30597_14_gram95_run0 :=
  box30597_14_gram95_run0_eq

private def box30597_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram95_run0 0 0 1 2 (153572037909297) false).map Grid.toRows)
private def box30597_14_gram95_left : Option (Grid 12) := box30597_14_gram95_leftRows.map Grid.ofRows
private theorem box30597_14_gram95_left_eq : splitChild? row30597Orientation.signs box30597_14_gram95_run0 0 0 1 2 (153572037909297) false = box30597_14_gram95_left := by decide +kernel

private def box30597_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram95_run0 0 0 1 2 (153572037909297) true).map Grid.toRows)
private def box30597_14_gram95_right : Option (Grid 12) := box30597_14_gram95_rightRows.map Grid.ofRows
private theorem box30597_14_gram95_right_eq : splitChild? row30597Orientation.signs box30597_14_gram95_run0 0 0 1 2 (153572037909297) true = box30597_14_gram95_right := by decide +kernel

private def box30597_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram95_left.bind (run row30597Orientation.signs 32 0xa1858175857185a781a5a7858175857185a781a781a5a78585bab871b861b76181a781a5a785b175816085ba80a7b576b871b861b761a751816080a7b175b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_14_gram96_run0 : Option (Grid 12) := box30597_14_gram96_run0Rows.map Grid.ofRows
private theorem box30597_14_gram96_run0_eq : (box30597_14_gram95_left.bind (run row30597Orientation.signs 32 0xa1858175857185a781a5a7858175857185a781a781a5a78585bab871b861b76181a781a5a785b175816085ba80a7b576b871b861b761a751816080a7b175b1a27152615270526052a251a0515021)) = box30597_14_gram96_run0 := by decide +kernel

private def box30597_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram96_run0.bind (run row30597Orientation.signs 7 0xa1858175857185a781a5a7858175))).map Grid.toRows)
private def box30597_14_gram96_run32 : Option (Grid 12) := box30597_14_gram96_run32Rows.map Grid.ofRows
private theorem box30597_14_gram96_run32_eq : (box30597_14_gram96_run0.bind (run row30597Orientation.signs 7 0xa1858175857185a781a5a7858175)) = box30597_14_gram96_run32 := by decide +kernel

private theorem box30597_14_gram96_run : box30597_14_gram95_left.bind (run row30597Orientation.signs 39 0xa1858175857185a781a5a7858175857185a781a781a5a78585bab871b861b76181a781a5a785b175816085ba80a7b576b871b861b761a751816080a7b175b1a27152615270526052a251a0515021) = box30597_14_gram96_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0xa1858175857185a781a5a7858175857185a781a781a5a78585bab871b861b76181a781a5a785b175816085ba80a7b576b871b861b761a751816080a7b175b1a27152615270526052a251a0515021 box30597_14_gram96_run0_eq (box30597_14_gram96_run32_eq)

def box30597_14_gram96 : Tree 12 := .close 39 0xa1858175857185a781a5a7858175857185a781a781a5a78585bab871b861b76181a781a5a785b175816085ba80a7b576b871b861b761a751816080a7b175b1a27152615270526052a251a0515021
private theorem box30597_14_gram96_checked : box30597_14_gram96.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram95_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram96_run (by decide +kernel)

private def box30597_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram95_right.bind (run row30597Orientation.signs 3 0x75a8a7517152))).map Grid.toRows)
private def box30597_14_gram97_run0 : Option (Grid 12) := box30597_14_gram97_run0Rows.map Grid.ofRows
private theorem box30597_14_gram97_run0_eq : (box30597_14_gram95_right.bind (run row30597Orientation.signs 3 0x75a8a7517152)) = box30597_14_gram97_run0 := by decide +kernel

private theorem box30597_14_gram97_run : box30597_14_gram95_right.bind (run row30597Orientation.signs 3 0x75a8a7517152) = box30597_14_gram97_run0 :=
  box30597_14_gram97_run0_eq

def box30597_14_gram97 : Tree 12 := .close 3 0x75a8a7517152
private theorem box30597_14_gram97_checked : box30597_14_gram97.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram97_run (by decide +kernel)

def box30597_14_gram95 : Tree 12 := .split 7 0x81a5b761b5a785a7b1a2a751a251 1 2 (153572037909297) box30597_14_gram96 box30597_14_gram97
private theorem box30597_14_gram95_checked : box30597_14_gram95.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box30597_14_gram95_run box30597_14_gram95_left_eq box30597_14_gram95_right_eq box30597_14_gram96_checked box30597_14_gram97_checked

private def box30597_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram94_right.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_14_gram98_run0 : Option (Grid 12) := box30597_14_gram98_run0Rows.map Grid.ofRows
private theorem box30597_14_gram98_run0_eq : (box30597_14_gram94_right.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_14_gram98_run0 := by decide +kernel

private theorem box30597_14_gram98_run : box30597_14_gram94_right.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_14_gram98_run0 :=
  box30597_14_gram98_run0_eq

private def box30597_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram98_run0 0 0 1 2 (153572037909297) false).map Grid.toRows)
private def box30597_14_gram98_left : Option (Grid 12) := box30597_14_gram98_leftRows.map Grid.ofRows
private theorem box30597_14_gram98_left_eq : splitChild? row30597Orientation.signs box30597_14_gram98_run0 0 0 1 2 (153572037909297) false = box30597_14_gram98_left := by decide +kernel

private def box30597_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_14_gram98_run0 0 0 1 2 (153572037909297) true).map Grid.toRows)
private def box30597_14_gram98_right : Option (Grid 12) := box30597_14_gram98_rightRows.map Grid.ofRows
private theorem box30597_14_gram98_right_eq : splitChild? row30597Orientation.signs box30597_14_gram98_run0 0 0 1 2 (153572037909297) true = box30597_14_gram98_right := by decide +kernel

private def box30597_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram98_left.bind (run row30597Orientation.signs 12 0x71a881a5857181a7a751816080a7715270526052a0515021))).map Grid.toRows)
private def box30597_14_gram99_run0 : Option (Grid 12) := box30597_14_gram99_run0Rows.map Grid.ofRows
private theorem box30597_14_gram99_run0_eq : (box30597_14_gram98_left.bind (run row30597Orientation.signs 12 0x71a881a5857181a7a751816080a7715270526052a0515021)) = box30597_14_gram99_run0 := by decide +kernel

private theorem box30597_14_gram99_run : box30597_14_gram98_left.bind (run row30597Orientation.signs 12 0x71a881a5857181a7a751816080a7715270526052a0515021) = box30597_14_gram99_run0 :=
  box30597_14_gram99_run0_eq

def box30597_14_gram99 : Tree 12 := .close 12 0x71a881a5857181a7a751816080a7715270526052a0515021
private theorem box30597_14_gram99_checked : box30597_14_gram99.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box30597_14_gram99_run (by decide +kernel)

private def box30597_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_14_gram98_right.bind (run row30597Orientation.signs 13 0xa18781a681a5a7858571a751a651a650817571526152a0515021))).map Grid.toRows)
private def box30597_14_gram100_run0 : Option (Grid 12) := box30597_14_gram100_run0Rows.map Grid.ofRows
private theorem box30597_14_gram100_run0_eq : (box30597_14_gram98_right.bind (run row30597Orientation.signs 13 0xa18781a681a5a7858571a751a651a650817571526152a0515021)) = box30597_14_gram100_run0 := by decide +kernel

private theorem box30597_14_gram100_run : box30597_14_gram98_right.bind (run row30597Orientation.signs 13 0xa18781a681a5a7858571a751a651a650817571526152a0515021) = box30597_14_gram100_run0 :=
  box30597_14_gram100_run0_eq

def box30597_14_gram100 : Tree 12 := .close 13 0xa18781a681a5a7858571a751a651a650817571526152a0515021
private theorem box30597_14_gram100_checked : box30597_14_gram100.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box30597_14_gram100_run (by decide +kernel)

def box30597_14_gram98 : Tree 12 := .split 3 0x81a585a7a751 1 2 (153572037909297) box30597_14_gram99 box30597_14_gram100
private theorem box30597_14_gram98_checked : box30597_14_gram98.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram98_run box30597_14_gram98_left_eq box30597_14_gram98_right_eq box30597_14_gram99_checked box30597_14_gram100_checked

def box30597_14_gram94 : Tree 12 := .split 8 0xb175b761b5a7b1a7a751b16271526152 1 10 (193515251209500) box30597_14_gram95 box30597_14_gram98
theorem box30597_14_gram94_checked : box30597_14_gram94.checkToFrom row30597Orientation.signs (fun _ => false) box30597_14_gram74_right = true :=
  Tree.checkToFrom_split_eq box30597_14_gram94_run box30597_14_gram94_left_eq box30597_14_gram94_right_eq box30597_14_gram95_checked box30597_14_gram98_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

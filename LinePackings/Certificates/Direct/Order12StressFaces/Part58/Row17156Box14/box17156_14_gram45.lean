module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box14.Bounds

/-! # Gram checks for row 17156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_14_gram45_run : box17156_14_gram1_right.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram1_right :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram1_right

private def box17156_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram1_right 0 0 1 6 (-150322878007114) false).map Grid.toRows)
private def box17156_14_gram45_left : Option (Grid 12) := box17156_14_gram45_leftRows.map Grid.ofRows
private theorem box17156_14_gram45_left_eq : splitChild? row17156Orientation.signs box17156_14_gram1_right 0 0 1 6 (-150322878007114) false = box17156_14_gram45_left := by decide +kernel

private def box17156_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram1_right 0 0 1 6 (-150322878007114) true).map Grid.toRows)
private def box17156_14_gram45_right : Option (Grid 12) := box17156_14_gram45_rightRows.map Grid.ofRows
private theorem box17156_14_gram45_right_eq : splitChild? row17156Orientation.signs box17156_14_gram1_right 0 0 1 6 (-150322878007114) true = box17156_14_gram45_right := by decide +kernel

private def box17156_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram45_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_14_gram46_run0 : Option (Grid 12) := box17156_14_gram46_run0Rows.map Grid.ofRows
private theorem box17156_14_gram46_run0_eq : (box17156_14_gram45_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_14_gram46_run0 := by decide +kernel

private theorem box17156_14_gram46_run : box17156_14_gram45_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_14_gram46_run0 :=
  box17156_14_gram46_run0_eq

def box17156_14_gram46 : Tree 12 := .close 1 0x6021
private theorem box17156_14_gram46_checked : box17156_14_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram46_run (by decide +kernel)

private theorem box17156_14_gram47_run : box17156_14_gram45_right.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram45_right :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram45_right

private def box17156_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram45_right 0 0 1 2 (93944516298201) false).map Grid.toRows)
private def box17156_14_gram47_left : Option (Grid 12) := box17156_14_gram47_leftRows.map Grid.ofRows
private theorem box17156_14_gram47_left_eq : splitChild? row17156Orientation.signs box17156_14_gram45_right 0 0 1 2 (93944516298201) false = box17156_14_gram47_left := by decide +kernel

private def box17156_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram45_right 0 0 1 2 (93944516298201) true).map Grid.toRows)
private def box17156_14_gram47_right : Option (Grid 12) := box17156_14_gram47_rightRows.map Grid.ofRows
private theorem box17156_14_gram47_right_eq : splitChild? row17156Orientation.signs box17156_14_gram45_right 0 0 1 2 (93944516298201) true = box17156_14_gram47_right := by decide +kernel

private def box17156_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram47_left.bind (run row17156Orientation.signs 7 0x7432736271625132632143213210))).map Grid.toRows)
private def box17156_14_gram48_run0 : Option (Grid 12) := box17156_14_gram48_run0Rows.map Grid.ofRows
private theorem box17156_14_gram48_run0_eq : (box17156_14_gram47_left.bind (run row17156Orientation.signs 7 0x7432736271625132632143213210)) = box17156_14_gram48_run0 := by decide +kernel

private theorem box17156_14_gram48_run : box17156_14_gram47_left.bind (run row17156Orientation.signs 7 0x7432736271625132632143213210) = box17156_14_gram48_run0 :=
  box17156_14_gram48_run0_eq

private def box17156_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram48_run0 0 0 1 6 (-135673174146852) false).map Grid.toRows)
private def box17156_14_gram48_left : Option (Grid 12) := box17156_14_gram48_leftRows.map Grid.ofRows
private theorem box17156_14_gram48_left_eq : splitChild? row17156Orientation.signs box17156_14_gram48_run0 0 0 1 6 (-135673174146852) false = box17156_14_gram48_left := by decide +kernel

private def box17156_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram48_run0 0 0 1 6 (-135673174146852) true).map Grid.toRows)
private def box17156_14_gram48_right : Option (Grid 12) := box17156_14_gram48_rightRows.map Grid.ofRows
private theorem box17156_14_gram48_right_eq : splitChild? row17156Orientation.signs box17156_14_gram48_run0 0 0 1 6 (-135673174146852) true = box17156_14_gram48_right := by decide +kernel

private def box17156_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram48_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_14_gram49_run0 : Option (Grid 12) := box17156_14_gram49_run0Rows.map Grid.ofRows
private theorem box17156_14_gram49_run0_eq : (box17156_14_gram48_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_14_gram49_run0 := by decide +kernel

private theorem box17156_14_gram49_run : box17156_14_gram48_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_14_gram49_run0 :=
  box17156_14_gram49_run0_eq

def box17156_14_gram49 : Tree 12 := .close 1 0x6021
private theorem box17156_14_gram49_checked : box17156_14_gram49.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram49_run (by decide +kernel)

private def box17156_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram48_right.bind (run row17156Orientation.signs 31 0x82b5b2a4ba84a16484a2a67298718571a27182b5b2a4a1647164b26363728432743285718271ba61732182a7b1a673a2a672a34287a1a271a2767164a641))).map Grid.toRows)
private def box17156_14_gram50_run0 : Option (Grid 12) := box17156_14_gram50_run0Rows.map Grid.ofRows
private theorem box17156_14_gram50_run0_eq : (box17156_14_gram48_right.bind (run row17156Orientation.signs 31 0x82b5b2a4ba84a16484a2a67298718571a27182b5b2a4a1647164b26363728432743285718271ba61732182a7b1a673a2a672a34287a1a271a2767164a641)) = box17156_14_gram50_run0 := by decide +kernel

private theorem box17156_14_gram50_run : box17156_14_gram48_right.bind (run row17156Orientation.signs 31 0x82b5b2a4ba84a16484a2a67298718571a27182b5b2a4a1647164b26363728432743285718271ba61732182a7b1a673a2a672a34287a1a271a2767164a641) = box17156_14_gram50_run0 :=
  box17156_14_gram50_run0_eq

private def box17156_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram50_run0 0 0 1 2 (85515262859580) false).map Grid.toRows)
private def box17156_14_gram50_left : Option (Grid 12) := box17156_14_gram50_leftRows.map Grid.ofRows
private theorem box17156_14_gram50_left_eq : splitChild? row17156Orientation.signs box17156_14_gram50_run0 0 0 1 2 (85515262859580) false = box17156_14_gram50_left := by decide +kernel

private def box17156_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram50_run0 0 0 1 2 (85515262859580) true).map Grid.toRows)
private def box17156_14_gram50_right : Option (Grid 12) := box17156_14_gram50_rightRows.map Grid.ofRows
private theorem box17156_14_gram50_right_eq : splitChild? row17156Orientation.signs box17156_14_gram50_run0 0 0 1 2 (85515262859580) true = box17156_14_gram50_right := by decide +kernel

private def box17156_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram50_left.bind (run row17156Orientation.signs 32 0x312032a882b5b295b9a3b2a392a3a983a382a971a2718521a321b3a8519782b5a1b4b2a4ba84a164a983b263916384a2a67263727162b142b132a27182714261a3217321632192303210))).map Grid.toRows)
private def box17156_14_gram51_run0 : Option (Grid 12) := box17156_14_gram51_run0Rows.map Grid.ofRows
private theorem box17156_14_gram51_run0_eq : (box17156_14_gram50_left.bind (run row17156Orientation.signs 32 0x312032a882b5b295b9a3b2a392a3a983a382a971a2718521a321b3a8519782b5a1b4b2a4ba84a164a983b263916384a2a67263727162b142b132a27182714261a3217321632192303210)) = box17156_14_gram51_run0 := by decide +kernel

private def box17156_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram51_run0.bind (run row17156Orientation.signs 5 0x312032a882b5b295b9a3))).map Grid.toRows)
private def box17156_14_gram51_run32 : Option (Grid 12) := box17156_14_gram51_run32Rows.map Grid.ofRows
private theorem box17156_14_gram51_run32_eq : (box17156_14_gram51_run0.bind (run row17156Orientation.signs 5 0x312032a882b5b295b9a3)) = box17156_14_gram51_run32 := by decide +kernel

private theorem box17156_14_gram51_run : box17156_14_gram50_left.bind (run row17156Orientation.signs 37 0x312032a882b5b295b9a3b2a392a3a983a382a971a2718521a321b3a8519782b5a1b4b2a4ba84a164a983b263916384a2a67263727162b142b132a27182714261a3217321632192303210) = box17156_14_gram51_run32 :=
  run_from_eq row17156Orientation.signs 32 5 0x312032a882b5b295b9a3b2a392a3a983a382a971a2718521a321b3a8519782b5a1b4b2a4ba84a164a983b263916384a2a67263727162b142b132a27182714261a3217321632192303210 box17156_14_gram51_run0_eq (box17156_14_gram51_run32_eq)

def box17156_14_gram51 : Tree 12 := .close 37 0x312032a882b5b295b9a3b2a392a3a983a382a971a2718521a321b3a8519782b5a1b4b2a4ba84a164a983b263916384a2a67263727162b142b132a27182714261a3217321632192303210
private theorem box17156_14_gram51_checked : box17156_14_gram51.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box17156_14_gram51_run (by decide +kernel)

private def box17156_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram50_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_14_gram52_run0 : Option (Grid 12) := box17156_14_gram52_run0Rows.map Grid.ofRows
private theorem box17156_14_gram52_run0_eq : (box17156_14_gram50_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_14_gram52_run0 := by decide +kernel

private theorem box17156_14_gram52_run : box17156_14_gram50_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_14_gram52_run0 :=
  box17156_14_gram52_run0_eq

def box17156_14_gram52 : Tree 12 := .close 1 0x6021
private theorem box17156_14_gram52_checked : box17156_14_gram52.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram52_run (by decide +kernel)

def box17156_14_gram50 : Tree 12 := .split 31 0x82b5b2a4ba84a16484a2a67298718571a27182b5b2a4a1647164b26363728432743285718271ba61732182a7b1a673a2a672a34287a1a271a2767164a641 1 2 (85515262859580) box17156_14_gram51 box17156_14_gram52
private theorem box17156_14_gram50_checked : box17156_14_gram50.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram50_run box17156_14_gram50_left_eq box17156_14_gram50_right_eq box17156_14_gram51_checked box17156_14_gram52_checked

def box17156_14_gram48 : Tree 12 := .split 7 0x7432736271625132632143213210 1 6 (-135673174146852) box17156_14_gram49 box17156_14_gram50
private theorem box17156_14_gram48_checked : box17156_14_gram48.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram47_left = true :=
  Tree.checkToFrom_split_eq box17156_14_gram48_run box17156_14_gram48_left_eq box17156_14_gram48_right_eq box17156_14_gram49_checked box17156_14_gram50_checked

private def box17156_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_gram47_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_14_gram53_run0 : Option (Grid 12) := box17156_14_gram53_run0Rows.map Grid.ofRows
private theorem box17156_14_gram53_run0_eq : (box17156_14_gram47_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_14_gram53_run0 := by decide +kernel

private theorem box17156_14_gram53_run : box17156_14_gram47_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_14_gram53_run0 :=
  box17156_14_gram53_run0_eq

def box17156_14_gram53 : Tree 12 := .close 1 0x6021
private theorem box17156_14_gram53_checked : box17156_14_gram53.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box17156_14_gram53_run (by decide +kernel)

def box17156_14_gram47 : Tree 12 := .split 0 0x0 1 2 (93944516298201) box17156_14_gram48 box17156_14_gram53
private theorem box17156_14_gram47_checked : box17156_14_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram47_run box17156_14_gram47_left_eq box17156_14_gram47_right_eq box17156_14_gram48_checked box17156_14_gram53_checked

def box17156_14_gram45 : Tree 12 := .split 0 0x0 1 6 (-150322878007114) box17156_14_gram46 box17156_14_gram47
theorem box17156_14_gram45_checked : box17156_14_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_14_gram45_run box17156_14_gram45_left_eq box17156_14_gram45_right_eq box17156_14_gram46_checked box17156_14_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram6_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram136_run0 : Option (Grid 12) := box19941_25_gram136_run0Rows.map Grid.ofRows
private theorem box19941_25_gram136_run0_eq : (box19941_25_gram6_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram136_run0 := by decide +kernel

private theorem box19941_25_gram136_run : box19941_25_gram6_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram136_run0 :=
  box19941_25_gram136_run0_eq

private def box19941_25_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram136_run0 0 0 3 11 (-140544712837055) false).map Grid.toRows)
private def box19941_25_gram136_left : Option (Grid 12) := box19941_25_gram136_leftRows.map Grid.ofRows
private theorem box19941_25_gram136_left_eq : splitChild? row19941Orientation.signs box19941_25_gram136_run0 0 0 3 11 (-140544712837055) false = box19941_25_gram136_left := by decide +kernel

private def box19941_25_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram136_run0 0 0 3 11 (-140544712837055) true).map Grid.toRows)
private def box19941_25_gram136_right : Option (Grid 12) := box19941_25_gram136_rightRows.map Grid.ofRows
private theorem box19941_25_gram136_right_eq : splitChild? row19941Orientation.signs box19941_25_gram136_run0 0 0 3 11 (-140544712837055) true = box19941_25_gram136_right := by decide +kernel

private def box19941_25_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram136_left.bind (run row19941Orientation.signs 27 0xb031b1a7a1b471b4b174b471b74174ba71bab17474b1b74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab731))).map Grid.toRows)
private def box19941_25_gram137_run0 : Option (Grid 12) := box19941_25_gram137_run0Rows.map Grid.ofRows
private theorem box19941_25_gram137_run0_eq : (box19941_25_gram136_left.bind (run row19941Orientation.signs 27 0xb031b1a7a1b471b4b174b471b74174ba71bab17474b1b74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab731)) = box19941_25_gram137_run0 := by decide +kernel

private theorem box19941_25_gram137_run : box19941_25_gram136_left.bind (run row19941Orientation.signs 27 0xb031b1a7a1b471b4b174b471b74174ba71bab17474b1b74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab731) = box19941_25_gram137_run0 :=
  box19941_25_gram137_run0_eq

def box19941_25_gram137 : Tree 12 := .close 27 0xb031b1a7a1b471b4b174b471b74174ba71bab17474b1b74174bab74174bab74174bab74174bab74174ba71bab74174bab74174bab731
private theorem box19941_25_gram137_checked : box19941_25_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram136_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram137_run (by decide +kernel)

private theorem box19941_25_gram138_run : box19941_25_gram136_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram136_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram136_right

private def box19941_25_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram136_right 0 0 4 11 (95180821442663) false).map Grid.toRows)
private def box19941_25_gram138_left : Option (Grid 12) := box19941_25_gram138_leftRows.map Grid.ofRows
private theorem box19941_25_gram138_left_eq : splitChild? row19941Orientation.signs box19941_25_gram136_right 0 0 4 11 (95180821442663) false = box19941_25_gram138_left := by decide +kernel

private def box19941_25_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram136_right 0 0 4 11 (95180821442663) true).map Grid.toRows)
private def box19941_25_gram138_right : Option (Grid 12) := box19941_25_gram138_rightRows.map Grid.ofRows
private theorem box19941_25_gram138_right_eq : splitChild? row19941Orientation.signs box19941_25_gram136_right 0 0 4 11 (95180821442663) true = box19941_25_gram138_right := by decide +kernel

private theorem box19941_25_gram139_run : box19941_25_gram138_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram138_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram138_left

private def box19941_25_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram138_left 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram139_left : Option (Grid 12) := box19941_25_gram139_leftRows.map Grid.ofRows
private theorem box19941_25_gram139_left_eq : splitChild? row19941Orientation.signs box19941_25_gram138_left 0 0 1 11 (49816930048273) false = box19941_25_gram139_left := by decide +kernel

private def box19941_25_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram138_left 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram139_right : Option (Grid 12) := box19941_25_gram139_rightRows.map Grid.ofRows
private theorem box19941_25_gram139_right_eq : splitChild? row19941Orientation.signs box19941_25_gram138_left 0 0 1 11 (49816930048273) true = box19941_25_gram139_right := by decide +kernel

private def box19941_25_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram139_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051))).map Grid.toRows)
private def box19941_25_gram140_run0 : Option (Grid 12) := box19941_25_gram140_run0Rows.map Grid.ofRows
private theorem box19941_25_gram140_run0_eq : (box19941_25_gram139_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051)) = box19941_25_gram140_run0 := by decide +kernel

private theorem box19941_25_gram140_run : box19941_25_gram139_left.bind (run row19941Orientation.signs 4 0x42b5a1b4b251b051) = box19941_25_gram140_run0 :=
  box19941_25_gram140_run0_eq

private def box19941_25_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram140_run0 0 0 3 11 (-129203739988457) false).map Grid.toRows)
private def box19941_25_gram140_left : Option (Grid 12) := box19941_25_gram140_leftRows.map Grid.ofRows
private theorem box19941_25_gram140_left_eq : splitChild? row19941Orientation.signs box19941_25_gram140_run0 0 0 3 11 (-129203739988457) false = box19941_25_gram140_left := by decide +kernel

private def box19941_25_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram140_run0 0 0 3 11 (-129203739988457) true).map Grid.toRows)
private def box19941_25_gram140_right : Option (Grid 12) := box19941_25_gram140_rightRows.map Grid.ofRows
private theorem box19941_25_gram140_right_eq : splitChild? row19941Orientation.signs box19941_25_gram140_run0 0 0 3 11 (-129203739988457) true = box19941_25_gram140_right := by decide +kernel

private def box19941_25_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram140_left.bind (run row19941Orientation.signs 8 0x71b4b7a1b7a474b1b7a474b174bab731))).map Grid.toRows)
private def box19941_25_gram141_run0 : Option (Grid 12) := box19941_25_gram141_run0Rows.map Grid.ofRows
private theorem box19941_25_gram141_run0_eq : (box19941_25_gram140_left.bind (run row19941Orientation.signs 8 0x71b4b7a1b7a474b1b7a474b174bab731)) = box19941_25_gram141_run0 := by decide +kernel

private theorem box19941_25_gram141_run : box19941_25_gram140_left.bind (run row19941Orientation.signs 8 0x71b4b7a1b7a474b1b7a474b174bab731) = box19941_25_gram141_run0 :=
  box19941_25_gram141_run0_eq

private def box19941_25_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram141_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram141_left : Option (Grid 12) := box19941_25_gram141_leftRows.map Grid.ofRows
private theorem box19941_25_gram141_left_eq : splitChild? row19941Orientation.signs box19941_25_gram141_run0 0 0 1 11 (38475957199675) false = box19941_25_gram141_left := by decide +kernel

private def box19941_25_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram141_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram141_right : Option (Grid 12) := box19941_25_gram141_rightRows.map Grid.ofRows
private theorem box19941_25_gram141_right_eq : splitChild? row19941Orientation.signs box19941_25_gram141_run0 0 0 1 11 (38475957199675) true = box19941_25_gram141_right := by decide +kernel

private def box19941_25_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram141_left.bind (run row19941Orientation.signs 5 0xb47174bab7a474b1b731))).map Grid.toRows)
private def box19941_25_gram142_run0 : Option (Grid 12) := box19941_25_gram142_run0Rows.map Grid.ofRows
private theorem box19941_25_gram142_run0_eq : (box19941_25_gram141_left.bind (run row19941Orientation.signs 5 0xb47174bab7a474b1b731)) = box19941_25_gram142_run0 := by decide +kernel

private theorem box19941_25_gram142_run : box19941_25_gram141_left.bind (run row19941Orientation.signs 5 0xb47174bab7a474b1b731) = box19941_25_gram142_run0 :=
  box19941_25_gram142_run0_eq

def box19941_25_gram142 : Tree 12 := .close 5 0xb47174bab7a474b1b731
private theorem box19941_25_gram142_checked : box19941_25_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram142_run (by decide +kernel)

private def box19941_25_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram141_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731))).map Grid.toRows)
private def box19941_25_gram143_run0 : Option (Grid 12) := box19941_25_gram143_run0Rows.map Grid.ofRows
private theorem box19941_25_gram143_run0_eq : (box19941_25_gram141_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731)) = box19941_25_gram143_run0 := by decide +kernel

private theorem box19941_25_gram143_run : box19941_25_gram141_right.bind (run row19941Orientation.signs 6 0xb1a7a1b471b3b173b7a1b731) = box19941_25_gram143_run0 :=
  box19941_25_gram143_run0_eq

def box19941_25_gram143 : Tree 12 := .close 6 0xb1a7a1b471b3b173b7a1b731
private theorem box19941_25_gram143_checked : box19941_25_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram143_run (by decide +kernel)

def box19941_25_gram141 : Tree 12 := .split 8 0x71b4b7a1b7a474b1b7a474b174bab731 1 11 (38475957199675) box19941_25_gram142 box19941_25_gram143
private theorem box19941_25_gram141_checked : box19941_25_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram140_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram141_run box19941_25_gram141_left_eq box19941_25_gram141_right_eq box19941_25_gram142_checked box19941_25_gram143_checked

private def box19941_25_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram140_right.bind (run row19941Orientation.signs 5 0x438181b384b081b0b031))).map Grid.toRows)
private def box19941_25_gram144_run0 : Option (Grid 12) := box19941_25_gram144_run0Rows.map Grid.ofRows
private theorem box19941_25_gram144_run0_eq : (box19941_25_gram140_right.bind (run row19941Orientation.signs 5 0x438181b384b081b0b031)) = box19941_25_gram144_run0 := by decide +kernel

private theorem box19941_25_gram144_run : box19941_25_gram140_right.bind (run row19941Orientation.signs 5 0x438181b384b081b0b031) = box19941_25_gram144_run0 :=
  box19941_25_gram144_run0_eq

private def box19941_25_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram144_run0 0 0 1 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram144_left : Option (Grid 12) := box19941_25_gram144_leftRows.map Grid.ofRows
private theorem box19941_25_gram144_left_eq : splitChild? row19941Orientation.signs box19941_25_gram144_run0 0 0 1 11 (38475957199675) false = box19941_25_gram144_left := by decide +kernel

private def box19941_25_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram144_run0 0 0 1 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram144_right : Option (Grid 12) := box19941_25_gram144_rightRows.map Grid.ofRows
private theorem box19941_25_gram144_right_eq : splitChild? row19941Orientation.signs box19941_25_gram144_run0 0 0 1 11 (38475957199675) true = box19941_25_gram144_right := by decide +kernel

private def box19941_25_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram144_left.bind (run row19941Orientation.signs 12 0xb671657161b071b3b65285b1b7a1b671a1b481b3b731b031))).map Grid.toRows)
private def box19941_25_gram145_run0 : Option (Grid 12) := box19941_25_gram145_run0Rows.map Grid.ofRows
private theorem box19941_25_gram145_run0_eq : (box19941_25_gram144_left.bind (run row19941Orientation.signs 12 0xb671657161b071b3b65285b1b7a1b671a1b481b3b731b031)) = box19941_25_gram145_run0 := by decide +kernel

private theorem box19941_25_gram145_run : box19941_25_gram144_left.bind (run row19941Orientation.signs 12 0xb671657161b071b3b65285b1b7a1b671a1b481b3b731b031) = box19941_25_gram145_run0 :=
  box19941_25_gram145_run0_eq

private def box19941_25_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram145_run0 0 0 4 11 (83839848594065) false).map Grid.toRows)
private def box19941_25_gram145_left : Option (Grid 12) := box19941_25_gram145_leftRows.map Grid.ofRows
private theorem box19941_25_gram145_left_eq : splitChild? row19941Orientation.signs box19941_25_gram145_run0 0 0 4 11 (83839848594065) false = box19941_25_gram145_left := by decide +kernel

private def box19941_25_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram145_run0 0 0 4 11 (83839848594065) true).map Grid.toRows)
private def box19941_25_gram145_right : Option (Grid 12) := box19941_25_gram145_rightRows.map Grid.ofRows
private theorem box19941_25_gram145_right_eq : splitChild? row19941Orientation.signs box19941_25_gram145_run0 0 0 4 11 (83839848594065) true = box19941_25_gram145_right := by decide +kernel

private def box19941_25_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram145_left.bind (run row19941Orientation.signs 32 0xb675637561756152653260b163756532b67163756175615265326375653263756052653242b1504175ba6375653240b1b7a175ba71b3b0732130632060526532a5b170b1b7a150413240a1b450b4425354b143b140b1))).map Grid.toRows)
private def box19941_25_gram146_run0 : Option (Grid 12) := box19941_25_gram146_run0Rows.map Grid.ofRows
private theorem box19941_25_gram146_run0_eq : (box19941_25_gram145_left.bind (run row19941Orientation.signs 32 0xb675637561756152653260b163756532b67163756175615265326375653263756052653242b1504175ba6375653240b1b7a175ba71b3b0732130632060526532a5b170b1b7a150413240a1b450b4425354b143b140b1)) = box19941_25_gram146_run0 := by decide +kernel

private def box19941_25_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram146_run0.bind (run row19941Orientation.signs 11 0xb675637561756152653260b163756532b67163756175))).map Grid.toRows)
private def box19941_25_gram146_run32 : Option (Grid 12) := box19941_25_gram146_run32Rows.map Grid.ofRows
private theorem box19941_25_gram146_run32_eq : (box19941_25_gram146_run0.bind (run row19941Orientation.signs 11 0xb675637561756152653260b163756532b67163756175)) = box19941_25_gram146_run32 := by decide +kernel

private theorem box19941_25_gram146_run : box19941_25_gram145_left.bind (run row19941Orientation.signs 43 0xb675637561756152653260b163756532b67163756175615265326375653263756052653242b1504175ba6375653240b1b7a175ba71b3b0732130632060526532a5b170b1b7a150413240a1b450b4425354b143b140b1) = box19941_25_gram146_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xb675637561756152653260b163756532b67163756175615265326375653263756052653242b1504175ba6375653240b1b7a175ba71b3b0732130632060526532a5b170b1b7a150413240a1b450b4425354b143b140b1 box19941_25_gram146_run0_eq (box19941_25_gram146_run32_eq)

private def box19941_25_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram146_run32 0 0 3 11 (-123533253564158) false).map Grid.toRows)
private def box19941_25_gram146_left : Option (Grid 12) := box19941_25_gram146_leftRows.map Grid.ofRows
private theorem box19941_25_gram146_left_eq : splitChild? row19941Orientation.signs box19941_25_gram146_run32 0 0 3 11 (-123533253564158) false = box19941_25_gram146_left := by decide +kernel

private def box19941_25_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram146_run32 0 0 3 11 (-123533253564158) true).map Grid.toRows)
private def box19941_25_gram146_right : Option (Grid 12) := box19941_25_gram146_rightRows.map Grid.ofRows
private theorem box19941_25_gram146_right_eq : splitChild? row19941Orientation.signs box19941_25_gram146_run32 0 0 3 11 (-123533253564158) true = box19941_25_gram146_right := by decide +kernel

private def box19941_25_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram146_left.bind (run row19941Orientation.signs 28 0x8576869487b3653263b1b7a161b0b6403240643075ba649886756375869487b384b371b3b0734253653243b160b140b1b671b731b0316430))).map Grid.toRows)
private def box19941_25_gram147_run0 : Option (Grid 12) := box19941_25_gram147_run0Rows.map Grid.ofRows
private theorem box19941_25_gram147_run0_eq : (box19941_25_gram146_left.bind (run row19941Orientation.signs 28 0x8576869487b3653263b1b7a161b0b6403240643075ba649886756375869487b384b371b3b0734253653243b160b140b1b671b731b0316430)) = box19941_25_gram147_run0 := by decide +kernel

private theorem box19941_25_gram147_run : box19941_25_gram146_left.bind (run row19941Orientation.signs 28 0x8576869487b3653263b1b7a161b0b6403240643075ba649886756375869487b384b371b3b0734253653243b160b140b1b671b731b0316430) = box19941_25_gram147_run0 :=
  box19941_25_gram147_run0_eq

def box19941_25_gram147 : Tree 12 := .close 28 0x8576869487b3653263b1b7a161b0b6403240643075ba649886756375869487b384b371b3b0734253653243b160b140b1b671b731b0316430
private theorem box19941_25_gram147_checked : box19941_25_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram146_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram147_run (by decide +kernel)

private def box19941_25_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram146_right.bind (run row19941Orientation.signs 32 0x643063b8649860988496907686756375869490849764904360436052653285b174b19781b67150419031803161b0b640324064306498867586949384918487b384b381b371b343b160b140b1b671b0316430))).map Grid.toRows)
private def box19941_25_gram148_run0 : Option (Grid 12) := box19941_25_gram148_run0Rows.map Grid.ofRows
private theorem box19941_25_gram148_run0_eq : (box19941_25_gram146_right.bind (run row19941Orientation.signs 32 0x643063b8649860988496907686756375869490849764904360436052653285b174b19781b67150419031803161b0b640324064306498867586949384918487b384b381b371b343b160b140b1b671b0316430)) = box19941_25_gram148_run0 := by decide +kernel

private def box19941_25_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram148_run0.bind (run row19941Orientation.signs 9 0x643063b86498609884969076867563758694))).map Grid.toRows)
private def box19941_25_gram148_run32 : Option (Grid 12) := box19941_25_gram148_run32Rows.map Grid.ofRows
private theorem box19941_25_gram148_run32_eq : (box19941_25_gram148_run0.bind (run row19941Orientation.signs 9 0x643063b86498609884969076867563758694)) = box19941_25_gram148_run32 := by decide +kernel

private theorem box19941_25_gram148_run : box19941_25_gram146_right.bind (run row19941Orientation.signs 41 0x643063b8649860988496907686756375869490849764904360436052653285b174b19781b67150419031803161b0b640324064306498867586949384918487b384b381b371b343b160b140b1b671b0316430) = box19941_25_gram148_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x643063b8649860988496907686756375869490849764904360436052653285b174b19781b67150419031803161b0b640324064306498867586949384918487b384b381b371b343b160b140b1b671b0316430 box19941_25_gram148_run0_eq (box19941_25_gram148_run32_eq)

def box19941_25_gram148 : Tree 12 := .close 41 0x643063b8649860988496907686756375869490849764904360436052653285b174b19781b67150419031803161b0b640324064306498867586949384918487b384b381b371b343b160b140b1b671b0316430
private theorem box19941_25_gram148_checked : box19941_25_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram148_run (by decide +kernel)

def box19941_25_gram146 : Tree 12 := .split 43 0xb675637561756152653260b163756532b67163756175615265326375653263756052653242b1504175ba6375653240b1b7a175ba71b3b0732130632060526532a5b170b1b7a150413240a1b450b4425354b143b140b1 3 11 (-123533253564158) box19941_25_gram147 box19941_25_gram148
private theorem box19941_25_gram146_checked : box19941_25_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram145_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram146_run box19941_25_gram146_left_eq box19941_25_gram146_right_eq box19941_25_gram147_checked box19941_25_gram148_checked

private def box19941_25_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram145_right.bind (run row19941Orientation.signs 32 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b160b140b1b7a1b6715071703161b0324075ba617575b4b67471b3b0734253605265326032a5b174b170b1b7a1504164b0324074baa1b484b3425354b143b140b1))).map Grid.toRows)
private def box19941_25_gram149_run0 : Option (Grid 12) := box19941_25_gram149_run0Rows.map Grid.ofRows
private theorem box19941_25_gram149_run0_eq : (box19941_25_gram145_right.bind (run row19941Orientation.signs 32 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b160b140b1b7a1b6715071703161b0324075ba617575b4b67471b3b0734253605265326032a5b174b170b1b7a1504164b0324074baa1b484b3425354b143b140b1)) = box19941_25_gram149_run0 := by decide +kernel

private def box19941_25_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram149_run0.bind (run row19941Orientation.signs 32 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b1))).map Grid.toRows)
private def box19941_25_gram149_run32 : Option (Grid 12) := box19941_25_gram149_run32Rows.map Grid.ofRows
private theorem box19941_25_gram149_run32_eq : (box19941_25_gram149_run0.bind (run row19941Orientation.signs 32 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b1)) = box19941_25_gram149_run32 := by decide +kernel

private def box19941_25_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram149_run32.bind (run row19941Orientation.signs 26 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b7))).map Grid.toRows)
private def box19941_25_gram149_run64 : Option (Grid 12) := box19941_25_gram149_run64Rows.map Grid.ofRows
private theorem box19941_25_gram149_run64_eq : (box19941_25_gram149_run32.bind (run row19941Orientation.signs 26 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b7)) = box19941_25_gram149_run64 := by decide +kernel

private theorem box19941_25_gram149_run : box19941_25_gram145_right.bind (run row19941Orientation.signs 90 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b160b140b1b7a1b6715071703161b0324075ba617575b4b67471b3b0734253605265326032a5b174b170b1b7a1504164b0324074baa1b484b3425354b143b140b1) = box19941_25_gram149_run64 :=
  run_from_eq row19941Orientation.signs 32 58 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b160b140b1b7a1b6715071703161b0324075ba617575b4b67471b3b0734253605265326032a5b174b170b1b7a1504164b0324074baa1b484b3425354b143b140b1 box19941_25_gram149_run0_eq (run_from_eq row19941Orientation.signs 32 26 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b1 box19941_25_gram149_run32_eq (box19941_25_gram149_run64_eq))

def box19941_25_gram149 : Tree 12 := .close 90 0x95639543536265325371954175316340324075ba93b864988496427686758694b9749764536260526532b94150416430649885b784b78675637586946052653274b172b140b1b7a15041753121b032406430b21075ba85b784b7637587b371b3b073725342532153914353626052653274b163b160b140b1b7a1b6715071703161b0324075ba617575b4b67471b3b0734253605265326032a5b174b170b1b7a1504164b0324074baa1b484b3425354b143b140b1
private theorem box19941_25_gram149_checked : box19941_25_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram145_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram149_run (by decide +kernel)

def box19941_25_gram145 : Tree 12 := .split 12 0xb671657161b071b3b65285b1b7a1b671a1b481b3b731b031 4 11 (83839848594065) box19941_25_gram146 box19941_25_gram149
private theorem box19941_25_gram145_checked : box19941_25_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram144_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram145_run box19941_25_gram145_left_eq box19941_25_gram145_right_eq box19941_25_gram146_checked box19941_25_gram149_checked

private def box19941_25_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram144_right.bind (run row19941Orientation.signs 32 0x64306498849784968675637597658694957497646052653275b174b160b1643085b7b6756375617575b4b67487b371b36052653274b1b7a1b671635184b061b0b7a484b36052653274b150b1b6716571435161b074ba71baa1b450b495a4b652a5b154b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_25_gram150_run0 : Option (Grid 12) := box19941_25_gram150_run0Rows.map Grid.ofRows
private theorem box19941_25_gram150_run0_eq : (box19941_25_gram144_right.bind (run row19941Orientation.signs 32 0x64306498849784968675637597658694957497646052653275b174b160b1643085b7b6756375617575b4b67487b371b36052653274b1b7a1b671635184b061b0b7a484b36052653274b150b1b6716571435161b074ba71baa1b450b495a4b652a5b154b143b140b1b671b051b731b031)) = box19941_25_gram150_run0 := by decide +kernel

private def box19941_25_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram150_run0.bind (run row19941Orientation.signs 24 0x64306498849784968675637597658694957497646052653275b174b160b1643085b7b6756375617575b4b67487b371b3))).map Grid.toRows)
private def box19941_25_gram150_run32 : Option (Grid 12) := box19941_25_gram150_run32Rows.map Grid.ofRows
private theorem box19941_25_gram150_run32_eq : (box19941_25_gram150_run0.bind (run row19941Orientation.signs 24 0x64306498849784968675637597658694957497646052653275b174b160b1643085b7b6756375617575b4b67487b371b3)) = box19941_25_gram150_run32 := by decide +kernel

private theorem box19941_25_gram150_run : box19941_25_gram144_right.bind (run row19941Orientation.signs 56 0x64306498849784968675637597658694957497646052653275b174b160b1643085b7b6756375617575b4b67487b371b36052653274b1b7a1b671635184b061b0b7a484b36052653274b150b1b6716571435161b074ba71baa1b450b495a4b652a5b154b143b140b1b671b051b731b031) = box19941_25_gram150_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x64306498849784968675637597658694957497646052653275b174b160b1643085b7b6756375617575b4b67487b371b36052653274b1b7a1b671635184b061b0b7a484b36052653274b150b1b6716571435161b074ba71baa1b450b495a4b652a5b154b143b140b1b671b051b731b031 box19941_25_gram150_run0_eq (box19941_25_gram150_run32_eq)

def box19941_25_gram150 : Tree 12 := .close 56 0x64306498849784968675637597658694957497646052653275b174b160b1643085b7b6756375617575b4b67487b371b36052653274b1b7a1b671635184b061b0b7a484b36052653274b150b1b6716571435161b074ba71baa1b450b495a4b652a5b154b143b140b1b671b051b731b031
private theorem box19941_25_gram150_checked : box19941_25_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram144_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram150_run (by decide +kernel)

def box19941_25_gram144 : Tree 12 := .split 5 0x438181b384b081b0b031 1 11 (38475957199675) box19941_25_gram145 box19941_25_gram150
private theorem box19941_25_gram144_checked : box19941_25_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram140_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram144_run box19941_25_gram144_left_eq box19941_25_gram144_right_eq box19941_25_gram145_checked box19941_25_gram150_checked

def box19941_25_gram140 : Tree 12 := .split 4 0x42b5a1b4b251b051 3 11 (-129203739988457) box19941_25_gram141 box19941_25_gram144
private theorem box19941_25_gram140_checked : box19941_25_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram139_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram140_run box19941_25_gram140_left_eq box19941_25_gram140_right_eq box19941_25_gram141_checked box19941_25_gram144_checked

private def box19941_25_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram139_right.bind (run row19941Orientation.signs 5 0x74b174ba71baa1b4b731))).map Grid.toRows)
private def box19941_25_gram151_run0 : Option (Grid 12) := box19941_25_gram151_run0Rows.map Grid.ofRows
private theorem box19941_25_gram151_run0_eq : (box19941_25_gram139_right.bind (run row19941Orientation.signs 5 0x74b174ba71baa1b4b731)) = box19941_25_gram151_run0 := by decide +kernel

private theorem box19941_25_gram151_run : box19941_25_gram139_right.bind (run row19941Orientation.signs 5 0x74b174ba71baa1b4b731) = box19941_25_gram151_run0 :=
  box19941_25_gram151_run0_eq

private def box19941_25_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram151_run0 0 0 3 11 (-129203739988457) false).map Grid.toRows)
private def box19941_25_gram151_left : Option (Grid 12) := box19941_25_gram151_leftRows.map Grid.ofRows
private theorem box19941_25_gram151_left_eq : splitChild? row19941Orientation.signs box19941_25_gram151_run0 0 0 3 11 (-129203739988457) false = box19941_25_gram151_left := by decide +kernel

private def box19941_25_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram151_run0 0 0 3 11 (-129203739988457) true).map Grid.toRows)
private def box19941_25_gram151_right : Option (Grid 12) := box19941_25_gram151_rightRows.map Grid.ofRows
private theorem box19941_25_gram151_right_eq : splitChild? row19941Orientation.signs box19941_25_gram151_run0 0 0 3 11 (-129203739988457) true = box19941_25_gram151_right := by decide +kernel

private def box19941_25_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram151_left.bind (run row19941Orientation.signs 10 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_25_gram152_run0 : Option (Grid 12) := box19941_25_gram152_run0Rows.map Grid.ofRows
private theorem box19941_25_gram152_run0_eq : (box19941_25_gram151_left.bind (run row19941Orientation.signs 10 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab731)) = box19941_25_gram152_run0 := by decide +kernel

private theorem box19941_25_gram152_run : box19941_25_gram151_left.bind (run row19941Orientation.signs 10 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab731) = box19941_25_gram152_run0 :=
  box19941_25_gram152_run0_eq

def box19941_25_gram152 : Tree 12 := .close 10 0x71baa1b7b1a7b7a474b1b7a1b74174ba71bab731
private theorem box19941_25_gram152_checked : box19941_25_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram152_run (by decide +kernel)

private theorem box19941_25_gram153_run : box19941_25_gram151_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram151_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram151_right

private def box19941_25_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram151_right 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram153_left : Option (Grid 12) := box19941_25_gram153_leftRows.map Grid.ofRows
private theorem box19941_25_gram153_left_eq : splitChild? row19941Orientation.signs box19941_25_gram151_right 0 0 1 11 (61157902896870) false = box19941_25_gram153_left := by decide +kernel

private def box19941_25_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram151_right 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram153_right : Option (Grid 12) := box19941_25_gram153_rightRows.map Grid.ofRows
private theorem box19941_25_gram153_right_eq : splitChild? row19941Orientation.signs box19941_25_gram151_right 0 0 1 11 (61157902896870) true = box19941_25_gram153_right := by decide +kernel

private def box19941_25_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram153_left.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71baa1b474b1b741))).map Grid.toRows)
private def box19941_25_gram154_run0 : Option (Grid 12) := box19941_25_gram154_run0Rows.map Grid.ofRows
private theorem box19941_25_gram154_run0_eq : (box19941_25_gram153_left.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71baa1b474b1b741)) = box19941_25_gram154_run0 := by decide +kernel

private theorem box19941_25_gram154_run : box19941_25_gram153_left.bind (run row19941Orientation.signs 8 0xb7a1b741b73174ba71baa1b474b1b741) = box19941_25_gram154_run0 :=
  box19941_25_gram154_run0_eq

def box19941_25_gram154 : Tree 12 := .close 8 0xb7a1b741b73174ba71baa1b474b1b741
private theorem box19941_25_gram154_checked : box19941_25_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram153_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram154_run (by decide +kernel)

private def box19941_25_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram153_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_25_gram155_run0 : Option (Grid 12) := box19941_25_gram155_run0Rows.map Grid.ofRows
private theorem box19941_25_gram155_run0_eq : (box19941_25_gram153_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71bab731)) = box19941_25_gram155_run0 := by decide +kernel

private theorem box19941_25_gram155_run : box19941_25_gram153_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71bab731) = box19941_25_gram155_run0 :=
  box19941_25_gram155_run0_eq

def box19941_25_gram155 : Tree 12 := .close 8 0xb1a7b7a474b1b7a1b74174ba71bab731
private theorem box19941_25_gram155_checked : box19941_25_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram153_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram155_run (by decide +kernel)

def box19941_25_gram153 : Tree 12 := .split 0 0x0 1 11 (61157902896870) box19941_25_gram154 box19941_25_gram155
private theorem box19941_25_gram153_checked : box19941_25_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram151_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram153_run box19941_25_gram153_left_eq box19941_25_gram153_right_eq box19941_25_gram154_checked box19941_25_gram155_checked

def box19941_25_gram151 : Tree 12 := .split 5 0x74b174ba71baa1b4b731 3 11 (-129203739988457) box19941_25_gram152 box19941_25_gram153
private theorem box19941_25_gram151_checked : box19941_25_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram151_run box19941_25_gram151_left_eq box19941_25_gram151_right_eq box19941_25_gram152_checked box19941_25_gram153_checked

def box19941_25_gram139 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram140 box19941_25_gram151
private theorem box19941_25_gram139_checked : box19941_25_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram138_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram139_run box19941_25_gram139_left_eq box19941_25_gram139_right_eq box19941_25_gram140_checked box19941_25_gram151_checked

private theorem box19941_25_gram156_run : box19941_25_gram138_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram138_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram138_right

private def box19941_25_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram138_right 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram156_left : Option (Grid 12) := box19941_25_gram156_leftRows.map Grid.ofRows
private theorem box19941_25_gram156_left_eq : splitChild? row19941Orientation.signs box19941_25_gram138_right 0 0 1 11 (49816930048273) false = box19941_25_gram156_left := by decide +kernel

private def box19941_25_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram138_right 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram156_right : Option (Grid 12) := box19941_25_gram156_rightRows.map Grid.ofRows
private theorem box19941_25_gram156_right_eq : splitChild? row19941Orientation.signs box19941_25_gram138_right 0 0 1 11 (49816930048273) true = box19941_25_gram156_right := by decide +kernel

private def box19941_25_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram156_left.bind (run row19941Orientation.signs 12 0x657143b771b3753274b172b170b1b7a1a1b4b652b052b251))).map Grid.toRows)
private def box19941_25_gram157_run0 : Option (Grid 12) := box19941_25_gram157_run0Rows.map Grid.ofRows
private theorem box19941_25_gram157_run0_eq : (box19941_25_gram156_left.bind (run row19941Orientation.signs 12 0x657143b771b3753274b172b170b1b7a1a1b4b652b052b251)) = box19941_25_gram157_run0 := by decide +kernel

private theorem box19941_25_gram157_run : box19941_25_gram156_left.bind (run row19941Orientation.signs 12 0x657143b771b3753274b172b170b1b7a1a1b4b652b052b251) = box19941_25_gram157_run0 :=
  box19941_25_gram157_run0_eq

private def box19941_25_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram157_run0 0 0 3 11 (-129203739988457) false).map Grid.toRows)
private def box19941_25_gram157_left : Option (Grid 12) := box19941_25_gram157_leftRows.map Grid.ofRows
private theorem box19941_25_gram157_left_eq : splitChild? row19941Orientation.signs box19941_25_gram157_run0 0 0 3 11 (-129203739988457) false = box19941_25_gram157_left := by decide +kernel

private def box19941_25_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram157_run0 0 0 3 11 (-129203739988457) true).map Grid.toRows)
private def box19941_25_gram157_right : Option (Grid 12) := box19941_25_gram157_rightRows.map Grid.ofRows
private theorem box19941_25_gram157_right_eq : splitChild? row19941Orientation.signs box19941_25_gram157_run0 0 0 3 11 (-129203739988457) true = box19941_25_gram157_right := by decide +kernel

private def box19941_25_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram157_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731))).map Grid.toRows)
private def box19941_25_gram158_run0 : Option (Grid 12) := box19941_25_gram158_run0Rows.map Grid.ofRows
private theorem box19941_25_gram158_run0_eq : (box19941_25_gram157_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731)) = box19941_25_gram158_run0 := by decide +kernel

private theorem box19941_25_gram158_run : box19941_25_gram157_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b173b731) = box19941_25_gram158_run0 :=
  box19941_25_gram158_run0_eq

def box19941_25_gram158 : Tree 12 := .close 5 0xb1a7a1b471b3b173b731
private theorem box19941_25_gram158_checked : box19941_25_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram158_run (by decide +kernel)

private def box19941_25_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram157_right.bind (run row19941Orientation.signs 32 0x74ba637575b4a1b471b3b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b0736052b7a1b6715071b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b67174ba617571b3b7a1b731b0317031))).map Grid.toRows)
private def box19941_25_gram159_run0 : Option (Grid 12) := box19941_25_gram159_run0Rows.map Grid.ofRows
private theorem box19941_25_gram159_run0_eq : (box19941_25_gram157_right.bind (run row19941Orientation.signs 32 0x74ba637575b4a1b471b3b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b0736052b7a1b6715071b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b67174ba617571b3b7a1b731b0317031)) = box19941_25_gram159_run0 := by decide +kernel

private def box19941_25_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram159_run0.bind (run row19941Orientation.signs 21 0x74ba637575b4a1b471b3b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b671))).map Grid.toRows)
private def box19941_25_gram159_run32 : Option (Grid 12) := box19941_25_gram159_run32Rows.map Grid.ofRows
private theorem box19941_25_gram159_run32_eq : (box19941_25_gram159_run0.bind (run row19941Orientation.signs 21 0x74ba637575b4a1b471b3b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b671)) = box19941_25_gram159_run32 := by decide +kernel

private theorem box19941_25_gram159_run : box19941_25_gram157_right.bind (run row19941Orientation.signs 53 0x74ba637575b4a1b471b3b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b0736052b7a1b6715071b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b67174ba617571b3b7a1b731b0317031) = box19941_25_gram159_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x74ba637575b4a1b471b3b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b0736052b7a1b6715071b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b67174ba617571b3b7a1b731b0317031 box19941_25_gram159_run0_eq (box19941_25_gram159_run32_eq)

private def box19941_25_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram159_run32 0 0 4 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram159_left : Option (Grid 12) := box19941_25_gram159_leftRows.map Grid.ofRows
private theorem box19941_25_gram159_left_eq : splitChild? row19941Orientation.signs box19941_25_gram159_run32 0 0 4 11 (106521794291261) false = box19941_25_gram159_left := by decide +kernel

private def box19941_25_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram159_run32 0 0 4 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram159_right : Option (Grid 12) := box19941_25_gram159_rightRows.map Grid.ofRows
private theorem box19941_25_gram159_right_eq : splitChild? row19941Orientation.signs box19941_25_gram159_run32 0 0 4 11 (106521794291261) true = box19941_25_gram159_right := by decide +kernel

private def box19941_25_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram159_left.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a57153715071b731b031703174ba85b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b731703174ba54b7637575b4a1b4b7a471b3b173653274b154b1b7a1b731))).map Grid.toRows)
private def box19941_25_gram160_run0 : Option (Grid 12) := box19941_25_gram160_run0Rows.map Grid.ofRows
private theorem box19941_25_gram160_run0_eq : (box19941_25_gram159_left.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a57153715071b731b031703174ba85b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b731703174ba54b7637575b4a1b4b7a471b3b173653274b154b1b7a1b731)) = box19941_25_gram160_run0 := by decide +kernel

private def box19941_25_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram160_run0.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a5715371))).map Grid.toRows)
private def box19941_25_gram160_run32 : Option (Grid 12) := box19941_25_gram160_run32Rows.map Grid.ofRows
private theorem box19941_25_gram160_run32_eq : (box19941_25_gram160_run0.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a5715371)) = box19941_25_gram160_run32 := by decide +kernel

private def box19941_25_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram160_run32.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b031))).map Grid.toRows)
private def box19941_25_gram160_run64 : Option (Grid 12) := box19941_25_gram160_run64Rows.map Grid.ofRows
private theorem box19941_25_gram160_run64_eq : (box19941_25_gram160_run32.bind (run row19941Orientation.signs 32 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b031)) = box19941_25_gram160_run64 := by decide +kernel

private def box19941_25_gram160_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram160_run64.bind (run row19941Orientation.signs 2 0x96539543))).map Grid.toRows)
private def box19941_25_gram160_run96 : Option (Grid 12) := box19941_25_gram160_run96Rows.map Grid.ofRows
private theorem box19941_25_gram160_run96_eq : (box19941_25_gram160_run64.bind (run row19941Orientation.signs 2 0x96539543)) = box19941_25_gram160_run96 := by decide +kernel

private theorem box19941_25_gram160_run : box19941_25_gram159_left.bind (run row19941Orientation.signs 98 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a57153715071b731b031703174ba85b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b731703174ba54b7637575b4a1b4b7a471b3b173653274b154b1b7a1b731) = box19941_25_gram160_run96 :=
  run_from_eq row19941Orientation.signs 32 66 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a57153715071b731b031703174ba85b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b731703174ba54b7637575b4a1b4b7a471b3b173653274b154b1b7a1b731 box19941_25_gram160_run0_eq (run_from_eq row19941Orientation.signs 32 34 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a5715371 box19941_25_gram160_run32_eq (run_from_eq row19941Orientation.signs 32 2 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b031 box19941_25_gram160_run64_eq (box19941_25_gram160_run96_eq)))

def box19941_25_gram160 : Tree 12 := .close 98 0x965395435362653253716340324075ba93b8649884b795864276867575b48694b9749574976487b371b3425360526532a5b174b154b143b172b140b1b7a15071b731b03121b06430b2107210321075ba74ba6498a5b785b784b7a1b78675637575b4a1b487b371b3b173b0737253215360526532a5b174b154b143b140b1b7a1a57153715071b731b031703174ba85b7637575b4a1b487b371b3b173b0736532a5b174b1b7a1b731703174ba54b7637575b4a1b4b7a471b3b173653274b154b1b7a1b731
private theorem box19941_25_gram160_checked : box19941_25_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram160_run (by decide +kernel)

private def box19941_25_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram159_right.bind (run row19941Orientation.signs 3 0xb173b74174ba))).map Grid.toRows)
private def box19941_25_gram161_run0 : Option (Grid 12) := box19941_25_gram161_run0Rows.map Grid.ofRows
private theorem box19941_25_gram161_run0_eq : (box19941_25_gram159_right.bind (run row19941Orientation.signs 3 0xb173b74174ba)) = box19941_25_gram161_run0 := by decide +kernel

private theorem box19941_25_gram161_run : box19941_25_gram159_right.bind (run row19941Orientation.signs 3 0xb173b74174ba) = box19941_25_gram161_run0 :=
  box19941_25_gram161_run0_eq

def box19941_25_gram161 : Tree 12 := .close 3 0xb173b74174ba
private theorem box19941_25_gram161_checked : box19941_25_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram161_run (by decide +kernel)

def box19941_25_gram159 : Tree 12 := .split 53 0x74ba637575b4a1b471b3b173653274b1b7a1b731637575b4a1b471b3b173653274b154b163b1b7a1b67161b074ba617575b4a1b471b3b173b0736052b7a1b6715071b731b03161b0617575b4a1b471b3b173b07374b154b1b7a1b67174ba617571b3b7a1b731b0317031 4 11 (106521794291261) box19941_25_gram160 box19941_25_gram161
private theorem box19941_25_gram159_checked : box19941_25_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram157_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram159_run box19941_25_gram159_left_eq box19941_25_gram159_right_eq box19941_25_gram160_checked box19941_25_gram161_checked

def box19941_25_gram157 : Tree 12 := .split 12 0x657143b771b3753274b172b170b1b7a1a1b4b652b052b251 3 11 (-129203739988457) box19941_25_gram158 box19941_25_gram159
private theorem box19941_25_gram157_checked : box19941_25_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram156_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram157_run box19941_25_gram157_left_eq box19941_25_gram157_right_eq box19941_25_gram158_checked box19941_25_gram159_checked

private def box19941_25_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram156_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731))).map Grid.toRows)
private def box19941_25_gram162_run0 : Option (Grid 12) := box19941_25_gram162_run0Rows.map Grid.ofRows
private theorem box19941_25_gram162_run0_eq : (box19941_25_gram156_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731)) = box19941_25_gram162_run0 := by decide +kernel

private theorem box19941_25_gram162_run : box19941_25_gram156_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174baa1b4b731) = box19941_25_gram162_run0 :=
  box19941_25_gram162_run0_eq

def box19941_25_gram162 : Tree 12 := .close 7 0xb7a474b1b7a1b74174baa1b4b731
private theorem box19941_25_gram162_checked : box19941_25_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram156_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram162_run (by decide +kernel)

def box19941_25_gram156 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram157 box19941_25_gram162
private theorem box19941_25_gram156_checked : box19941_25_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram138_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram156_run box19941_25_gram156_left_eq box19941_25_gram156_right_eq box19941_25_gram157_checked box19941_25_gram162_checked

def box19941_25_gram138 : Tree 12 := .split 0 0x0 4 11 (95180821442663) box19941_25_gram139 box19941_25_gram156
private theorem box19941_25_gram138_checked : box19941_25_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram138_run box19941_25_gram138_left_eq box19941_25_gram138_right_eq box19941_25_gram139_checked box19941_25_gram156_checked

def box19941_25_gram136 : Tree 12 := .split 1 0xa1b4 3 11 (-140544712837055) box19941_25_gram137 box19941_25_gram138
theorem box19941_25_gram136_checked : box19941_25_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram6_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram136_run box19941_25_gram136_left_eq box19941_25_gram136_right_eq box19941_25_gram137_checked box19941_25_gram138_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

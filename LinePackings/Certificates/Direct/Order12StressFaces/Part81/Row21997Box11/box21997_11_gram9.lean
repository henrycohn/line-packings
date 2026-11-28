module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Box11.Bounds

/-! # Gram checks for row 21997 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21997_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram8_left.bind (run row21997Orientation.signs 15 0xb253b4a021303210a097908321b5738591b380b3b253a3b153b1b051b031))).map Grid.toRows)
private def box21997_11_gram9_run0 : Option (Grid 12) := box21997_11_gram9_run0Rows.map Grid.ofRows
private theorem box21997_11_gram9_run0_eq : (box21997_11_gram8_left.bind (run row21997Orientation.signs 15 0xb253b4a021303210a097908321b5738591b380b3b253a3b153b1b051b031)) = box21997_11_gram9_run0 := by decide +kernel

private theorem box21997_11_gram9_run : box21997_11_gram8_left.bind (run row21997Orientation.signs 15 0xb253b4a021303210a097908321b5738591b380b3b253a3b153b1b051b031) = box21997_11_gram9_run0 :=
  box21997_11_gram9_run0_eq

private def box21997_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram9_run0 0 0 0 11 (19649298914399) false).map Grid.toRows)
private def box21997_11_gram9_left : Option (Grid 12) := box21997_11_gram9_leftRows.map Grid.ofRows
private theorem box21997_11_gram9_left_eq : splitChild? row21997Orientation.signs box21997_11_gram9_run0 0 0 0 11 (19649298914399) false = box21997_11_gram9_left := by decide +kernel

private def box21997_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_11_gram9_run0 0 0 0 11 (19649298914399) true).map Grid.toRows)
private def box21997_11_gram9_right : Option (Grid 12) := box21997_11_gram9_rightRows.map Grid.ofRows
private theorem box21997_11_gram9_right_eq : splitChild? row21997Orientation.signs box21997_11_gram9_run0 0 0 0 11 (19649298914399) true = box21997_11_gram9_right := by decide +kernel

private def box21997_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram9_left.bind (run row21997Orientation.signs 32 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b521b5b78597857385718595b385b392b390837083b25360b253b1a0b140b1a9b032b0b4a0b790b69081305310a0b390b380b360b2a3b150b1b031a3b0a1b0b690))).map Grid.toRows)
private def box21997_11_gram10_run0 : Option (Grid 12) := box21997_11_gram10_run0Rows.map Grid.ofRows
private theorem box21997_11_gram10_run0_eq : (box21997_11_gram9_left.bind (run row21997Orientation.signs 32 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b521b5b78597857385718595b385b392b390837083b25360b253b1a0b140b1a9b032b0b4a0b790b69081305310a0b390b380b360b2a3b150b1b031a3b0a1b0b690)) = box21997_11_gram10_run0 := by decide +kernel

private def box21997_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram10_run0.bind (run row21997Orientation.signs 32 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b5))).map Grid.toRows)
private def box21997_11_gram10_run32 : Option (Grid 12) := box21997_11_gram10_run32Rows.map Grid.ofRows
private theorem box21997_11_gram10_run32_eq : (box21997_11_gram10_run0.bind (run row21997Orientation.signs 32 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b5)) = box21997_11_gram10_run32 := by decide +kernel

private def box21997_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram10_run32.bind (run row21997Orientation.signs 27 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0))).map Grid.toRows)
private def box21997_11_gram10_run64 : Option (Grid 12) := box21997_11_gram10_run64Rows.map Grid.ofRows
private theorem box21997_11_gram10_run64_eq : (box21997_11_gram10_run32.bind (run row21997Orientation.signs 27 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0)) = box21997_11_gram10_run64 := by decide +kernel

private theorem box21997_11_gram10_run : box21997_11_gram9_left.bind (run row21997Orientation.signs 91 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b521b5b78597857385718595b385b392b390837083b25360b253b1a0b140b1a9b032b0b4a0b790b69081305310a0b390b380b360b2a3b150b1b031a3b0a1b0b690) = box21997_11_gram10_run64 :=
  run_from_eq row21997Orientation.signs 32 59 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b521b5b78597857385718595b385b392b390837083b25360b253b1a0b140b1a9b032b0b4a0b790b69081305310a0b390b380b360b2a3b150b1b031a3b0a1b0b690 box21997_11_gram10_run0_eq (run_from_eq row21997Orientation.signs 32 27 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b5 box21997_11_gram10_run32_eq (box21997_11_gram10_run64_eq))

def box21997_11_gram10 : Tree 12 := .close 91 0x942194b0b4a09160213092103210a09742962196409661a49264a164a06492b3b25361b26052654254b142b14091a9b0a6b094b0b4a0b690b490a19094602130321097b8a097429621b5a06492b3b25365b260b26592b73240b170919781a9b0a6b094b0b4a0b690719021309210321097b8a09791b521b5b78597857385718595b385b392b390837083b25360b253b1a0b140b1a9b032b0b4a0b790b69081305310a0b390b380b360b2a3b150b1b031a3b0a1b0b690
private theorem box21997_11_gram10_checked : box21997_11_gram10.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box21997_11_gram10_run (by decide +kernel)

private def box21997_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_11_gram9_right.bind (run row21997Orientation.signs 15 0xb64161b0b4a0b690b4909460a09790b360b2a0b140b1b251b03121b0b690))).map Grid.toRows)
private def box21997_11_gram11_run0 : Option (Grid 12) := box21997_11_gram11_run0Rows.map Grid.ofRows
private theorem box21997_11_gram11_run0_eq : (box21997_11_gram9_right.bind (run row21997Orientation.signs 15 0xb64161b0b4a0b690b4909460a09790b360b2a0b140b1b251b03121b0b690)) = box21997_11_gram11_run0 := by decide +kernel

private theorem box21997_11_gram11_run : box21997_11_gram9_right.bind (run row21997Orientation.signs 15 0xb64161b0b4a0b690b4909460a09790b360b2a0b140b1b251b03121b0b690) = box21997_11_gram11_run0 :=
  box21997_11_gram11_run0_eq

def box21997_11_gram11 : Tree 12 := .close 15 0xb64161b0b4a0b690b4909460a09790b360b2a0b140b1b251b03121b0b690
private theorem box21997_11_gram11_checked : box21997_11_gram11.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box21997_11_gram11_run (by decide +kernel)

def box21997_11_gram9 : Tree 12 := .split 15 0xb253b4a021303210a097908321b5738591b380b3b253a3b153b1b051b031 0 11 (19649298914399) box21997_11_gram10 box21997_11_gram11
theorem box21997_11_gram9_checked : box21997_11_gram9.checkToFrom row21997Orientation.signs (fun _ => false) box21997_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box21997_11_gram9_run box21997_11_gram9_left_eq box21997_11_gram9_right_eq box21997_11_gram10_checked box21997_11_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

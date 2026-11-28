module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box13.Bounds

/-! # Gram checks for row 30597 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram66_right.bind (run row30597Orientation.signs 7 0xb576b7616175b1a2b16271526152))).map Grid.toRows)
private def box30597_13_gram84_run0 : Option (Grid 12) := box30597_13_gram84_run0Rows.map Grid.ofRows
private theorem box30597_13_gram84_run0_eq : (box30597_13_gram66_right.bind (run row30597Orientation.signs 7 0xb576b7616175b1a2b16271526152)) = box30597_13_gram84_run0 := by decide +kernel

private theorem box30597_13_gram84_run : box30597_13_gram66_right.bind (run row30597Orientation.signs 7 0xb576b7616175b1a2b16271526152) = box30597_13_gram84_run0 :=
  box30597_13_gram84_run0_eq

private def box30597_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram84_run0 0 0 1 10 (192734975208881) false).map Grid.toRows)
private def box30597_13_gram84_left : Option (Grid 12) := box30597_13_gram84_leftRows.map Grid.ofRows
private theorem box30597_13_gram84_left_eq : splitChild? row30597Orientation.signs box30597_13_gram84_run0 0 0 1 10 (192734975208881) false = box30597_13_gram84_left := by decide +kernel

private def box30597_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram84_run0 0 0 1 10 (192734975208881) true).map Grid.toRows)
private def box30597_13_gram84_right : Option (Grid 12) := box30597_13_gram84_rightRows.map Grid.ofRows
private theorem box30597_13_gram84_right_eq : splitChild? row30597Orientation.signs box30597_13_gram84_run0 0 0 1 10 (192734975208881) true = box30597_13_gram84_right := by decide +kernel

private def box30597_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram84_left.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_13_gram85_run0 : Option (Grid 12) := box30597_13_gram85_run0Rows.map Grid.ofRows
private theorem box30597_13_gram85_run0_eq : (box30597_13_gram84_left.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_13_gram85_run0 := by decide +kernel

private theorem box30597_13_gram85_run : box30597_13_gram84_left.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_13_gram85_run0 :=
  box30597_13_gram85_run0_eq

private def box30597_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram85_run0 0 0 1 2 (154538716432934) false).map Grid.toRows)
private def box30597_13_gram85_left : Option (Grid 12) := box30597_13_gram85_leftRows.map Grid.ofRows
private theorem box30597_13_gram85_left_eq : splitChild? row30597Orientation.signs box30597_13_gram85_run0 0 0 1 2 (154538716432934) false = box30597_13_gram85_left := by decide +kernel

private def box30597_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_13_gram85_run0 0 0 1 2 (154538716432934) true).map Grid.toRows)
private def box30597_13_gram85_right : Option (Grid 12) := box30597_13_gram85_rightRows.map Grid.ofRows
private theorem box30597_13_gram85_right_eq : splitChild? row30597Orientation.signs box30597_13_gram85_run0 0 0 1 2 (154538716432934) true = box30597_13_gram85_right := by decide +kernel

private def box30597_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram85_left.bind (run row30597Orientation.signs 23 0x75a8857181a781a5a78585bab871b861b761816080a7b175b571b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_13_gram86_run0 : Option (Grid 12) := box30597_13_gram86_run0Rows.map Grid.ofRows
private theorem box30597_13_gram86_run0_eq : (box30597_13_gram85_left.bind (run row30597Orientation.signs 23 0x75a8857181a781a5a78585bab871b861b761816080a7b175b571b761a751b1a27152615270526052a251a0515021)) = box30597_13_gram86_run0 := by decide +kernel

private theorem box30597_13_gram86_run : box30597_13_gram85_left.bind (run row30597Orientation.signs 23 0x75a8857181a781a5a78585bab871b861b761816080a7b175b571b761a751b1a27152615270526052a251a0515021) = box30597_13_gram86_run0 :=
  box30597_13_gram86_run0_eq

def box30597_13_gram86 : Tree 12 := .close 23 0x75a8857181a781a5a78585bab871b861b761816080a7b175b571b761a751b1a27152615270526052a251a0515021
private theorem box30597_13_gram86_checked : box30597_13_gram86.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box30597_13_gram86_run (by decide +kernel)

private def box30597_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram85_right.bind (run row30597Orientation.signs 3 0x75a8a7517152))).map Grid.toRows)
private def box30597_13_gram87_run0 : Option (Grid 12) := box30597_13_gram87_run0Rows.map Grid.ofRows
private theorem box30597_13_gram87_run0_eq : (box30597_13_gram85_right.bind (run row30597Orientation.signs 3 0x75a8a7517152)) = box30597_13_gram87_run0 := by decide +kernel

private theorem box30597_13_gram87_run : box30597_13_gram85_right.bind (run row30597Orientation.signs 3 0x75a8a7517152) = box30597_13_gram87_run0 :=
  box30597_13_gram87_run0_eq

def box30597_13_gram87 : Tree 12 := .close 3 0x75a8a7517152
private theorem box30597_13_gram87_checked : box30597_13_gram87.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram87_run (by decide +kernel)

def box30597_13_gram85 : Tree 12 := .split 3 0x81a585a7a751 1 2 (154538716432934) box30597_13_gram86 box30597_13_gram87
private theorem box30597_13_gram85_checked : box30597_13_gram85.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box30597_13_gram85_run box30597_13_gram85_left_eq box30597_13_gram85_right_eq box30597_13_gram86_checked box30597_13_gram87_checked

private def box30597_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram84_right.bind (run row30597Orientation.signs 32 0xa1858175857185ba71a881a781a5a785b8718571b861b1a781a781a5a785817585bab871b861b76181a5817585bab861b1a781a5b1758175b76185bab571b861b1a781a5b1758175b571b76185a7b1a7b175a751))).map Grid.toRows)
private def box30597_13_gram88_run0 : Option (Grid 12) := box30597_13_gram88_run0Rows.map Grid.ofRows
private theorem box30597_13_gram88_run0_eq : (box30597_13_gram84_right.bind (run row30597Orientation.signs 32 0xa1858175857185ba71a881a781a5a785b8718571b861b1a781a781a5a785817585bab871b861b76181a5817585bab861b1a781a5b1758175b76185bab571b861b1a781a5b1758175b571b76185a7b1a7b175a751)) = box30597_13_gram88_run0 := by decide +kernel

private def box30597_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_13_gram88_run0.bind (run row30597Orientation.signs 10 0xa1858175857185ba71a881a781a5a785b8718571))).map Grid.toRows)
private def box30597_13_gram88_run32 : Option (Grid 12) := box30597_13_gram88_run32Rows.map Grid.ofRows
private theorem box30597_13_gram88_run32_eq : (box30597_13_gram88_run0.bind (run row30597Orientation.signs 10 0xa1858175857185ba71a881a781a5a785b8718571)) = box30597_13_gram88_run32 := by decide +kernel

private theorem box30597_13_gram88_run : box30597_13_gram84_right.bind (run row30597Orientation.signs 42 0xa1858175857185ba71a881a781a5a785b8718571b861b1a781a781a5a785817585bab871b861b76181a5817585bab861b1a781a5b1758175b76185bab571b861b1a781a5b1758175b571b76185a7b1a7b175a751) = box30597_13_gram88_run32 :=
  run_from_eq row30597Orientation.signs 32 10 0xa1858175857185ba71a881a781a5a785b8718571b861b1a781a781a5a785817585bab871b861b76181a5817585bab861b1a781a5b1758175b76185bab571b861b1a781a5b1758175b571b76185a7b1a7b175a751 box30597_13_gram88_run0_eq (box30597_13_gram88_run32_eq)

def box30597_13_gram88 : Tree 12 := .close 42 0xa1858175857185ba71a881a781a5a785b8718571b861b1a781a781a5a785817585bab871b861b76181a5817585bab861b1a781a5b1758175b76185bab571b861b1a781a5b1758175b571b76185a7b1a7b175a751
private theorem box30597_13_gram88_checked : box30597_13_gram88.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box30597_13_gram88_run (by decide +kernel)

def box30597_13_gram84 : Tree 12 := .split 7 0xb576b7616175b1a2b16271526152 1 10 (192734975208881) box30597_13_gram85 box30597_13_gram88
theorem box30597_13_gram84_checked : box30597_13_gram84.checkToFrom row30597Orientation.signs (fun _ => false) box30597_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box30597_13_gram84_run box30597_13_gram84_left_eq box30597_13_gram84_right_eq box30597_13_gram85_checked box30597_13_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

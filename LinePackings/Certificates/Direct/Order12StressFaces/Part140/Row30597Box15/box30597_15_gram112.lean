module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram84_right.bind (run row30597Orientation.signs 1 0x7152))).map Grid.toRows)
private def box30597_15_gram112_run0 : Option (Grid 12) := box30597_15_gram112_run0Rows.map Grid.ofRows
private theorem box30597_15_gram112_run0_eq : (box30597_15_gram84_right.bind (run row30597Orientation.signs 1 0x7152)) = box30597_15_gram112_run0 := by decide +kernel

private theorem box30597_15_gram112_run : box30597_15_gram84_right.bind (run row30597Orientation.signs 1 0x7152) = box30597_15_gram112_run0 :=
  box30597_15_gram112_run0_eq

private def box30597_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram112_run0 0 0 1 10 (194305246445171) false).map Grid.toRows)
private def box30597_15_gram112_left : Option (Grid 12) := box30597_15_gram112_leftRows.map Grid.ofRows
private theorem box30597_15_gram112_left_eq : splitChild? row30597Orientation.signs box30597_15_gram112_run0 0 0 1 10 (194305246445171) false = box30597_15_gram112_left := by decide +kernel

private def box30597_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram112_run0 0 0 1 10 (194305246445171) true).map Grid.toRows)
private def box30597_15_gram112_right : Option (Grid 12) := box30597_15_gram112_rightRows.map Grid.ofRows
private theorem box30597_15_gram112_right_eq : splitChild? row30597Orientation.signs box30597_15_gram112_run0 0 0 1 10 (194305246445171) true = box30597_15_gram112_right := by decide +kernel

private theorem box30597_15_gram113_run : box30597_15_gram112_left.bind (run row30597Orientation.signs 0 0x0) = box30597_15_gram112_left :=
  run_from_zero row30597Orientation.signs 0 box30597_15_gram112_left

private def box30597_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram112_left 0 0 1 2 (152592761824857) false).map Grid.toRows)
private def box30597_15_gram113_left : Option (Grid 12) := box30597_15_gram113_leftRows.map Grid.ofRows
private theorem box30597_15_gram113_left_eq : splitChild? row30597Orientation.signs box30597_15_gram112_left 0 0 1 2 (152592761824857) false = box30597_15_gram113_left := by decide +kernel

private def box30597_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram112_left 0 0 1 2 (152592761824857) true).map Grid.toRows)
private def box30597_15_gram113_right : Option (Grid 12) := box30597_15_gram113_rightRows.map Grid.ofRows
private theorem box30597_15_gram113_right_eq : splitChild? row30597Orientation.signs box30597_15_gram112_left 0 0 1 2 (152592761824857) true = box30597_15_gram113_right := by decide +kernel

private def box30597_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram113_left.bind (run row30597Orientation.signs 32 0xa1858175857185a781a571a5a785857185a781a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5b175816085a780a7b576b761a751b1a27152615270526052a251a0515021))).map Grid.toRows)
private def box30597_15_gram114_run0 : Option (Grid 12) := box30597_15_gram114_run0Rows.map Grid.ofRows
private theorem box30597_15_gram114_run0_eq : (box30597_15_gram113_left.bind (run row30597Orientation.signs 32 0xa1858175857185a781a571a5a785857185a781a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5b175816085a780a7b576b761a751b1a27152615270526052a251a0515021)) = box30597_15_gram114_run0 := by decide +kernel

private def box30597_15_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram114_run0.bind (run row30597Orientation.signs 7 0xa1858175857185a781a571a5a785))).map Grid.toRows)
private def box30597_15_gram114_run32 : Option (Grid 12) := box30597_15_gram114_run32Rows.map Grid.ofRows
private theorem box30597_15_gram114_run32_eq : (box30597_15_gram114_run0.bind (run row30597Orientation.signs 7 0xa1858175857185a781a571a5a785)) = box30597_15_gram114_run32 := by decide +kernel

private theorem box30597_15_gram114_run : box30597_15_gram113_left.bind (run row30597Orientation.signs 39 0xa1858175857185a781a571a5a785857185a781a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5b175816085a780a7b576b761a751b1a27152615270526052a251a0515021) = box30597_15_gram114_run32 :=
  run_from_eq row30597Orientation.signs 32 7 0xa1858175857185a781a571a5a785857185a781a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5b175816085a780a7b576b761a751b1a27152615270526052a251a0515021 box30597_15_gram114_run0_eq (box30597_15_gram114_run32_eq)

def box30597_15_gram114 : Tree 12 := .close 39 0xa1858175857185a781a571a5a785857185a781a5a785817585a7a78585a7a78585a7a78585bab871b861b76181a781a5b175816085a780a7b576b761a751b1a27152615270526052a251a0515021
private theorem box30597_15_gram114_checked : box30597_15_gram114.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram113_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram114_run (by decide +kernel)

private def box30597_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram113_right.bind (run row30597Orientation.signs 3 0x75a8a7517152))).map Grid.toRows)
private def box30597_15_gram115_run0 : Option (Grid 12) := box30597_15_gram115_run0Rows.map Grid.ofRows
private theorem box30597_15_gram115_run0_eq : (box30597_15_gram113_right.bind (run row30597Orientation.signs 3 0x75a8a7517152)) = box30597_15_gram115_run0 := by decide +kernel

private theorem box30597_15_gram115_run : box30597_15_gram113_right.bind (run row30597Orientation.signs 3 0x75a8a7517152) = box30597_15_gram115_run0 :=
  box30597_15_gram115_run0_eq

def box30597_15_gram115 : Tree 12 := .close 3 0x75a8a7517152
private theorem box30597_15_gram115_checked : box30597_15_gram115.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram115_run (by decide +kernel)

def box30597_15_gram113 : Tree 12 := .split 0 0x0 1 2 (152592761824857) box30597_15_gram114 box30597_15_gram115
private theorem box30597_15_gram113_checked : box30597_15_gram113.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box30597_15_gram113_run box30597_15_gram113_left_eq box30597_15_gram113_right_eq box30597_15_gram114_checked box30597_15_gram115_checked

private def box30597_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram112_right.bind (run row30597Orientation.signs 3 0x81a585a7a751))).map Grid.toRows)
private def box30597_15_gram116_run0 : Option (Grid 12) := box30597_15_gram116_run0Rows.map Grid.ofRows
private theorem box30597_15_gram116_run0_eq : (box30597_15_gram112_right.bind (run row30597Orientation.signs 3 0x81a585a7a751)) = box30597_15_gram116_run0 := by decide +kernel

private theorem box30597_15_gram116_run : box30597_15_gram112_right.bind (run row30597Orientation.signs 3 0x81a585a7a751) = box30597_15_gram116_run0 :=
  box30597_15_gram116_run0_eq

private def box30597_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram116_run0 0 0 1 2 (152592761824857) false).map Grid.toRows)
private def box30597_15_gram116_left : Option (Grid 12) := box30597_15_gram116_leftRows.map Grid.ofRows
private theorem box30597_15_gram116_left_eq : splitChild? row30597Orientation.signs box30597_15_gram116_run0 0 0 1 2 (152592761824857) false = box30597_15_gram116_left := by decide +kernel

private def box30597_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_15_gram116_run0 0 0 1 2 (152592761824857) true).map Grid.toRows)
private def box30597_15_gram116_right : Option (Grid 12) := box30597_15_gram116_rightRows.map Grid.ofRows
private theorem box30597_15_gram116_right_eq : splitChild? row30597Orientation.signs box30597_15_gram116_run0 0 0 1 2 (152592761824857) true = box30597_15_gram116_right := by decide +kernel

private def box30597_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram116_left.bind (run row30597Orientation.signs 11 0x75a8857181a7a751816080a7715270526052a0515021))).map Grid.toRows)
private def box30597_15_gram117_run0 : Option (Grid 12) := box30597_15_gram117_run0Rows.map Grid.ofRows
private theorem box30597_15_gram117_run0_eq : (box30597_15_gram116_left.bind (run row30597Orientation.signs 11 0x75a8857181a7a751816080a7715270526052a0515021)) = box30597_15_gram117_run0 := by decide +kernel

private theorem box30597_15_gram117_run : box30597_15_gram116_left.bind (run row30597Orientation.signs 11 0x75a8857181a7a751816080a7715270526052a0515021) = box30597_15_gram117_run0 :=
  box30597_15_gram117_run0_eq

def box30597_15_gram117 : Tree 12 := .close 11 0x75a8857181a7a751816080a7715270526052a0515021
private theorem box30597_15_gram117_checked : box30597_15_gram117.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram117_run (by decide +kernel)

private def box30597_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram116_right.bind (run row30597Orientation.signs 6 0x81a781a58571a75181757152))).map Grid.toRows)
private def box30597_15_gram118_run0 : Option (Grid 12) := box30597_15_gram118_run0Rows.map Grid.ofRows
private theorem box30597_15_gram118_run0_eq : (box30597_15_gram116_right.bind (run row30597Orientation.signs 6 0x81a781a58571a75181757152)) = box30597_15_gram118_run0 := by decide +kernel

private theorem box30597_15_gram118_run : box30597_15_gram116_right.bind (run row30597Orientation.signs 6 0x81a781a58571a75181757152) = box30597_15_gram118_run0 :=
  box30597_15_gram118_run0_eq

def box30597_15_gram118 : Tree 12 := .close 6 0x81a781a58571a75181757152
private theorem box30597_15_gram118_checked : box30597_15_gram118.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box30597_15_gram118_run (by decide +kernel)

def box30597_15_gram116 : Tree 12 := .split 3 0x81a585a7a751 1 2 (152592761824857) box30597_15_gram117 box30597_15_gram118
private theorem box30597_15_gram116_checked : box30597_15_gram116.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram116_run box30597_15_gram116_left_eq box30597_15_gram116_right_eq box30597_15_gram117_checked box30597_15_gram118_checked

def box30597_15_gram112 : Tree 12 := .split 1 0x7152 1 10 (194305246445171) box30597_15_gram113 box30597_15_gram116
theorem box30597_15_gram112_checked : box30597_15_gram112.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram84_right = true :=
  Tree.checkToFrom_split_eq box30597_15_gram112_run box30597_15_gram112_left_eq box30597_15_gram112_right_eq box30597_15_gram113_checked box30597_15_gram116_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

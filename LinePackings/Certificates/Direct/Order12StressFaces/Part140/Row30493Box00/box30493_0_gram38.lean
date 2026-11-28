module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box00.Bounds

/-! # Gram checks for row 30493 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram37_left.bind (run row30493Orientation.signs 12 0xb25370323270703232708720b375b3659583635298327032))).map Grid.toRows)
private def box30493_0_gram38_run0 : Option (Grid 12) := box30493_0_gram38_run0Rows.map Grid.ofRows
private theorem box30493_0_gram38_run0_eq : (box30493_0_gram37_left.bind (run row30493Orientation.signs 12 0xb25370323270703232708720b375b3659583635298327032)) = box30493_0_gram38_run0 := by decide +kernel

private theorem box30493_0_gram38_run : box30493_0_gram37_left.bind (run row30493Orientation.signs 12 0xb25370323270703232708720b375b3659583635298327032) = box30493_0_gram38_run0 :=
  box30493_0_gram38_run0_eq

private def box30493_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram38_run0 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box30493_0_gram38_left : Option (Grid 12) := box30493_0_gram38_leftRows.map Grid.ofRows
private theorem box30493_0_gram38_left_eq : splitChild? row30493Orientation.signs box30493_0_gram38_run0 0 0 3 5 (-61246738316794) false = box30493_0_gram38_left := by decide +kernel

private def box30493_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram38_run0 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box30493_0_gram38_right : Option (Grid 12) := box30493_0_gram38_rightRows.map Grid.ofRows
private theorem box30493_0_gram38_right_eq : splitChild? row30493Orientation.signs box30493_0_gram38_run0 0 0 3 5 (-61246738316794) true = box30493_0_gram38_right := by decide +kernel

private def box30493_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram38_left.bind (run row30493Orientation.signs 5 0x32707032327070323270))).map Grid.toRows)
private def box30493_0_gram39_run0 : Option (Grid 12) := box30493_0_gram39_run0Rows.map Grid.ofRows
private theorem box30493_0_gram39_run0_eq : (box30493_0_gram38_left.bind (run row30493Orientation.signs 5 0x32707032327070323270)) = box30493_0_gram39_run0 := by decide +kernel

private theorem box30493_0_gram39_run : box30493_0_gram38_left.bind (run row30493Orientation.signs 5 0x32707032327070323270) = box30493_0_gram39_run0 :=
  box30493_0_gram39_run0_eq

private def box30493_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram39_run0 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box30493_0_gram39_left : Option (Grid 12) := box30493_0_gram39_leftRows.map Grid.ofRows
private theorem box30493_0_gram39_left_eq : splitChild? row30493Orientation.signs box30493_0_gram39_run0 0 0 3 5 (-85065168438236) false = box30493_0_gram39_left := by decide +kernel

private def box30493_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram39_run0 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box30493_0_gram39_right : Option (Grid 12) := box30493_0_gram39_rightRows.map Grid.ofRows
private theorem box30493_0_gram39_right_eq : splitChild? row30493Orientation.signs box30493_0_gram39_run0 0 0 3 5 (-85065168438236) true = box30493_0_gram39_right := by decide +kernel

private def box30493_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram39_left.bind (run row30493Orientation.signs 10 0x71209832873276322150b3758253635275325032))).map Grid.toRows)
private def box30493_0_gram40_run0 : Option (Grid 12) := box30493_0_gram40_run0Rows.map Grid.ofRows
private theorem box30493_0_gram40_run0_eq : (box30493_0_gram39_left.bind (run row30493Orientation.signs 10 0x71209832873276322150b3758253635275325032)) = box30493_0_gram40_run0 := by decide +kernel

private theorem box30493_0_gram40_run : box30493_0_gram39_left.bind (run row30493Orientation.signs 10 0x71209832873276322150b3758253635275325032) = box30493_0_gram40_run0 :=
  box30493_0_gram40_run0_eq

private def box30493_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram40_run0 0 0 3 5 (-96974383498957) false).map Grid.toRows)
private def box30493_0_gram40_left : Option (Grid 12) := box30493_0_gram40_leftRows.map Grid.ofRows
private theorem box30493_0_gram40_left_eq : splitChild? row30493Orientation.signs box30493_0_gram40_run0 0 0 3 5 (-96974383498957) false = box30493_0_gram40_left := by decide +kernel

private def box30493_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_0_gram40_run0 0 0 3 5 (-96974383498957) true).map Grid.toRows)
private def box30493_0_gram40_right : Option (Grid 12) := box30493_0_gram40_rightRows.map Grid.ofRows
private theorem box30493_0_gram40_right_eq : splitChild? row30493Orientation.signs box30493_0_gram40_run0 0 0 3 5 (-96974383498957) true = box30493_0_gram40_right := by decide +kernel

private def box30493_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram40_left.bind (run row30493Orientation.signs 29 0x821081bab1a8a185b175a194a5b38073b8538732b8608160a3b8b896b975b37591756175b07580739563b8538753865382536352605275325032))).map Grid.toRows)
private def box30493_0_gram41_run0 : Option (Grid 12) := box30493_0_gram41_run0Rows.map Grid.ofRows
private theorem box30493_0_gram41_run0_eq : (box30493_0_gram40_left.bind (run row30493Orientation.signs 29 0x821081bab1a8a185b175a194a5b38073b8538732b8608160a3b8b896b975b37591756175b07580739563b8538753865382536352605275325032)) = box30493_0_gram41_run0 := by decide +kernel

private theorem box30493_0_gram41_run : box30493_0_gram40_left.bind (run row30493Orientation.signs 29 0x821081bab1a8a185b175a194a5b38073b8538732b8608160a3b8b896b975b37591756175b07580739563b8538753865382536352605275325032) = box30493_0_gram41_run0 :=
  box30493_0_gram41_run0_eq

def box30493_0_gram41 : Tree 12 := .close 29 0x821081bab1a8a185b175a194a5b38073b8538732b8608160a3b8b896b975b37591756175b07580739563b8538753865382536352605275325032
private theorem box30493_0_gram41_checked : box30493_0_gram41.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram40_left = true :=
  Tree.checkToFrom_close_eq box30493_0_gram41_run (by decide +kernel)

private def box30493_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram40_right.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b38160a3b8b896b37591756175768380739563b953b85387538653635260529532))).map Grid.toRows)
private def box30493_0_gram42_run0 : Option (Grid 12) := box30493_0_gram42_run0Rows.map Grid.ofRows
private theorem box30493_0_gram42_run0_eq : (box30493_0_gram40_right.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b38160a3b8b896b37591756175768380739563b953b85387538653635260529532)) = box30493_0_gram42_run0 := by decide +kernel

private theorem box30493_0_gram42_run : box30493_0_gram40_right.bind (run row30493Orientation.signs 22 0x81bab1a8a185b175a194a5b38160a3b8b896b37591756175768380739563b953b85387538653635260529532) = box30493_0_gram42_run0 :=
  box30493_0_gram42_run0_eq

def box30493_0_gram42 : Tree 12 := .close 22 0x81bab1a8a185b175a194a5b38160a3b8b896b37591756175768380739563b953b85387538653635260529532
private theorem box30493_0_gram42_checked : box30493_0_gram42.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram40_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram42_run (by decide +kernel)

def box30493_0_gram40 : Tree 12 := .split 10 0x71209832873276322150b3758253635275325032 3 5 (-96974383498957) box30493_0_gram41 box30493_0_gram42
private theorem box30493_0_gram40_checked : box30493_0_gram40.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram40_run box30493_0_gram40_left_eq box30493_0_gram40_right_eq box30493_0_gram41_checked box30493_0_gram42_checked

private def box30493_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram39_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b1759175a2b371603120a3b8a2b792b6b27676b56175a7b3b953b83276329532b16071602160215092b6b896b375b263b063b953865376538253b36263526052953275325032))).map Grid.toRows)
private def box30493_0_gram43_run0 : Option (Grid 12) := box30493_0_gram43_run0Rows.map Grid.ofRows
private theorem box30493_0_gram43_run0_eq : (box30493_0_gram39_right.bind (run row30493Orientation.signs 32 0xa194a1b3a982a3829832b1759175a2b371603120a3b8a2b792b6b27676b56175a7b3b953b83276329532b16071602160215092b6b896b375b263b063b953865376538253b36263526052953275325032)) = box30493_0_gram43_run0 := by decide +kernel

private def box30493_0_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram43_run0.bind (run row30493Orientation.signs 8 0xa194a1b3a982a3829832b1759175a2b3))).map Grid.toRows)
private def box30493_0_gram43_run32 : Option (Grid 12) := box30493_0_gram43_run32Rows.map Grid.ofRows
private theorem box30493_0_gram43_run32_eq : (box30493_0_gram43_run0.bind (run row30493Orientation.signs 8 0xa194a1b3a982a3829832b1759175a2b3)) = box30493_0_gram43_run32 := by decide +kernel

private theorem box30493_0_gram43_run : box30493_0_gram39_right.bind (run row30493Orientation.signs 40 0xa194a1b3a982a3829832b1759175a2b371603120a3b8a2b792b6b27676b56175a7b3b953b83276329532b16071602160215092b6b896b375b263b063b953865376538253b36263526052953275325032) = box30493_0_gram43_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0xa194a1b3a982a3829832b1759175a2b371603120a3b8a2b792b6b27676b56175a7b3b953b83276329532b16071602160215092b6b896b375b263b063b953865376538253b36263526052953275325032 box30493_0_gram43_run0_eq (box30493_0_gram43_run32_eq)

def box30493_0_gram43 : Tree 12 := .close 40 0xa194a1b3a982a3829832b1759175a2b371603120a3b8a2b792b6b27676b56175a7b3b953b83276329532b16071602160215092b6b896b375b263b063b953865376538253b36263526052953275325032
private theorem box30493_0_gram43_checked : box30493_0_gram43.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram43_run (by decide +kernel)

def box30493_0_gram39 : Tree 12 := .split 5 0x32707032327070323270 3 5 (-85065168438236) box30493_0_gram40 box30493_0_gram43
private theorem box30493_0_gram39_checked : box30493_0_gram39.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram39_run box30493_0_gram39_left_eq box30493_0_gram39_right_eq box30493_0_gram40_checked box30493_0_gram43_checked

private def box30493_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_0_gram38_right.bind (run row30493Orientation.signs 10 0xb5636352b53253b663b5b365b5636352b5323270))).map Grid.toRows)
private def box30493_0_gram44_run0 : Option (Grid 12) := box30493_0_gram44_run0Rows.map Grid.ofRows
private theorem box30493_0_gram44_run0_eq : (box30493_0_gram38_right.bind (run row30493Orientation.signs 10 0xb5636352b53253b663b5b365b5636352b5323270)) = box30493_0_gram44_run0 := by decide +kernel

private theorem box30493_0_gram44_run : box30493_0_gram38_right.bind (run row30493Orientation.signs 10 0xb5636352b53253b663b5b365b5636352b5323270) = box30493_0_gram44_run0 :=
  box30493_0_gram44_run0_eq

def box30493_0_gram44 : Tree 12 := .close 10 0xb5636352b53253b663b5b365b5636352b5323270
private theorem box30493_0_gram44_checked : box30493_0_gram44.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram38_right = true :=
  Tree.checkToFrom_close_eq box30493_0_gram44_run (by decide +kernel)

def box30493_0_gram38 : Tree 12 := .split 12 0xb25370323270703232708720b375b3659583635298327032 3 5 (-61246738316794) box30493_0_gram39 box30493_0_gram44
theorem box30493_0_gram38_checked : box30493_0_gram38.checkToFrom row30493Orientation.signs (fun _ => false) box30493_0_gram37_left = true :=
  Tree.checkToFrom_split_eq box30493_0_gram38_run box30493_0_gram38_left_eq box30493_0_gram38_right_eq box30493_0_gram39_checked box30493_0_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

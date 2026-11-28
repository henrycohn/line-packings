module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_6_gram39_run : box27970_6_gram1_right.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram1_right :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram1_right

private def box27970_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram1_right 0 0 1 11 (100350642818893) false).map Grid.toRows)
private def box27970_6_gram39_left : Option (Grid 12) := box27970_6_gram39_leftRows.map Grid.ofRows
private theorem box27970_6_gram39_left_eq : splitChild? row27970Orientation.signs box27970_6_gram1_right 0 0 1 11 (100350642818893) false = box27970_6_gram39_left := by decide +kernel

private def box27970_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram1_right 0 0 1 11 (100350642818893) true).map Grid.toRows)
private def box27970_6_gram39_right : Option (Grid 12) := box27970_6_gram39_rightRows.map Grid.ofRows
private theorem box27970_6_gram39_right_eq : splitChild? row27970Orientation.signs box27970_6_gram1_right 0 0 1 11 (100350642818893) true = box27970_6_gram39_right := by decide +kernel

private def box27970_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram39_left.bind (run row27970Orientation.signs 32 0x60b2b2a697a4ba74a753a25352b665b35273754194b063b973b871b4968391839083b781a39571b480b4b3415341403163b943b898b3b083b781b34143b8b741b34143b875b463b471b480b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram40_run0 : Option (Grid 12) := box27970_6_gram40_run0Rows.map Grid.ofRows
private theorem box27970_6_gram40_run0_eq : (box27970_6_gram39_left.bind (run row27970Orientation.signs 32 0x60b2b2a697a4ba74a753a25352b665b35273754194b063b973b871b4968391839083b781a39571b480b4b3415341403163b943b898b3b083b781b34143b8b741b34143b875b463b471b480b484b143b1b781b451b031)) = box27970_6_gram40_run0 := by decide +kernel

private def box27970_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram40_run0.bind (run row27970Orientation.signs 11 0x60b2b2a697a4ba74a753a25352b665b35273754194b0))).map Grid.toRows)
private def box27970_6_gram40_run32 : Option (Grid 12) := box27970_6_gram40_run32Rows.map Grid.ofRows
private theorem box27970_6_gram40_run32_eq : (box27970_6_gram40_run0.bind (run row27970Orientation.signs 11 0x60b2b2a697a4ba74a753a25352b665b35273754194b0)) = box27970_6_gram40_run32 := by decide +kernel

private theorem box27970_6_gram40_run : box27970_6_gram39_left.bind (run row27970Orientation.signs 43 0x60b2b2a697a4ba74a753a25352b665b35273754194b063b973b871b4968391839083b781a39571b480b4b3415341403163b943b898b3b083b781b34143b8b741b34143b875b463b471b480b484b143b1b781b451b031) = box27970_6_gram40_run32 :=
  run_from_eq row27970Orientation.signs 32 11 0x60b2b2a697a4ba74a753a25352b665b35273754194b063b973b871b4968391839083b781a39571b480b4b3415341403163b943b898b3b083b781b34143b8b741b34143b875b463b471b480b484b143b1b781b451b031 box27970_6_gram40_run0_eq (box27970_6_gram40_run32_eq)

private def box27970_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram40_run32 0 0 3 11 (-124821265511412) false).map Grid.toRows)
private def box27970_6_gram40_left : Option (Grid 12) := box27970_6_gram40_leftRows.map Grid.ofRows
private theorem box27970_6_gram40_left_eq : splitChild? row27970Orientation.signs box27970_6_gram40_run32 0 0 3 11 (-124821265511412) false = box27970_6_gram40_left := by decide +kernel

private def box27970_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram40_run32 0 0 3 11 (-124821265511412) true).map Grid.toRows)
private def box27970_6_gram40_right : Option (Grid 12) := box27970_6_gram40_rightRows.map Grid.ofRows
private theorem box27970_6_gram40_right_eq : splitChild? row27970Orientation.signs box27970_6_gram40_run32 0 0 3 11 (-124821265511412) true = box27970_6_gram40_right := by decide +kernel

private def box27970_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram40_left.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_6_gram41_run0 : Option (Grid 12) := box27970_6_gram41_run0Rows.map Grid.ofRows
private theorem box27970_6_gram41_run0_eq : (box27970_6_gram40_left.bind (run row27970Orientation.signs 1 0xb031)) = box27970_6_gram41_run0 := by decide +kernel

private theorem box27970_6_gram41_run : box27970_6_gram40_left.bind (run row27970Orientation.signs 1 0xb031) = box27970_6_gram41_run0 :=
  box27970_6_gram41_run0_eq

def box27970_6_gram41 : Tree 12 := .close 1 0xb031
private theorem box27970_6_gram41_checked : box27970_6_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram40_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram41_run (by decide +kernel)

private def box27970_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram40_right.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6a395a09597a4ba7495b365b381939683918390835273ba53a253a06250b1a79197815341403163b960b973b843b852b6a395a19498b395b365b391b380b3b083))).map Grid.toRows)
private def box27970_6_gram42_run0 : Option (Grid 12) := box27970_6_gram42_run0Rows.map Grid.ofRows
private theorem box27970_6_gram42_run0_eq : (box27970_6_gram40_right.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6a395a09597a4ba7495b365b381939683918390835273ba53a253a06250b1a79197815341403163b960b973b843b852b6a395a19498b395b365b391b380b3b083)) = box27970_6_gram42_run0 := by decide +kernel

private def box27970_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram42_run0.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6))).map Grid.toRows)
private def box27970_6_gram42_run32 : Option (Grid 12) := box27970_6_gram42_run32Rows.map Grid.ofRows
private theorem box27970_6_gram42_run32_eq : (box27970_6_gram42_run0.bind (run row27970Orientation.signs 32 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6)) = box27970_6_gram42_run32 := by decide +kernel

private def box27970_6_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram42_run32.bind (run row27970Orientation.signs 2 0xa062a2b1))).map Grid.toRows)
private def box27970_6_gram42_run64 : Option (Grid 12) := box27970_6_gram42_run64Rows.map Grid.ofRows
private theorem box27970_6_gram42_run64_eq : (box27970_6_gram42_run32.bind (run row27970Orientation.signs 2 0xa062a2b1)) = box27970_6_gram42_run64 := by decide +kernel

private theorem box27970_6_gram42_run : box27970_6_gram40_right.bind (run row27970Orientation.signs 66 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6a395a09597a4ba7495b365b381939683918390835273ba53a253a06250b1a79197815341403163b960b973b843b852b6a395a19498b395b365b391b380b3b083) = box27970_6_gram42_run64 :=
  run_from_eq row27970Orientation.signs 32 34 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6a395a09597a4ba7495b365b381939683918390835273ba53a253a06250b1a79197815341403163b960b973b843b852b6a395a19498b395b365b391b380b3b083 box27970_6_gram42_run0_eq (run_from_eq row27970Orientation.signs 32 2 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6 box27970_6_gram42_run32_eq (box27970_6_gram42_run64_eq))

def box27970_6_gram42 : Tree 12 := .close 66 0xa062a2b1b2a1a231ba90a350ba402130321032b960a92197b2a692a6a1b497a4ba7496b3a25360b2a062a79197819281827194b0ba902190923063b960b952b6b2a692a6a395a09597a4ba7495b365b381939683918390835273ba53a253a06250b1a79197815341403163b960b973b843b852b6a395a19498b395b365b391b380b3b083
private theorem box27970_6_gram42_checked : box27970_6_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram42_run (by decide +kernel)

def box27970_6_gram40 : Tree 12 := .split 43 0x60b2b2a697a4ba74a753a25352b665b35273754194b063b973b871b4968391839083b781a39571b480b4b3415341403163b943b898b3b083b781b34143b8b741b34143b875b463b471b480b484b143b1b781b451b031 3 11 (-124821265511412) box27970_6_gram41 box27970_6_gram42
private theorem box27970_6_gram40_checked : box27970_6_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram40_run box27970_6_gram40_left_eq box27970_6_gram40_right_eq box27970_6_gram41_checked box27970_6_gram42_checked

private def box27970_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram39_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_6_gram43_run0 : Option (Grid 12) := box27970_6_gram43_run0Rows.map Grid.ofRows
private theorem box27970_6_gram43_run0_eq : (box27970_6_gram39_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_6_gram43_run0 := by decide +kernel

private theorem box27970_6_gram43_run : box27970_6_gram39_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_6_gram43_run0 :=
  box27970_6_gram43_run0_eq

def box27970_6_gram43 : Tree 12 := .close 1 0xb031
private theorem box27970_6_gram43_checked : box27970_6_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram43_run (by decide +kernel)

def box27970_6_gram39 : Tree 12 := .split 0 0x0 1 11 (100350642818893) box27970_6_gram40 box27970_6_gram43
theorem box27970_6_gram39_checked : box27970_6_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram39_run box27970_6_gram39_left_eq box27970_6_gram39_right_eq box27970_6_gram40_checked box27970_6_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

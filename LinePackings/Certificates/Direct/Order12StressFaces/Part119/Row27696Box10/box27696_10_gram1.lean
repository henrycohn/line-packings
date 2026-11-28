module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Box10.Bounds

/-! # Gram checks for row 27696 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27696_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram0_left.bind (run row27696Orientation.signs 32 0x75ba85a7b58775ba85a7b58775ba85a7b587b796765375ba73b885a7b587b36575ba85a7b58775ba85a7b58775ba85a7b58775bab58785a775bab593b397b79676b2))).map Grid.toRows)
private def box27696_10_gram1_run0 : Option (Grid 12) := box27696_10_gram1_run0Rows.map Grid.ofRows
private theorem box27696_10_gram1_run0_eq : (box27696_10_gram0_left.bind (run row27696Orientation.signs 32 0x75ba85a7b58775ba85a7b58775ba85a7b587b796765375ba73b885a7b587b36575ba85a7b58775ba85a7b58775ba85a7b58775bab58785a775bab593b397b79676b2)) = box27696_10_gram1_run0 := by decide +kernel

private def box27696_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram1_run0.bind (run row27696Orientation.signs 1 0x75ba))).map Grid.toRows)
private def box27696_10_gram1_run32 : Option (Grid 12) := box27696_10_gram1_run32Rows.map Grid.ofRows
private theorem box27696_10_gram1_run32_eq : (box27696_10_gram1_run0.bind (run row27696Orientation.signs 1 0x75ba)) = box27696_10_gram1_run32 := by decide +kernel

private theorem box27696_10_gram1_run : box27696_10_gram0_left.bind (run row27696Orientation.signs 33 0x75ba85a7b58775ba85a7b58775ba85a7b587b796765375ba73b885a7b587b36575ba85a7b58775ba85a7b58775ba85a7b58775bab58785a775bab593b397b79676b2) = box27696_10_gram1_run32 :=
  run_from_eq row27696Orientation.signs 32 1 0x75ba85a7b58775ba85a7b58775ba85a7b587b796765375ba73b885a7b587b36575ba85a7b58775ba85a7b58775ba85a7b58775bab58785a775bab593b397b79676b2 box27696_10_gram1_run0_eq (box27696_10_gram1_run32_eq)

private def box27696_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram1_run32 0 0 6 7 (85577707280568) false).map Grid.toRows)
private def box27696_10_gram1_left : Option (Grid 12) := box27696_10_gram1_leftRows.map Grid.ofRows
private theorem box27696_10_gram1_left_eq : splitChild? row27696Orientation.signs box27696_10_gram1_run32 0 0 6 7 (85577707280568) false = box27696_10_gram1_left := by decide +kernel

private def box27696_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram1_run32 0 0 6 7 (85577707280568) true).map Grid.toRows)
private def box27696_10_gram1_right : Option (Grid 12) := box27696_10_gram1_rightRows.map Grid.ofRows
private theorem box27696_10_gram1_right_eq : splitChild? row27696Orientation.signs box27696_10_gram1_run32 0 0 6 7 (85577707280568) true = box27696_10_gram1_right := by decide +kernel

private def box27696_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram1_left.bind (run row27696Orientation.signs 32 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a89563759863856398539753765385ba75ba73b8a8b7b397b58795b6b7968576a895637598539753765375ba73b8b397b58785769875975375ba85a7b58785ba75baa8b7b587b7967653))).map Grid.toRows)
private def box27696_10_gram2_run0 : Option (Grid 12) := box27696_10_gram2_run0Rows.map Grid.ofRows
private theorem box27696_10_gram2_run0_eq : (box27696_10_gram1_left.bind (run row27696Orientation.signs 32 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a89563759863856398539753765385ba75ba73b8a8b7b397b58795b6b7968576a895637598539753765375ba73b8b397b58785769875975375ba85a7b58785ba75baa8b7b587b7967653)) = box27696_10_gram2_run0 := by decide +kernel

private def box27696_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram2_run0.bind (run row27696Orientation.signs 32 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a8956375986385639853))).map Grid.toRows)
private def box27696_10_gram2_run32 : Option (Grid 12) := box27696_10_gram2_run32Rows.map Grid.ofRows
private theorem box27696_10_gram2_run32_eq : (box27696_10_gram2_run0.bind (run row27696Orientation.signs 32 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a8956375986385639853)) = box27696_10_gram2_run32 := by decide +kernel

private def box27696_10_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram2_run32.bind (run row27696Orientation.signs 15 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376))).map Grid.toRows)
private def box27696_10_gram2_run64 : Option (Grid 12) := box27696_10_gram2_run64Rows.map Grid.ofRows
private theorem box27696_10_gram2_run64_eq : (box27696_10_gram2_run32.bind (run row27696Orientation.signs 15 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376)) = box27696_10_gram2_run64 := by decide +kernel

private theorem box27696_10_gram2_run : box27696_10_gram1_left.bind (run row27696Orientation.signs 79 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a89563759863856398539753765385ba75ba73b8a8b7b397b58795b6b7968576a895637598539753765375ba73b8b397b58785769875975375ba85a7b58785ba75baa8b7b587b7967653) = box27696_10_gram2_run64 :=
  run_from_eq row27696Orientation.signs 32 47 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a89563759863856398539753765385ba75ba73b8a8b7b397b58795b6b7968576a895637598539753765375ba73b8b397b58785769875975375ba85a7b58785ba75baa8b7b587b7967653 box27696_10_gram2_run0_eq (run_from_eq row27696Orientation.signs 32 15 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a8956375986385639853 box27696_10_gram2_run32_eq (box27696_10_gram2_run64_eq))

def box27696_10_gram2 : Tree 12 := .close 79 0x53965376637595737563765375ba73b8b58797b6b796b596b39695765376637585639753765385ba75ba73b8a8b7b58797b6b796b3965376a8956375856398539753765385ba75ba73b8a8b7b397b58795b6b796a89563759863856398539753765385ba75ba73b8a8b7b397b58795b6b7968576a895637598539753765375ba73b8b397b58785769875975375ba85a7b58785ba75baa8b7b587b7967653
private theorem box27696_10_gram2_checked : box27696_10_gram2.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box27696_10_gram2_run (by decide +kernel)

private def box27696_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram1_right.bind (run row27696Orientation.signs 5 0x96b7975375bab796b576))).map Grid.toRows)
private def box27696_10_gram3_run0 : Option (Grid 12) := box27696_10_gram3_run0Rows.map Grid.ofRows
private theorem box27696_10_gram3_run0_eq : (box27696_10_gram1_right.bind (run row27696Orientation.signs 5 0x96b7975375bab796b576)) = box27696_10_gram3_run0 := by decide +kernel

private theorem box27696_10_gram3_run : box27696_10_gram1_right.bind (run row27696Orientation.signs 5 0x96b7975375bab796b576) = box27696_10_gram3_run0 :=
  box27696_10_gram3_run0_eq

def box27696_10_gram3 : Tree 12 := .close 5 0x96b7975375bab796b576
private theorem box27696_10_gram3_checked : box27696_10_gram3.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27696_10_gram3_run (by decide +kernel)

def box27696_10_gram1 : Tree 12 := .split 33 0x75ba85a7b58775ba85a7b58775ba85a7b587b796765375ba73b885a7b587b36575ba85a7b58775ba85a7b58775ba85a7b58775bab58785a775bab593b397b79676b2 6 7 (85577707280568) box27696_10_gram2 box27696_10_gram3
theorem box27696_10_gram1_checked : box27696_10_gram1.checkToFrom row27696Orientation.signs (fun _ => false) box27696_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27696_10_gram1_run box27696_10_gram1_left_eq box27696_10_gram1_right_eq box27696_10_gram2_checked box27696_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

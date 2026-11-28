module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box13.Bounds

/-! # Gram checks for row 27141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram30_right.bind (run row27141Orientation.signs 32 0x40a7a07470647462706274a04250764074a65263a653706276325341504132507340541070a47462546152615061a041426021606340614064106310a16470626041))).map Grid.toRows)
private def box27141_13_gram84_run0 : Option (Grid 12) := box27141_13_gram84_run0Rows.map Grid.ofRows
private theorem box27141_13_gram84_run0_eq : (box27141_13_gram30_right.bind (run row27141Orientation.signs 32 0x40a7a07470647462706274a04250764074a65263a653706276325341504132507340541070a47462546152615061a041426021606340614064106310a16470626041)) = box27141_13_gram84_run0 := by decide +kernel

private def box27141_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_13_gram84_run0.bind (run row27141Orientation.signs 1 0x40a7))).map Grid.toRows)
private def box27141_13_gram84_run32 : Option (Grid 12) := box27141_13_gram84_run32Rows.map Grid.ofRows
private theorem box27141_13_gram84_run32_eq : (box27141_13_gram84_run0.bind (run row27141Orientation.signs 1 0x40a7)) = box27141_13_gram84_run32 := by decide +kernel

private theorem box27141_13_gram84_run : box27141_13_gram30_right.bind (run row27141Orientation.signs 33 0x40a7a07470647462706274a04250764074a65263a653706276325341504132507340541070a47462546152615061a041426021606340614064106310a16470626041) = box27141_13_gram84_run32 :=
  run_from_eq row27141Orientation.signs 32 1 0x40a7a07470647462706274a04250764074a65263a653706276325341504132507340541070a47462546152615061a041426021606340614064106310a16470626041 box27141_13_gram84_run0_eq (box27141_13_gram84_run32_eq)

def box27141_13_gram84 : Tree 12 := .close 33 0x40a7a07470647462706274a04250764074a65263a653706276325341504132507340541070a47462546152615061a041426021606340614064106310a16470626041
theorem box27141_13_gram84_checked : box27141_13_gram84.checkToFrom row27141Orientation.signs (fun _ => false) box27141_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box27141_13_gram84_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

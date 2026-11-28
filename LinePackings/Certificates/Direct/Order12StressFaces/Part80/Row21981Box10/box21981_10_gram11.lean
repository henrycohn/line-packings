module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box10.Bounds

/-! # Gram checks for row 21981 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21981_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_10_gram10_left.bind (run row21981Orientation.signs 16 0x875185baba858532813253718271825185baba85738585328132537182717120))).map Grid.toRows)
private def box21981_10_gram11_run0 : Option (Grid 12) := box21981_10_gram11_run0Rows.map Grid.ofRows
private theorem box21981_10_gram11_run0_eq : (box21981_10_gram10_left.bind (run row21981Orientation.signs 16 0x875185baba858532813253718271825185baba85738585328132537182717120)) = box21981_10_gram11_run0 := by decide +kernel

private theorem box21981_10_gram11_run : box21981_10_gram10_left.bind (run row21981Orientation.signs 16 0x875185baba858532813253718271825185baba85738585328132537182717120) = box21981_10_gram11_run0 :=
  box21981_10_gram11_run0_eq

def box21981_10_gram11 : Tree 12 := .close 16 0x875185baba858532813253718271825185baba85738585328132537182717120
theorem box21981_10_gram11_checked : box21981_10_gram11.checkToFrom row21981Orientation.signs (fun _ => false) box21981_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box21981_10_gram11_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

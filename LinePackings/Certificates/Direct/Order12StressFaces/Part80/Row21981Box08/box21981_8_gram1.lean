module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Box08.Bounds

/-! # Gram checks for row 21981 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21981_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_8_gram0_left.bind (run row21981Orientation.signs 27 0x6074706460727042405154317460542043104276407643a2607274604276407670646072502174602130321070642153749021303210))).map Grid.toRows)
private def box21981_8_gram1_run0 : Option (Grid 12) := box21981_8_gram1_run0Rows.map Grid.ofRows
private theorem box21981_8_gram1_run0_eq : (box21981_8_gram0_left.bind (run row21981Orientation.signs 27 0x6074706460727042405154317460542043104276407643a2607274604276407670646072502174602130321070642153749021303210)) = box21981_8_gram1_run0 := by decide +kernel

private theorem box21981_8_gram1_run : box21981_8_gram0_left.bind (run row21981Orientation.signs 27 0x6074706460727042405154317460542043104276407643a2607274604276407670646072502174602130321070642153749021303210) = box21981_8_gram1_run0 :=
  box21981_8_gram1_run0_eq

def box21981_8_gram1 : Tree 12 := .close 27 0x6074706460727042405154317460542043104276407643a2607274604276407670646072502174602130321070642153749021303210
theorem box21981_8_gram1_checked : box21981_8_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box21981_8_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box09.Bounds

/-! # Gram checks for row 22007 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_9_gram0_left.bind (run row22007Orientation.signs 21 0x214021303210427640762153607274603210407670642153607221303210407670642153749021303210))).map Grid.toRows)
private def box22007_9_gram1_run0 : Option (Grid 12) := box22007_9_gram1_run0Rows.map Grid.ofRows
private theorem box22007_9_gram1_run0_eq : (box22007_9_gram0_left.bind (run row22007Orientation.signs 21 0x214021303210427640762153607274603210407670642153607221303210407670642153749021303210)) = box22007_9_gram1_run0 := by decide +kernel

private theorem box22007_9_gram1_run : box22007_9_gram0_left.bind (run row22007Orientation.signs 21 0x214021303210427640762153607274603210407670642153607221303210407670642153749021303210) = box22007_9_gram1_run0 :=
  box22007_9_gram1_run0_eq

def box22007_9_gram1 : Tree 12 := .close 21 0x214021303210427640762153607274603210407670642153607221303210407670642153749021303210
theorem box22007_9_gram1_checked : box22007_9_gram1.checkToFrom row22007Orientation.signs (fun _ => false) box22007_9_gram0_left = true :=
  Tree.checkToFrom_close_eq box22007_9_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

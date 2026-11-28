module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box13.Bounds

/-! # Gram checks for row 22007 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram0_left.bind (run row22007Orientation.signs 32 0x7053753253717351504171305420541032104076706450737153215360727532537173517130542032104276407670647153215360727351746071304076706460727351713073203210407670642153749021303210))).map Grid.toRows)
private def box22007_13_gram1_run0 : Option (Grid 12) := box22007_13_gram1_run0Rows.map Grid.ofRows
private theorem box22007_13_gram1_run0_eq : (box22007_13_gram0_left.bind (run row22007Orientation.signs 32 0x7053753253717351504171305420541032104076706450737153215360727532537173517130542032104276407670647153215360727351746071304076706460727351713073203210407670642153749021303210)) = box22007_13_gram1_run0 := by decide +kernel

private def box22007_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_13_gram1_run0.bind (run row22007Orientation.signs 11 0x70537532537173515041713054205410321040767064))).map Grid.toRows)
private def box22007_13_gram1_run32 : Option (Grid 12) := box22007_13_gram1_run32Rows.map Grid.ofRows
private theorem box22007_13_gram1_run32_eq : (box22007_13_gram1_run0.bind (run row22007Orientation.signs 11 0x70537532537173515041713054205410321040767064)) = box22007_13_gram1_run32 := by decide +kernel

private theorem box22007_13_gram1_run : box22007_13_gram0_left.bind (run row22007Orientation.signs 43 0x7053753253717351504171305420541032104076706450737153215360727532537173517130542032104276407670647153215360727351746071304076706460727351713073203210407670642153749021303210) = box22007_13_gram1_run32 :=
  run_from_eq row22007Orientation.signs 32 11 0x7053753253717351504171305420541032104076706450737153215360727532537173517130542032104276407670647153215360727351746071304076706460727351713073203210407670642153749021303210 box22007_13_gram1_run0_eq (box22007_13_gram1_run32_eq)

def box22007_13_gram1 : Tree 12 := .close 43 0x7053753253717351504171305420541032104076706450737153215360727532537173517130542032104276407670647153215360727351746071304076706460727351713073203210407670642153749021303210
theorem box22007_13_gram1_checked : box22007_13_gram1.checkToFrom row22007Orientation.signs (fun _ => false) box22007_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box22007_13_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

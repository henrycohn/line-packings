module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box06.Bounds

/-! # Gram checks for row 21109 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram0_left.bind (run row21109Orientation.signs 32 0x7462764242a07690a4907490964076b970b990b7b08774957094a054b093a093b083a2538043a49074509640954075409340321090b7b087b375a05490547054845350417621547075407130))).map Grid.toRows)
private def box21109_6_gram1_run0 : Option (Grid 12) := box21109_6_gram1_run0Rows.map Grid.ofRows
private theorem box21109_6_gram1_run0_eq : (box21109_6_gram0_left.bind (run row21109Orientation.signs 32 0x7462764242a07690a4907490964076b970b990b7b08774957094a054b093a093b083a2538043a49074509640954075409340321090b7b087b375a05490547054845350417621547075407130)) = box21109_6_gram1_run0 := by decide +kernel

private def box21109_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_6_gram1_run0.bind (run row21109Orientation.signs 6 0x7462764242a07690a4907490))).map Grid.toRows)
private def box21109_6_gram1_run32 : Option (Grid 12) := box21109_6_gram1_run32Rows.map Grid.ofRows
private theorem box21109_6_gram1_run32_eq : (box21109_6_gram1_run0.bind (run row21109Orientation.signs 6 0x7462764242a07690a4907490)) = box21109_6_gram1_run32 := by decide +kernel

private theorem box21109_6_gram1_run : box21109_6_gram0_left.bind (run row21109Orientation.signs 38 0x7462764242a07690a4907490964076b970b990b7b08774957094a054b093a093b083a2538043a49074509640954075409340321090b7b087b375a05490547054845350417621547075407130) = box21109_6_gram1_run32 :=
  run_from_eq row21109Orientation.signs 32 6 0x7462764242a07690a4907490964076b970b990b7b08774957094a054b093a093b083a2538043a49074509640954075409340321090b7b087b375a05490547054845350417621547075407130 box21109_6_gram1_run0_eq (box21109_6_gram1_run32_eq)

def box21109_6_gram1 : Tree 12 := .close 38 0x7462764242a07690a4907490964076b970b990b7b08774957094a054b093a093b083a2538043a49074509640954075409340321090b7b087b375a05490547054845350417621547075407130
theorem box21109_6_gram1_checked : box21109_6_gram1.checkToFrom row21109Orientation.signs (fun _ => false) box21109_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box21109_6_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces

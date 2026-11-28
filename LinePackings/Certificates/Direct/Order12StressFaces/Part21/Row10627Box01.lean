module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box10627_1_start : Option (Grid 12) := box10627_1_startRows.map Grid.ofRows
private theorem box10627_1_start_eq : (some (angleStart row10627Pattern row10627Cuts (204526754952379, 205265626766245))) = box10627_1_start := by decide +kernel

private def box10627_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_1_start.bind (run row10627Orientation.signs 32 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a0526052403186a04380321085b6a2b5ba855062a0526052403186a0a38785b6a2b5ba8587a35062605286a085b65062605286a05062a0526052a387a2b5ba85a08350626052))).map Grid.toRows)
private def box10627_1_gram0_run0 : Option (Grid 12) := box10627_1_gram0_run0Rows.map Grid.ofRows
private theorem box10627_1_gram0_run0_eq : (box10627_1_start.bind (run row10627Orientation.signs 32 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a0526052403186a04380321085b6a2b5ba855062a0526052403186a0a38785b6a2b5ba8587a35062605286a085b65062605286a05062a0526052a387a2b5ba85a08350626052)) = box10627_1_gram0_run0 := by decide +kernel

private def box10627_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_1_gram0_run0.bind (run row10627Orientation.signs 32 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a05260524031))).map Grid.toRows)
private def box10627_1_gram0_run32 : Option (Grid 12) := box10627_1_gram0_run32Rows.map Grid.ofRows
private theorem box10627_1_gram0_run32_eq : (box10627_1_gram0_run0.bind (run row10627Orientation.signs 32 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a05260524031)) = box10627_1_gram0_run32 := by decide +kernel

private def box10627_1_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_1_gram0_run32.bind (run row10627Orientation.signs 32 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052))).map Grid.toRows)
private def box10627_1_gram0_run64 : Option (Grid 12) := box10627_1_gram0_run64Rows.map Grid.ofRows
private theorem box10627_1_gram0_run64_eq : (box10627_1_gram0_run32.bind (run row10627Orientation.signs 32 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052)) = box10627_1_gram0_run64 := by decide +kernel

private def box10627_1_gram0_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_1_gram0_run64.bind (run row10627Orientation.signs 15 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5))).map Grid.toRows)
private def box10627_1_gram0_run96 : Option (Grid 12) := box10627_1_gram0_run96Rows.map Grid.ofRows
private theorem box10627_1_gram0_run96_eq : (box10627_1_gram0_run64.bind (run row10627Orientation.signs 15 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5)) = box10627_1_gram0_run96 := by decide +kernel

private theorem box10627_1_gram0_run : box10627_1_start.bind (run row10627Orientation.signs 111 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a0526052403186a04380321085b6a2b5ba855062a0526052403186a0a38785b6a2b5ba8587a35062605286a085b65062605286a05062a0526052a387a2b5ba85a08350626052) = box10627_1_gram0_run96 :=
  run_from_eq row10627Orientation.signs 32 79 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a0526052403186a04380321085b6a2b5ba855062a0526052403186a0a38785b6a2b5ba8587a35062605286a085b65062605286a05062a0526052a387a2b5ba85a08350626052 box10627_1_gram0_run0_eq (run_from_eq row10627Orientation.signs 32 47 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a05260524031 box10627_1_gram0_run32_eq (run_from_eq row10627Orientation.signs 32 15 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052 box10627_1_gram0_run64_eq (box10627_1_gram0_run96_eq)))

private def box10627_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_1_gram0_run96 0 0 4 5 (110509578345065) false).map Grid.toRows)
private def box10627_1_gram0_left : Option (Grid 12) := box10627_1_gram0_leftRows.map Grid.ofRows
private theorem box10627_1_gram0_left_eq : splitChild? row10627Orientation.signs box10627_1_gram0_run96 0 0 4 5 (110509578345065) false = box10627_1_gram0_left := by decide +kernel

private def box10627_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_1_gram0_run96 0 0 4 5 (110509578345065) true).map Grid.toRows)
private def box10627_1_gram0_right : Option (Grid 12) := box10627_1_gram0_rightRows.map Grid.ofRows
private theorem box10627_1_gram0_right_eq : splitChild? row10627Orientation.signs box10627_1_gram0_run96 0 0 4 5 (110509578345065) true = box10627_1_gram0_right := by decide +kernel

private def box10627_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_1_gram0_left.bind (run row10627Orientation.signs 3 0x86b586508540))).map Grid.toRows)
private def box10627_1_gram1_run0 : Option (Grid 12) := box10627_1_gram1_run0Rows.map Grid.ofRows
private theorem box10627_1_gram1_run0_eq : (box10627_1_gram0_left.bind (run row10627Orientation.signs 3 0x86b586508540)) = box10627_1_gram1_run0 := by decide +kernel

private theorem box10627_1_gram1_run : box10627_1_gram0_left.bind (run row10627Orientation.signs 3 0x86b586508540) = box10627_1_gram1_run0 :=
  box10627_1_gram1_run0_eq

def box10627_1_gram1 : Tree 12 := .close 3 0x86b586508540
private theorem box10627_1_gram1_checked : box10627_1_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box10627_1_gram1_run (by decide +kernel)

private def box10627_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_1_gram0_right.bind (run row10627Orientation.signs 32 0x60b460844083b043b3a2b0626052b43232414031b48064804380ba508650b4506450a2502140a3204320421060a8a086508686b5a2b542a5ba85b065b0625062a05260524031438086504310))).map Grid.toRows)
private def box10627_1_gram2_run0 : Option (Grid 12) := box10627_1_gram2_run0Rows.map Grid.ofRows
private theorem box10627_1_gram2_run0_eq : (box10627_1_gram0_right.bind (run row10627Orientation.signs 32 0x60b460844083b043b3a2b0626052b43232414031b48064804380ba508650b4506450a2502140a3204320421060a8a086508686b5a2b542a5ba85b065b0625062a05260524031438086504310)) = box10627_1_gram2_run0 := by decide +kernel

private def box10627_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_1_gram2_run0.bind (run row10627Orientation.signs 6 0x60b460844083b043b3a2b062))).map Grid.toRows)
private def box10627_1_gram2_run32 : Option (Grid 12) := box10627_1_gram2_run32Rows.map Grid.ofRows
private theorem box10627_1_gram2_run32_eq : (box10627_1_gram2_run0.bind (run row10627Orientation.signs 6 0x60b460844083b043b3a2b062)) = box10627_1_gram2_run32 := by decide +kernel

private theorem box10627_1_gram2_run : box10627_1_gram0_right.bind (run row10627Orientation.signs 38 0x60b460844083b043b3a2b0626052b43232414031b48064804380ba508650b4506450a2502140a3204320421060a8a086508686b5a2b542a5ba85b065b0625062a05260524031438086504310) = box10627_1_gram2_run32 :=
  run_from_eq row10627Orientation.signs 32 6 0x60b460844083b043b3a2b0626052b43232414031b48064804380ba508650b4506450a2502140a3204320421060a8a086508686b5a2b542a5ba85b065b0625062a05260524031438086504310 box10627_1_gram2_run0_eq (box10627_1_gram2_run32_eq)

def box10627_1_gram2 : Tree 12 := .close 38 0x60b460844083b043b3a2b0626052b43232414031b48064804380ba508650b4506450a2502140a3204320421060a8a086508686b5a2b542a5ba85b065b0625062a05260524031438086504310
private theorem box10627_1_gram2_checked : box10627_1_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box10627_1_gram2_run (by decide +kernel)

def box10627_1_gram0 : Tree 12 := .split 111 0x60a885b686b5a2b5ba855062a0526052403143808650431060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a0526052403186a0438021304310321060a885b686b5a2b5ba855062a052403186a0438021304310321060a885b686b5a2b5ba85a052403186a0438085b686b5a2b5ba85a0526052403186a04380213085b6a2b5ba855062a0526052403186a04380321085b6a2b5ba855062a0526052403186a0a38785b6a2b5ba8587a35062605286a085b65062605286a05062a0526052a387a2b5ba85a08350626052 4 5 (110509578345065) box10627_1_gram1 box10627_1_gram2
private theorem box10627_1_gram0_checked : box10627_1_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_1_start = true :=
  Tree.checkToFrom_split_eq box10627_1_gram0_run box10627_1_gram0_left_eq box10627_1_gram0_right_eq box10627_1_gram1_checked box10627_1_gram2_checked

def box10627_1 : CoherenceTree 12 := .box box10627_1_gram0

theorem box10627_1_checked : box10627_1.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box10627_1_gram0)
    box10627_1_start_eq box10627_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

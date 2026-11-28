module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30657_0_start : Option (Grid 12) := box30657_0_startRows.map Grid.ofRows
private theorem box30657_0_start_eq : (some (angleStart row30657Pattern row30657Cuts (203787883138514, 204157319045446))) = box30657_0_start := by decide +kernel

private def box30657_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_start.bind (run row30657Orientation.signs 16 0xb17471a4a4b782b784a7a28782bab3a973a9a4b8a4b782b742b75396a6857685))).map Grid.toRows)
private def box30657_0_gram0_run0 : Option (Grid 12) := box30657_0_gram0_run0Rows.map Grid.ofRows
private theorem box30657_0_gram0_run0_eq : (box30657_0_start.bind (run row30657Orientation.signs 16 0xb17471a4a4b782b784a7a28782bab3a973a9a4b8a4b782b742b75396a6857685)) = box30657_0_gram0_run0 := by decide +kernel

private theorem box30657_0_gram0_run : box30657_0_start.bind (run row30657Orientation.signs 16 0xb17471a4a4b782b784a7a28782bab3a973a9a4b8a4b782b742b75396a6857685) = box30657_0_gram0_run0 :=
  box30657_0_gram0_run0_eq

private def box30657_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_0_gram0_run0 0 0 6 7 (82161518035930) false).map Grid.toRows)
private def box30657_0_gram0_left : Option (Grid 12) := box30657_0_gram0_leftRows.map Grid.ofRows
private theorem box30657_0_gram0_left_eq : splitChild? row30657Orientation.signs box30657_0_gram0_run0 0 0 6 7 (82161518035930) false = box30657_0_gram0_left := by decide +kernel

private def box30657_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_0_gram0_run0 0 0 6 7 (82161518035930) true).map Grid.toRows)
private def box30657_0_gram0_right : Option (Grid 12) := box30657_0_gram0_rightRows.map Grid.ofRows
private theorem box30657_0_gram0_right_eq : splitChild? row30657Orientation.signs box30657_0_gram0_run0 0 0 6 7 (82161518035930) true = box30657_0_gram0_right := by decide +kernel

private def box30657_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_gram0_left.bind (run row30657Orientation.signs 32 0x6042405142b7b296548686b492a36073507370b25062a3b873b832b784a7a287b29673865386b376927686b476b492a3b07360737082504175ba63b952a9a3b8a4b782b732b797b6b586758654867386b476b37686b476b4b26492a3b083807364b732b7738676b46472))).map Grid.toRows)
private def box30657_0_gram1_run0 : Option (Grid 12) := box30657_0_gram1_run0Rows.map Grid.ofRows
private theorem box30657_0_gram1_run0_eq : (box30657_0_gram0_left.bind (run row30657Orientation.signs 32 0x6042405142b7b296548686b492a36073507370b25062a3b873b832b784a7a287b29673865386b376927686b476b492a3b07360737082504175ba63b952a9a3b8a4b782b732b797b6b586758654867386b476b37686b476b4b26492a3b083807364b732b7738676b46472)) = box30657_0_gram1_run0 := by decide +kernel

private def box30657_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_gram1_run0.bind (run row30657Orientation.signs 21 0x6042405142b7b296548686b492a36073507370b25062a3b873b832b784a7a287b29673865386b3769276))).map Grid.toRows)
private def box30657_0_gram1_run32 : Option (Grid 12) := box30657_0_gram1_run32Rows.map Grid.ofRows
private theorem box30657_0_gram1_run32_eq : (box30657_0_gram1_run0.bind (run row30657Orientation.signs 21 0x6042405142b7b296548686b492a36073507370b25062a3b873b832b784a7a287b29673865386b3769276)) = box30657_0_gram1_run32 := by decide +kernel

private theorem box30657_0_gram1_run : box30657_0_gram0_left.bind (run row30657Orientation.signs 53 0x6042405142b7b296548686b492a36073507370b25062a3b873b832b784a7a287b29673865386b376927686b476b492a3b07360737082504175ba63b952a9a3b8a4b782b732b797b6b586758654867386b476b37686b476b4b26492a3b083807364b732b7738676b46472) = box30657_0_gram1_run32 :=
  run_from_eq row30657Orientation.signs 32 21 0x6042405142b7b296548686b492a36073507370b25062a3b873b832b784a7a287b29673865386b376927686b476b492a3b07360737082504175ba63b952a9a3b8a4b782b732b797b6b586758654867386b476b37686b476b4b26492a3b083807364b732b7738676b46472 box30657_0_gram1_run0_eq (box30657_0_gram1_run32_eq)

def box30657_0_gram1 : Tree 12 := .close 53 0x6042405142b7b296548686b492a36073507370b25062a3b873b832b784a7a287b29673865386b376927686b476b492a3b07360737082504175ba63b952a9a3b8a4b782b732b797b6b586758654867386b476b37686b476b4b26492a3b083807364b732b7738676b46472
private theorem box30657_0_gram1_checked : box30657_0_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30657_0_gram1_run (by decide +kernel)

private def box30657_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_gram0_right.bind (run row30657Orientation.signs 1 0x7586))).map Grid.toRows)
private def box30657_0_gram2_run0 : Option (Grid 12) := box30657_0_gram2_run0Rows.map Grid.ofRows
private theorem box30657_0_gram2_run0_eq : (box30657_0_gram0_right.bind (run row30657Orientation.signs 1 0x7586)) = box30657_0_gram2_run0 := by decide +kernel

private theorem box30657_0_gram2_run : box30657_0_gram0_right.bind (run row30657Orientation.signs 1 0x7586) = box30657_0_gram2_run0 :=
  box30657_0_gram2_run0_eq

private def box30657_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_0_gram2_run0 0 0 6 7 (116437338016940) false).map Grid.toRows)
private def box30657_0_gram2_left : Option (Grid 12) := box30657_0_gram2_leftRows.map Grid.ofRows
private theorem box30657_0_gram2_left_eq : splitChild? row30657Orientation.signs box30657_0_gram2_run0 0 0 6 7 (116437338016940) false = box30657_0_gram2_left := by decide +kernel

private def box30657_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_0_gram2_run0 0 0 6 7 (116437338016940) true).map Grid.toRows)
private def box30657_0_gram2_right : Option (Grid 12) := box30657_0_gram2_rightRows.map Grid.ofRows
private theorem box30657_0_gram2_right_eq : splitChild? row30657Orientation.signs box30657_0_gram2_run0 0 0 6 7 (116437338016940) true = box30657_0_gram2_right := by decide +kernel

private def box30657_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_gram2_left.bind (run row30657Orientation.signs 32 0xb0727062b042405150417094b07360735073904370b240b24051b073507370625062528754865386b376b0838073607375ba43a7b5a673867082a6b786b764b782b742b76497b39797b6b276))).map Grid.toRows)
private def box30657_0_gram3_run0 : Option (Grid 12) := box30657_0_gram3_run0Rows.map Grid.ofRows
private theorem box30657_0_gram3_run0_eq : (box30657_0_gram2_left.bind (run row30657Orientation.signs 32 0xb0727062b042405150417094b07360735073904370b240b24051b073507370625062528754865386b376b0838073607375ba43a7b5a673867082a6b786b764b782b742b76497b39797b6b276)) = box30657_0_gram3_run0 := by decide +kernel

private def box30657_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_gram3_run0.bind (run row30657Orientation.signs 6 0xb0727062b042405150417094))).map Grid.toRows)
private def box30657_0_gram3_run32 : Option (Grid 12) := box30657_0_gram3_run32Rows.map Grid.ofRows
private theorem box30657_0_gram3_run32_eq : (box30657_0_gram3_run0.bind (run row30657Orientation.signs 6 0xb0727062b042405150417094)) = box30657_0_gram3_run32 := by decide +kernel

private theorem box30657_0_gram3_run : box30657_0_gram2_left.bind (run row30657Orientation.signs 38 0xb0727062b042405150417094b07360735073904370b240b24051b073507370625062528754865386b376b0838073607375ba43a7b5a673867082a6b786b764b782b742b76497b39797b6b276) = box30657_0_gram3_run32 :=
  run_from_eq row30657Orientation.signs 32 6 0xb0727062b042405150417094b07360735073904370b240b24051b073507370625062528754865386b376b0838073607375ba43a7b5a673867082a6b786b764b782b742b76497b39797b6b276 box30657_0_gram3_run0_eq (box30657_0_gram3_run32_eq)

def box30657_0_gram3 : Tree 12 := .close 38 0xb0727062b042405150417094b07360735073904370b240b24051b073507370625062528754865386b376b0838073607375ba43a7b5a673867082a6b786b764b782b742b76497b39797b6b276
private theorem box30657_0_gram3_checked : box30657_0_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30657_0_gram3_run (by decide +kernel)

private def box30657_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_gram2_right.bind (run row30657Orientation.signs 32 0x5341543153203120321032a943a7538643866485317571b421b4a9b263a973b854b75287b3a692a631a6a386538661a5a685b175a17585ba75ba63a9a6b764b7b5768672))).map Grid.toRows)
private def box30657_0_gram4_run0 : Option (Grid 12) := box30657_0_gram4_run0Rows.map Grid.ofRows
private theorem box30657_0_gram4_run0_eq : (box30657_0_gram2_right.bind (run row30657Orientation.signs 32 0x5341543153203120321032a943a7538643866485317571b421b4a9b263a973b854b75287b3a692a631a6a386538661a5a685b175a17585ba75ba63a9a6b764b7b5768672)) = box30657_0_gram4_run0 := by decide +kernel

private def box30657_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_0_gram4_run0.bind (run row30657Orientation.signs 2 0x53415431))).map Grid.toRows)
private def box30657_0_gram4_run32 : Option (Grid 12) := box30657_0_gram4_run32Rows.map Grid.ofRows
private theorem box30657_0_gram4_run32_eq : (box30657_0_gram4_run0.bind (run row30657Orientation.signs 2 0x53415431)) = box30657_0_gram4_run32 := by decide +kernel

private theorem box30657_0_gram4_run : box30657_0_gram2_right.bind (run row30657Orientation.signs 34 0x5341543153203120321032a943a7538643866485317571b421b4a9b263a973b854b75287b3a692a631a6a386538661a5a685b175a17585ba75ba63a9a6b764b7b5768672) = box30657_0_gram4_run32 :=
  run_from_eq row30657Orientation.signs 32 2 0x5341543153203120321032a943a7538643866485317571b421b4a9b263a973b854b75287b3a692a631a6a386538661a5a685b175a17585ba75ba63a9a6b764b7b5768672 box30657_0_gram4_run0_eq (box30657_0_gram4_run32_eq)

def box30657_0_gram4 : Tree 12 := .close 34 0x5341543153203120321032a943a7538643866485317571b421b4a9b263a973b854b75287b3a692a631a6a386538661a5a685b175a17585ba75ba63a9a6b764b7b5768672
private theorem box30657_0_gram4_checked : box30657_0_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30657_0_gram4_run (by decide +kernel)

def box30657_0_gram2 : Tree 12 := .split 1 0x7586 6 7 (116437338016940) box30657_0_gram3 box30657_0_gram4
private theorem box30657_0_gram2_checked : box30657_0_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_0_gram2_run box30657_0_gram2_left_eq box30657_0_gram2_right_eq box30657_0_gram3_checked box30657_0_gram4_checked

def box30657_0_gram0 : Tree 12 := .split 16 0xb17471a4a4b782b784a7a28782bab3a973a9a4b8a4b782b742b75396a6857685 6 7 (82161518035930) box30657_0_gram1 box30657_0_gram2
private theorem box30657_0_gram0_checked : box30657_0_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_0_start = true :=
  Tree.checkToFrom_split_eq box30657_0_gram0_run box30657_0_gram0_left_eq box30657_0_gram0_right_eq box30657_0_gram1_checked box30657_0_gram2_checked

def box30657_0 : CoherenceTree 12 := .box box30657_0_gram0

theorem box30657_0_checked : box30657_0.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30657_0_gram0)
    box30657_0_start_eq box30657_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

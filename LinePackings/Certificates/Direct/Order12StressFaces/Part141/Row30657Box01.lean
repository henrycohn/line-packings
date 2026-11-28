module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30657Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30657 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30657_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30657Pattern row30657Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30657_1_start : Option (Grid 12) := box30657_1_startRows.map Grid.ofRows
private theorem box30657_1_start_eq : (some (angleStart row30657Pattern row30657Cuts (204157319045446, 204526754952379))) = box30657_1_start := by decide +kernel

private def box30657_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_start.bind (run row30657Orientation.signs 14 0x84a781a7a28771a4a4b782b782bab3a973a9a4b842b75396a68597a3))).map Grid.toRows)
private def box30657_1_gram0_run0 : Option (Grid 12) := box30657_1_gram0_run0Rows.map Grid.ofRows
private theorem box30657_1_gram0_run0_eq : (box30657_1_start.bind (run row30657Orientation.signs 14 0x84a781a7a28771a4a4b782b782bab3a973a9a4b842b75396a68597a3)) = box30657_1_gram0_run0 := by decide +kernel

private theorem box30657_1_gram0_run : box30657_1_start.bind (run row30657Orientation.signs 14 0x84a781a7a28771a4a4b782b782bab3a973a9a4b842b75396a68597a3) = box30657_1_gram0_run0 :=
  box30657_1_gram0_run0_eq

private def box30657_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_1_gram0_run0 0 0 6 7 (82057048705615) false).map Grid.toRows)
private def box30657_1_gram0_left : Option (Grid 12) := box30657_1_gram0_leftRows.map Grid.ofRows
private theorem box30657_1_gram0_left_eq : splitChild? row30657Orientation.signs box30657_1_gram0_run0 0 0 6 7 (82057048705615) false = box30657_1_gram0_left := by decide +kernel

private def box30657_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_1_gram0_run0 0 0 6 7 (82057048705615) true).map Grid.toRows)
private def box30657_1_gram0_right : Option (Grid 12) := box30657_1_gram0_rightRows.map Grid.ofRows
private theorem box30657_1_gram0_right_eq : splitChild? row30657Orientation.signs box30657_1_gram0_run0 0 0 6 7 (82057048705615) true = box30657_1_gram0_right := by decide +kernel

private def box30657_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_gram0_left.bind (run row30657Orientation.signs 32 0xb07470b2b0424051b073507370b2534175ba73b842b743a7b29673865386b376927692a3b073708263b9a3b873b832b797b6b586758654867386b37686b476b4b083807364b77386b37676b46472))).map Grid.toRows)
private def box30657_1_gram1_run0 : Option (Grid 12) := box30657_1_gram1_run0Rows.map Grid.ofRows
private theorem box30657_1_gram1_run0_eq : (box30657_1_gram0_left.bind (run row30657Orientation.signs 32 0xb07470b2b0424051b073507370b2534175ba73b842b743a7b29673865386b376927692a3b073708263b9a3b873b832b797b6b586758654867386b37686b476b4b083807364b77386b37676b46472)) = box30657_1_gram1_run0 := by decide +kernel

private def box30657_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_gram1_run0.bind (run row30657Orientation.signs 7 0xb07470b2b0424051b073507370b2))).map Grid.toRows)
private def box30657_1_gram1_run32 : Option (Grid 12) := box30657_1_gram1_run32Rows.map Grid.ofRows
private theorem box30657_1_gram1_run32_eq : (box30657_1_gram1_run0.bind (run row30657Orientation.signs 7 0xb07470b2b0424051b073507370b2)) = box30657_1_gram1_run32 := by decide +kernel

private theorem box30657_1_gram1_run : box30657_1_gram0_left.bind (run row30657Orientation.signs 39 0xb07470b2b0424051b073507370b2534175ba73b842b743a7b29673865386b376927692a3b073708263b9a3b873b832b797b6b586758654867386b37686b476b4b083807364b77386b37676b46472) = box30657_1_gram1_run32 :=
  run_from_eq row30657Orientation.signs 32 7 0xb07470b2b0424051b073507370b2534175ba73b842b743a7b29673865386b376927692a3b073708263b9a3b873b832b797b6b586758654867386b37686b476b4b083807364b77386b37676b46472 box30657_1_gram1_run0_eq (box30657_1_gram1_run32_eq)

def box30657_1_gram1 : Tree 12 := .close 39 0xb07470b2b0424051b073507370b2534175ba73b842b743a7b29673865386b376927692a3b073708263b9a3b873b832b797b6b586758654867386b37686b476b4b083807364b77386b37676b46472
private theorem box30657_1_gram1_checked : box30657_1_gram1.checkToFrom row30657Orientation.signs (fun _ => false) box30657_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box30657_1_gram1_run (by decide +kernel)

private def box30657_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_gram0_right.bind (run row30657Orientation.signs 1 0x7586))).map Grid.toRows)
private def box30657_1_gram2_run0 : Option (Grid 12) := box30657_1_gram2_run0Rows.map Grid.ofRows
private theorem box30657_1_gram2_run0_eq : (box30657_1_gram0_right.bind (run row30657Orientation.signs 1 0x7586)) = box30657_1_gram2_run0 := by decide +kernel

private theorem box30657_1_gram2_run : box30657_1_gram0_right.bind (run row30657Orientation.signs 1 0x7586) = box30657_1_gram2_run0 :=
  box30657_1_gram2_run0_eq

private def box30657_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_1_gram2_run0 0 0 6 7 (115745205943603) false).map Grid.toRows)
private def box30657_1_gram2_left : Option (Grid 12) := box30657_1_gram2_leftRows.map Grid.ofRows
private theorem box30657_1_gram2_left_eq : splitChild? row30657Orientation.signs box30657_1_gram2_run0 0 0 6 7 (115745205943603) false = box30657_1_gram2_left := by decide +kernel

private def box30657_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30657Orientation.signs box30657_1_gram2_run0 0 0 6 7 (115745205943603) true).map Grid.toRows)
private def box30657_1_gram2_right : Option (Grid 12) := box30657_1_gram2_rightRows.map Grid.ofRows
private theorem box30657_1_gram2_right_eq : splitChild? row30657Orientation.signs box30657_1_gram2_run0 0 0 6 7 (115745205943603) true = box30657_1_gram2_right := by decide +kernel

private def box30657_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_gram2_left.bind (run row30657Orientation.signs 32 0xa095907490a3a073904370b2a0724051a0415041b073507370b240b24051b0735073706250625287b376b0838073607375bab5a654867386538643867082a6b786b764b782b742b76497b39797b6b276))).map Grid.toRows)
private def box30657_1_gram3_run0 : Option (Grid 12) := box30657_1_gram3_run0Rows.map Grid.ofRows
private theorem box30657_1_gram3_run0_eq : (box30657_1_gram2_left.bind (run row30657Orientation.signs 32 0xa095907490a3a073904370b2a0724051a0415041b073507370b240b24051b0735073706250625287b376b0838073607375bab5a654867386538643867082a6b786b764b782b742b76497b39797b6b276)) = box30657_1_gram3_run0 := by decide +kernel

private def box30657_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_gram3_run0.bind (run row30657Orientation.signs 8 0xa095907490a3a073904370b2a0724051))).map Grid.toRows)
private def box30657_1_gram3_run32 : Option (Grid 12) := box30657_1_gram3_run32Rows.map Grid.ofRows
private theorem box30657_1_gram3_run32_eq : (box30657_1_gram3_run0.bind (run row30657Orientation.signs 8 0xa095907490a3a073904370b2a0724051)) = box30657_1_gram3_run32 := by decide +kernel

private theorem box30657_1_gram3_run : box30657_1_gram2_left.bind (run row30657Orientation.signs 40 0xa095907490a3a073904370b2a0724051a0415041b073507370b240b24051b0735073706250625287b376b0838073607375bab5a654867386538643867082a6b786b764b782b742b76497b39797b6b276) = box30657_1_gram3_run32 :=
  run_from_eq row30657Orientation.signs 32 8 0xa095907490a3a073904370b2a0724051a0415041b073507370b240b24051b0735073706250625287b376b0838073607375bab5a654867386538643867082a6b786b764b782b742b76497b39797b6b276 box30657_1_gram3_run0_eq (box30657_1_gram3_run32_eq)

def box30657_1_gram3 : Tree 12 := .close 40 0xa095907490a3a073904370b2a0724051a0415041b073507370b240b24051b0735073706250625287b376b0838073607375bab5a654867386538643867082a6b786b764b782b742b76497b39797b6b276
private theorem box30657_1_gram3_checked : box30657_1_gram3.checkToFrom row30657Orientation.signs (fun _ => false) box30657_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30657_1_gram3_run (by decide +kernel)

private def box30657_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_gram2_right.bind (run row30657Orientation.signs 32 0x758373515341312032a943a792a6a386538643866485317571b421b43194a9b263a973b8a6b754b7b3a692a65386438691a5a685768564858675b175a175b165618485ba75ba63a9a6b764b754b7b5768672))).map Grid.toRows)
private def box30657_1_gram4_run0 : Option (Grid 12) := box30657_1_gram4_run0Rows.map Grid.ofRows
private theorem box30657_1_gram4_run0_eq : (box30657_1_gram2_right.bind (run row30657Orientation.signs 32 0x758373515341312032a943a792a6a386538643866485317571b421b43194a9b263a973b8a6b754b7b3a692a65386438691a5a685768564858675b175a175b165618485ba75ba63a9a6b764b754b7b5768672)) = box30657_1_gram4_run0 := by decide +kernel

private def box30657_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30657_1_gram4_run0.bind (run row30657Orientation.signs 9 0x758373515341312032a943a792a6a3865386))).map Grid.toRows)
private def box30657_1_gram4_run32 : Option (Grid 12) := box30657_1_gram4_run32Rows.map Grid.ofRows
private theorem box30657_1_gram4_run32_eq : (box30657_1_gram4_run0.bind (run row30657Orientation.signs 9 0x758373515341312032a943a792a6a3865386)) = box30657_1_gram4_run32 := by decide +kernel

private theorem box30657_1_gram4_run : box30657_1_gram2_right.bind (run row30657Orientation.signs 41 0x758373515341312032a943a792a6a386538643866485317571b421b43194a9b263a973b8a6b754b7b3a692a65386438691a5a685768564858675b175a175b165618485ba75ba63a9a6b764b754b7b5768672) = box30657_1_gram4_run32 :=
  run_from_eq row30657Orientation.signs 32 9 0x758373515341312032a943a792a6a386538643866485317571b421b43194a9b263a973b8a6b754b7b3a692a65386438691a5a685768564858675b175a175b165618485ba75ba63a9a6b764b754b7b5768672 box30657_1_gram4_run0_eq (box30657_1_gram4_run32_eq)

def box30657_1_gram4 : Tree 12 := .close 41 0x758373515341312032a943a792a6a386538643866485317571b421b43194a9b263a973b8a6b754b7b3a692a65386438691a5a685768564858675b175a175b165618485ba75ba63a9a6b764b754b7b5768672
private theorem box30657_1_gram4_checked : box30657_1_gram4.checkToFrom row30657Orientation.signs (fun _ => false) box30657_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30657_1_gram4_run (by decide +kernel)

def box30657_1_gram2 : Tree 12 := .split 1 0x7586 6 7 (115745205943603) box30657_1_gram3 box30657_1_gram4
private theorem box30657_1_gram2_checked : box30657_1_gram2.checkToFrom row30657Orientation.signs (fun _ => false) box30657_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30657_1_gram2_run box30657_1_gram2_left_eq box30657_1_gram2_right_eq box30657_1_gram3_checked box30657_1_gram4_checked

def box30657_1_gram0 : Tree 12 := .split 14 0x84a781a7a28771a4a4b782b782bab3a973a9a4b842b75396a68597a3 6 7 (82057048705615) box30657_1_gram1 box30657_1_gram2
private theorem box30657_1_gram0_checked : box30657_1_gram0.checkToFrom row30657Orientation.signs (fun _ => false) box30657_1_start = true :=
  Tree.checkToFrom_split_eq box30657_1_gram0_run box30657_1_gram0_left_eq box30657_1_gram0_right_eq box30657_1_gram1_checked box30657_1_gram2_checked

def box30657_1 : CoherenceTree 12 := .box box30657_1_gram0

theorem box30657_1_checked : box30657_1.withAngles row30657Pattern row30657Orientation.signs row30657Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30657Pattern) (s := row30657Orientation.signs) (cuts := row30657Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30657_1_gram0)
    box30657_1_start_eq box30657_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

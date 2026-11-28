module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box30396_0_start : Option (Grid 12) := box30396_0_startRows.map Grid.ofRows
private theorem box30396_0_start_eq : (some (angleStart row30396Pattern row30396Cuts (203787883138514, 204526754952379))) = box30396_0_start := by decide +kernel

private def box30396_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_start.bind (run row30396Orientation.signs 9 0x6032326075b972b943a8a384a1847263a063))).map Grid.toRows)
private def box30396_0_gram0_run0 : Option (Grid 12) := box30396_0_gram0_run0Rows.map Grid.ofRows
private theorem box30396_0_gram0_run0_eq : (box30396_0_start.bind (run row30396Orientation.signs 9 0x6032326075b972b943a8a384a1847263a063)) = box30396_0_gram0_run0 := by decide +kernel

private theorem box30396_0_gram0_run : box30396_0_start.bind (run row30396Orientation.signs 9 0x6032326075b972b943a8a384a1847263a063) = box30396_0_gram0_run0 :=
  box30396_0_gram0_run0_eq

private def box30396_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_0_gram0_run0 0 0 0 6 (66351091630874) false).map Grid.toRows)
private def box30396_0_gram0_left : Option (Grid 12) := box30396_0_gram0_leftRows.map Grid.ofRows
private theorem box30396_0_gram0_left_eq : splitChild? row30396Orientation.signs box30396_0_gram0_run0 0 0 0 6 (66351091630874) false = box30396_0_gram0_left := by decide +kernel

private def box30396_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_0_gram0_run0 0 0 0 6 (66351091630874) true).map Grid.toRows)
private def box30396_0_gram0_right : Option (Grid 12) := box30396_0_gram0_rightRows.map Grid.ofRows
private theorem box30396_0_gram0_right_eq : splitChild? row30396Orientation.signs box30396_0_gram0_run0 0 0 0 6 (66351091630874) true = box30396_0_gram0_right := by decide +kernel

private def box30396_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_gram0_left.bind (run row30396Orientation.signs 18 0x42a6619431844063648091804360a26091404396a0814081648080939063408190868063))).map Grid.toRows)
private def box30396_0_gram1_run0 : Option (Grid 12) := box30396_0_gram1_run0Rows.map Grid.ofRows
private theorem box30396_0_gram1_run0_eq : (box30396_0_gram0_left.bind (run row30396Orientation.signs 18 0x42a6619431844063648091804360a26091404396a0814081648080939063408190868063)) = box30396_0_gram1_run0 := by decide +kernel

private theorem box30396_0_gram1_run : box30396_0_gram0_left.bind (run row30396Orientation.signs 18 0x42a6619431844063648091804360a26091404396a0814081648080939063408190868063) = box30396_0_gram1_run0 :=
  box30396_0_gram1_run0_eq

private def box30396_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_0_gram1_run0 0 0 0 6 (39980484852392) false).map Grid.toRows)
private def box30396_0_gram1_left : Option (Grid 12) := box30396_0_gram1_leftRows.map Grid.ofRows
private theorem box30396_0_gram1_left_eq : splitChild? row30396Orientation.signs box30396_0_gram1_run0 0 0 0 6 (39980484852392) false = box30396_0_gram1_left := by decide +kernel

private def box30396_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_0_gram1_run0 0 0 0 6 (39980484852392) true).map Grid.toRows)
private def box30396_0_gram1_right : Option (Grid 12) := box30396_0_gram1_rightRows.map Grid.ofRows
private theorem box30396_0_gram1_right_eq : splitChild? row30396Orientation.signs box30396_0_gram1_run0 0 0 0 6 (39980484852392) true = box30396_0_gram1_right := by decide +kernel

private def box30396_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_gram1_left.bind (run row30396Orientation.signs 32 0xb320b3a732a7b0977263b0637063ba92b092b63276a1a361b041a26031607130b3a770a671b5b195b6a4ba943184a084a96476a3916340636143a36161804360326031606430))).map Grid.toRows)
private def box30396_0_gram2_run0 : Option (Grid 12) := box30396_0_gram2_run0Rows.map Grid.ofRows
private theorem box30396_0_gram2_run0_eq : (box30396_0_gram1_left.bind (run row30396Orientation.signs 32 0xb320b3a732a7b0977263b0637063ba92b092b63276a1a361b041a26031607130b3a770a671b5b195b6a4ba943184a084a96476a3916340636143a36161804360326031606430)) = box30396_0_gram2_run0 := by decide +kernel

private def box30396_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_gram2_run0.bind (run row30396Orientation.signs 3 0xb320b3a732a7))).map Grid.toRows)
private def box30396_0_gram2_run32 : Option (Grid 12) := box30396_0_gram2_run32Rows.map Grid.ofRows
private theorem box30396_0_gram2_run32_eq : (box30396_0_gram2_run0.bind (run row30396Orientation.signs 3 0xb320b3a732a7)) = box30396_0_gram2_run32 := by decide +kernel

private theorem box30396_0_gram2_run : box30396_0_gram1_left.bind (run row30396Orientation.signs 35 0xb320b3a732a7b0977263b0637063ba92b092b63276a1a361b041a26031607130b3a770a671b5b195b6a4ba943184a084a96476a3916340636143a36161804360326031606430) = box30396_0_gram2_run32 :=
  run_from_eq row30396Orientation.signs 32 3 0xb320b3a732a7b0977263b0637063ba92b092b63276a1a361b041a26031607130b3a770a671b5b195b6a4ba943184a084a96476a3916340636143a36161804360326031606430 box30396_0_gram2_run0_eq (box30396_0_gram2_run32_eq)

def box30396_0_gram2 : Tree 12 := .close 35 0xb320b3a732a7b0977263b0637063ba92b092b63276a1a361b041a26031607130b3a770a671b5b195b6a4ba943184a084a96476a3916340636143a36161804360326031606430
private theorem box30396_0_gram2_checked : box30396_0_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box30396_0_gram2_run (by decide +kernel)

private def box30396_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_gram1_right.bind (run row30396Orientation.signs 27 0xb6a3ba73ba63b392ba32b632a361a2603160a3b7b3a7b295b6a4ba73ba43b392a3616480618031609286809382639063824361803260))).map Grid.toRows)
private def box30396_0_gram3_run0 : Option (Grid 12) := box30396_0_gram3_run0Rows.map Grid.ofRows
private theorem box30396_0_gram3_run0_eq : (box30396_0_gram1_right.bind (run row30396Orientation.signs 27 0xb6a3ba73ba63b392ba32b632a361a2603160a3b7b3a7b295b6a4ba73ba43b392a3616480618031609286809382639063824361803260)) = box30396_0_gram3_run0 := by decide +kernel

private theorem box30396_0_gram3_run : box30396_0_gram1_right.bind (run row30396Orientation.signs 27 0xb6a3ba73ba63b392ba32b632a361a2603160a3b7b3a7b295b6a4ba73ba43b392a3616480618031609286809382639063824361803260) = box30396_0_gram3_run0 :=
  box30396_0_gram3_run0_eq

def box30396_0_gram3 : Tree 12 := .close 27 0xb6a3ba73ba63b392ba32b632a361a2603160a3b7b3a7b295b6a4ba73ba43b392a3616480618031609286809382639063824361803260
private theorem box30396_0_gram3_checked : box30396_0_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box30396_0_gram3_run (by decide +kernel)

def box30396_0_gram1 : Tree 12 := .split 18 0x42a6619431844063648091804360a26091404396a0814081648080939063408190868063 0 6 (39980484852392) box30396_0_gram2 box30396_0_gram3
private theorem box30396_0_gram1_checked : box30396_0_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_0_gram1_run box30396_0_gram1_left_eq box30396_0_gram1_right_eq box30396_0_gram2_checked box30396_0_gram3_checked

private def box30396_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_gram0_right.bind (run row30396Orientation.signs 11 0x9286218671b582636592618082938063603232606120))).map Grid.toRows)
private def box30396_0_gram4_run0 : Option (Grid 12) := box30396_0_gram4_run0Rows.map Grid.ofRows
private theorem box30396_0_gram4_run0_eq : (box30396_0_gram0_right.bind (run row30396Orientation.signs 11 0x9286218671b582636592618082938063603232606120)) = box30396_0_gram4_run0 := by decide +kernel

private theorem box30396_0_gram4_run : box30396_0_gram0_right.bind (run row30396Orientation.signs 11 0x9286218671b582636592618082938063603232606120) = box30396_0_gram4_run0 :=
  box30396_0_gram4_run0_eq

private def box30396_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_0_gram4_run0 0 0 0 6 (87564290136965) false).map Grid.toRows)
private def box30396_0_gram4_left : Option (Grid 12) := box30396_0_gram4_leftRows.map Grid.ofRows
private theorem box30396_0_gram4_left_eq : splitChild? row30396Orientation.signs box30396_0_gram4_run0 0 0 0 6 (87564290136965) false = box30396_0_gram4_left := by decide +kernel

private def box30396_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_0_gram4_run0 0 0 0 6 (87564290136965) true).map Grid.toRows)
private def box30396_0_gram4_right : Option (Grid 12) := box30396_0_gram4_rightRows.map Grid.ofRows
private theorem box30396_0_gram4_right_eq : splitChild? row30396Orientation.signs box30396_0_gram4_run0 0 0 0 6 (87564290136965) true = box30396_0_gram4_right := by decide +kernel

private def box30396_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_gram4_left.bind (run row30396Orientation.signs 17 0xa273a263726376a1a36161807130a3b776a38063ba43b3927032a361326031606120))).map Grid.toRows)
private def box30396_0_gram5_run0 : Option (Grid 12) := box30396_0_gram5_run0Rows.map Grid.ofRows
private theorem box30396_0_gram5_run0_eq : (box30396_0_gram4_left.bind (run row30396Orientation.signs 17 0xa273a263726376a1a36161807130a3b776a38063ba43b3927032a361326031606120)) = box30396_0_gram5_run0 := by decide +kernel

private theorem box30396_0_gram5_run : box30396_0_gram4_left.bind (run row30396Orientation.signs 17 0xa273a263726376a1a36161807130a3b776a38063ba43b3927032a361326031606120) = box30396_0_gram5_run0 :=
  box30396_0_gram5_run0_eq

def box30396_0_gram5 : Tree 12 := .close 17 0xa273a263726376a1a36161807130a3b776a38063ba43b3927032a361326031606120
private theorem box30396_0_gram5_checked : box30396_0_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30396_0_gram5_run (by decide +kernel)

private def box30396_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_0_gram4_right.bind (run row30396Orientation.signs 22 0x726376a161803260713071206120312072b92186b29570958263906380635062603261803260316076306120))).map Grid.toRows)
private def box30396_0_gram6_run0 : Option (Grid 12) := box30396_0_gram6_run0Rows.map Grid.ofRows
private theorem box30396_0_gram6_run0_eq : (box30396_0_gram4_right.bind (run row30396Orientation.signs 22 0x726376a161803260713071206120312072b92186b29570958263906380635062603261803260316076306120)) = box30396_0_gram6_run0 := by decide +kernel

private theorem box30396_0_gram6_run : box30396_0_gram4_right.bind (run row30396Orientation.signs 22 0x726376a161803260713071206120312072b92186b29570958263906380635062603261803260316076306120) = box30396_0_gram6_run0 :=
  box30396_0_gram6_run0_eq

def box30396_0_gram6 : Tree 12 := .close 22 0x726376a161803260713071206120312072b92186b29570958263906380635062603261803260316076306120
private theorem box30396_0_gram6_checked : box30396_0_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box30396_0_gram6_run (by decide +kernel)

def box30396_0_gram4 : Tree 12 := .split 11 0x9286218671b582636592618082938063603232606120 0 6 (87564290136965) box30396_0_gram5 box30396_0_gram6
private theorem box30396_0_gram4_checked : box30396_0_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_0_gram4_run box30396_0_gram4_left_eq box30396_0_gram4_right_eq box30396_0_gram5_checked box30396_0_gram6_checked

def box30396_0_gram0 : Tree 12 := .split 9 0x6032326075b972b943a8a384a1847263a063 0 6 (66351091630874) box30396_0_gram1 box30396_0_gram4
private theorem box30396_0_gram0_checked : box30396_0_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_0_start = true :=
  Tree.checkToFrom_split_eq box30396_0_gram0_run box30396_0_gram0_left_eq box30396_0_gram0_right_eq box30396_0_gram1_checked box30396_0_gram4_checked

def box30396_0 : CoherenceTree 12 := .box box30396_0_gram0

theorem box30396_0_checked : box30396_0.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box30396_0_gram0)
    box30396_0_start_eq box30396_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

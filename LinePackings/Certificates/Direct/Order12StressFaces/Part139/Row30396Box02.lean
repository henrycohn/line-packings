module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30396_2_start : Option (Grid 12) := box30396_2_startRows.map Grid.ofRows
private theorem box30396_2_start_eq : (some (angleStart row30396Pattern row30396Cuts (205265626766245, 205635062673177))) = box30396_2_start := by decide +kernel

private def box30396_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063))).map Grid.toRows)
private def box30396_2_gram0_run0 : Option (Grid 12) := box30396_2_gram0_run0Rows.map Grid.ofRows
private theorem box30396_2_gram0_run0_eq : (box30396_2_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063)) = box30396_2_gram0_run0 := by decide +kernel

private theorem box30396_2_gram0_run : box30396_2_start.bind (run row30396Orientation.signs 8 0x6032326075b943a8a984a3847263a063) = box30396_2_gram0_run0 :=
  box30396_2_gram0_run0_eq

private def box30396_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_2_gram0_run0 0 0 0 6 (67433158844433) false).map Grid.toRows)
private def box30396_2_gram0_left : Option (Grid 12) := box30396_2_gram0_leftRows.map Grid.ofRows
private theorem box30396_2_gram0_left_eq : splitChild? row30396Orientation.signs box30396_2_gram0_run0 0 0 0 6 (67433158844433) false = box30396_2_gram0_left := by decide +kernel

private def box30396_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_2_gram0_run0 0 0 0 6 (67433158844433) true).map Grid.toRows)
private def box30396_2_gram0_right : Option (Grid 12) := box30396_2_gram0_rightRows.map Grid.ofRows
private theorem box30396_2_gram0_right_eq : splitChild? row30396Orientation.signs box30396_2_gram0_run0 0 0 0 6 (67433158844433) true = box30396_2_gram0_right := by decide +kernel

private def box30396_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_gram0_left.bind (run row30396Orientation.signs 16 0x318442a6439664806180a2606184a0844081b041648080934093906340819086))).map Grid.toRows)
private def box30396_2_gram1_run0 : Option (Grid 12) := box30396_2_gram1_run0Rows.map Grid.ofRows
private theorem box30396_2_gram1_run0_eq : (box30396_2_gram0_left.bind (run row30396Orientation.signs 16 0x318442a6439664806180a2606184a0844081b041648080934093906340819086)) = box30396_2_gram1_run0 := by decide +kernel

private theorem box30396_2_gram1_run : box30396_2_gram0_left.bind (run row30396Orientation.signs 16 0x318442a6439664806180a2606184a0844081b041648080934093906340819086) = box30396_2_gram1_run0 :=
  box30396_2_gram1_run0_eq

private def box30396_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_2_gram1_run0 0 0 0 6 (42669049386171) false).map Grid.toRows)
private def box30396_2_gram1_left : Option (Grid 12) := box30396_2_gram1_leftRows.map Grid.ofRows
private theorem box30396_2_gram1_left_eq : splitChild? row30396Orientation.signs box30396_2_gram1_run0 0 0 0 6 (42669049386171) false = box30396_2_gram1_left := by decide +kernel

private def box30396_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_2_gram1_run0 0 0 0 6 (42669049386171) true).map Grid.toRows)
private def box30396_2_gram1_right : Option (Grid 12) := box30396_2_gram1_rightRows.map Grid.ofRows
private theorem box30396_2_gram1_right_eq : splitChild? row30396Orientation.signs box30396_2_gram1_run0 0 0 0 6 (42669049386171) true = box30396_2_gram1_right := by decide +kernel

private def box30396_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_gram1_left.bind (run row30396Orientation.signs 32 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1b361a361b041716031607130b3a771b5b6a476a370a3a963b163706340636143ba92b092b632a36143806180a2603160b6406430b3a7b6a4ba94a0848093a963906340636143a36161804360326031606430))).map Grid.toRows)
private def box30396_2_gram2_run0 : Option (Grid 12) := box30396_2_gram2_run0Rows.map Grid.ofRows
private theorem box30396_2_gram2_run0_eq : (box30396_2_gram1_left.bind (run row30396Orientation.signs 32 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1b361a361b041716031607130b3a771b5b6a476a370a3a963b163706340636143ba92b092b632a36143806180a2603160b6406430b3a7b6a4ba94a0848093a963906340636143a36161804360326031606430)) = box30396_2_gram2_run0 := by decide +kernel

private def box30396_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_gram2_run0.bind (run row30396Orientation.signs 20 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1b361a361b041716031607130b3a771b5b6a4))).map Grid.toRows)
private def box30396_2_gram2_run32 : Option (Grid 12) := box30396_2_gram2_run32Rows.map Grid.ofRows
private theorem box30396_2_gram2_run32_eq : (box30396_2_gram2_run0.bind (run row30396Orientation.signs 20 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1b361a361b041716031607130b3a771b5b6a4)) = box30396_2_gram2_run32 := by decide +kernel

private theorem box30396_2_gram2_run : box30396_2_gram1_left.bind (run row30396Orientation.signs 52 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1b361a361b041716031607130b3a771b5b6a476a370a3a963b163706340636143ba92b092b632a36143806180a2603160b6406430b3a7b6a4ba94a0848093a963906340636143a36161804360326031606430) = box30396_2_gram2_run32 :=
  run_from_eq row30396Orientation.signs 32 20 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1b361a361b041716031607130b3a771b5b6a476a370a3a963b163706340636143ba92b092b632a36143806180a2603160b6406430b3a7b6a4ba94a0848093a963906340636143a36161804360326031606430 box30396_2_gram2_run0_eq (box30396_2_gram2_run32_eq)

def box30396_2_gram2 : Tree 12 := .close 52 0xb670b630763070b9b3a7b6a4ba73b0637063ba9276a1b361a361b041716031607130b3a771b5b6a476a370a3a963b163706340636143ba92b092b632a36143806180a2603160b6406430b3a7b6a4ba94a0848093a963906340636143a36161804360326031606430
private theorem box30396_2_gram2_checked : box30396_2_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30396_2_gram2_run (by decide +kernel)

private def box30396_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_gram1_right.bind (run row30396Orientation.signs 27 0x632032a7a273a263726376a17130a3b771b5b195ba43b3927032a361918061803180316072b9928676a3809382639063824361803260))).map Grid.toRows)
private def box30396_2_gram3_run0 : Option (Grid 12) := box30396_2_gram3_run0Rows.map Grid.ofRows
private theorem box30396_2_gram3_run0_eq : (box30396_2_gram1_right.bind (run row30396Orientation.signs 27 0x632032a7a273a263726376a17130a3b771b5b195ba43b3927032a361918061803180316072b9928676a3809382639063824361803260)) = box30396_2_gram3_run0 := by decide +kernel

private theorem box30396_2_gram3_run : box30396_2_gram1_right.bind (run row30396Orientation.signs 27 0x632032a7a273a263726376a17130a3b771b5b195ba43b3927032a361918061803180316072b9928676a3809382639063824361803260) = box30396_2_gram3_run0 :=
  box30396_2_gram3_run0_eq

def box30396_2_gram3 : Tree 12 := .close 27 0x632032a7a273a263726376a17130a3b771b5b195ba43b3927032a361918061803180316072b9928676a3809382639063824361803260
private theorem box30396_2_gram3_checked : box30396_2_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30396_2_gram3_run (by decide +kernel)

def box30396_2_gram1 : Tree 12 := .split 16 0x318442a6439664806180a2606184a0844081b041648080934093906340819086 0 6 (42669049386171) box30396_2_gram2 box30396_2_gram3
private theorem box30396_2_gram1_checked : box30396_2_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_2_gram1_run box30396_2_gram1_left_eq box30396_2_gram1_right_eq box30396_2_gram2_checked box30396_2_gram3_checked

private def box30396_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_gram0_right.bind (run row30396Orientation.signs 23 0xb2959286218670958263509250626180326072b99286809382639063659260323260612090868293806360323260))).map Grid.toRows)
private def box30396_2_gram4_run0 : Option (Grid 12) := box30396_2_gram4_run0Rows.map Grid.ofRows
private theorem box30396_2_gram4_run0_eq : (box30396_2_gram0_right.bind (run row30396Orientation.signs 23 0xb2959286218670958263509250626180326072b99286809382639063659260323260612090868293806360323260)) = box30396_2_gram4_run0 := by decide +kernel

private theorem box30396_2_gram4_run : box30396_2_gram0_right.bind (run row30396Orientation.signs 23 0xb2959286218670958263509250626180326072b99286809382639063659260323260612090868293806360323260) = box30396_2_gram4_run0 :=
  box30396_2_gram4_run0_eq

private def box30396_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_2_gram4_run0 0 0 0 6 (86526420536488) false).map Grid.toRows)
private def box30396_2_gram4_left : Option (Grid 12) := box30396_2_gram4_leftRows.map Grid.ofRows
private theorem box30396_2_gram4_left_eq : splitChild? row30396Orientation.signs box30396_2_gram4_run0 0 0 0 6 (86526420536488) false = box30396_2_gram4_left := by decide +kernel

private def box30396_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_2_gram4_run0 0 0 0 6 (86526420536488) true).map Grid.toRows)
private def box30396_2_gram4_right : Option (Grid 12) := box30396_2_gram4_rightRows.map Grid.ofRows
private theorem box30396_2_gram4_right_eq : splitChild? row30396Orientation.signs box30396_2_gram4_run0 0 0 0 6 (86526420536488) true = box30396_2_gram4_right := by decide +kernel

private def box30396_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_gram4_left.bind (run row30396Orientation.signs 24 0xa273a263726376a1a3616180713072b9a3b79286b29576a38093926382639063ba43b3927132a3613260316021606120))).map Grid.toRows)
private def box30396_2_gram5_run0 : Option (Grid 12) := box30396_2_gram5_run0Rows.map Grid.ofRows
private theorem box30396_2_gram5_run0_eq : (box30396_2_gram4_left.bind (run row30396Orientation.signs 24 0xa273a263726376a1a3616180713072b9a3b79286b29576a38093926382639063ba43b3927132a3613260316021606120)) = box30396_2_gram5_run0 := by decide +kernel

private theorem box30396_2_gram5_run : box30396_2_gram4_left.bind (run row30396Orientation.signs 24 0xa273a263726376a1a3616180713072b9a3b79286b29576a38093926382639063ba43b3927132a3613260316021606120) = box30396_2_gram5_run0 :=
  box30396_2_gram5_run0_eq

def box30396_2_gram5 : Tree 12 := .close 24 0xa273a263726376a1a3616180713072b9a3b79286b29576a38093926382639063ba43b3927132a3613260316021606120
private theorem box30396_2_gram5_checked : box30396_2_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box30396_2_gram5_run (by decide +kernel)

private def box30396_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_2_gram4_right.bind (run row30396Orientation.signs 18 0x726376a1326071306120312072b992862186826371326032618032603160216076306120))).map Grid.toRows)
private def box30396_2_gram6_run0 : Option (Grid 12) := box30396_2_gram6_run0Rows.map Grid.ofRows
private theorem box30396_2_gram6_run0_eq : (box30396_2_gram4_right.bind (run row30396Orientation.signs 18 0x726376a1326071306120312072b992862186826371326032618032603160216076306120)) = box30396_2_gram6_run0 := by decide +kernel

private theorem box30396_2_gram6_run : box30396_2_gram4_right.bind (run row30396Orientation.signs 18 0x726376a1326071306120312072b992862186826371326032618032603160216076306120) = box30396_2_gram6_run0 :=
  box30396_2_gram6_run0_eq

def box30396_2_gram6 : Tree 12 := .close 18 0x726376a1326071306120312072b992862186826371326032618032603160216076306120
private theorem box30396_2_gram6_checked : box30396_2_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30396_2_gram6_run (by decide +kernel)

def box30396_2_gram4 : Tree 12 := .split 23 0xb2959286218670958263509250626180326072b99286809382639063659260323260612090868293806360323260 0 6 (86526420536488) box30396_2_gram5 box30396_2_gram6
private theorem box30396_2_gram4_checked : box30396_2_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_2_gram4_run box30396_2_gram4_left_eq box30396_2_gram4_right_eq box30396_2_gram5_checked box30396_2_gram6_checked

def box30396_2_gram0 : Tree 12 := .split 8 0x6032326075b943a8a984a3847263a063 0 6 (67433158844433) box30396_2_gram1 box30396_2_gram4
private theorem box30396_2_gram0_checked : box30396_2_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_2_start = true :=
  Tree.checkToFrom_split_eq box30396_2_gram0_run box30396_2_gram0_left_eq box30396_2_gram0_right_eq box30396_2_gram1_checked box30396_2_gram4_checked

def box30396_2 : CoherenceTree 12 := .box box30396_2_gram0

theorem box30396_2_checked : box30396_2.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30396_2_gram0)
    box30396_2_start_eq box30396_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

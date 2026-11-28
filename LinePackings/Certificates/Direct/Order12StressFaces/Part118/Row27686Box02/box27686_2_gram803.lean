module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram803_run : box27686_2_gram787_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram787_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram787_right

private def box27686_2_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram787_right 0 0 1 7 (-33610235685000) false).map Grid.toRows)
private def box27686_2_gram803_left : Option (Grid 12) := box27686_2_gram803_leftRows.map Grid.ofRows
private theorem box27686_2_gram803_left_eq : splitChild? row27686Orientation.signs box27686_2_gram787_right 0 0 1 7 (-33610235685000) false = box27686_2_gram803_left := by decide +kernel

private def box27686_2_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram787_right 0 0 1 7 (-33610235685000) true).map Grid.toRows)
private def box27686_2_gram803_right : Option (Grid 12) := box27686_2_gram803_rightRows.map Grid.ofRows
private theorem box27686_2_gram803_right_eq : splitChild? row27686Orientation.signs box27686_2_gram787_right 0 0 1 7 (-33610235685000) true = box27686_2_gram803_right := by decide +kernel

private def box27686_2_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram803_left.bind (run row27686Orientation.signs 32 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a1408184718741849091748193978391738173807387a14081847187418490984091749783817380734081874184909840408184718490807387a184a1408154718490984084a78173807387a175a1a47187317031))).map Grid.toRows)
private def box27686_2_gram804_run0 : Option (Grid 12) := box27686_2_gram804_run0Rows.map Grid.ofRows
private theorem box27686_2_gram804_run0_eq : (box27686_2_gram803_left.bind (run row27686Orientation.signs 32 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a1408184718741849091748193978391738173807387a14081847187418490984091749783817380734081874184909840408184718490807387a184a1408154718490984084a78173807387a175a1a47187317031)) = box27686_2_gram804_run0 := by decide +kernel

private def box27686_2_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram804_run0.bind (run row27686Orientation.signs 32 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a14081847187418490917481939783917381738073))).map Grid.toRows)
private def box27686_2_gram804_run32 : Option (Grid 12) := box27686_2_gram804_run32Rows.map Grid.ofRows
private theorem box27686_2_gram804_run32_eq : (box27686_2_gram804_run0.bind (run row27686Orientation.signs 32 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a14081847187418490917481939783917381738073)) = box27686_2_gram804_run32 := by decide +kernel

private def box27686_2_gram804_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram804_run32.bind (run row27686Orientation.signs 32 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a14081847187418490984091748193978381738073))).map Grid.toRows)
private def box27686_2_gram804_run64 : Option (Grid 12) := box27686_2_gram804_run64Rows.map Grid.ofRows
private theorem box27686_2_gram804_run64_eq : (box27686_2_gram804_run32.bind (run row27686Orientation.signs 32 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a14081847187418490984091748193978381738073)) = box27686_2_gram804_run64 := by decide +kernel

private def box27686_2_gram804_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram804_run64.bind (run row27686Orientation.signs 21 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1))).map Grid.toRows)
private def box27686_2_gram804_run96 : Option (Grid 12) := box27686_2_gram804_run96Rows.map Grid.ofRows
private theorem box27686_2_gram804_run96_eq : (box27686_2_gram804_run64.bind (run row27686Orientation.signs 21 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1)) = box27686_2_gram804_run96 := by decide +kernel

private theorem box27686_2_gram804_run : box27686_2_gram803_left.bind (run row27686Orientation.signs 117 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a1408184718741849091748193978391738173807387a14081847187418490984091749783817380734081874184909840408184718490807387a184a1408154718490984084a78173807387a175a1a47187317031) = box27686_2_gram804_run96 :=
  run_from_eq row27686Orientation.signs 32 85 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a1408184718741849091748193978391738173807387a14081847187418490984091749783817380734081874184909840408184718490807387a184a1408154718490984084a78173807387a175a1a47187317031 box27686_2_gram804_run0_eq (run_from_eq row27686Orientation.signs 32 53 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a14081847187418490917481939783917381738073 box27686_2_gram804_run32_eq (run_from_eq row27686Orientation.signs 32 21 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a14081847187418490984091748193978381738073 box27686_2_gram804_run64_eq (box27686_2_gram804_run96_eq)))

private def box27686_2_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram804_run96 0 0 3 7 (119430307908637) false).map Grid.toRows)
private def box27686_2_gram804_left : Option (Grid 12) := box27686_2_gram804_leftRows.map Grid.ofRows
private theorem box27686_2_gram804_left_eq : splitChild? row27686Orientation.signs box27686_2_gram804_run96 0 0 3 7 (119430307908637) false = box27686_2_gram804_left := by decide +kernel

private def box27686_2_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram804_run96 0 0 3 7 (119430307908637) true).map Grid.toRows)
private def box27686_2_gram804_right : Option (Grid 12) := box27686_2_gram804_rightRows.map Grid.ofRows
private theorem box27686_2_gram804_right_eq : splitChild? row27686Orientation.signs box27686_2_gram804_run96 0 0 3 7 (119430307908637) true = box27686_2_gram804_right := by decide +kernel

private def box27686_2_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram804_left.bind (run row27686Orientation.signs 9 0x7183817387a18193918391749783817387a1))).map Grid.toRows)
private def box27686_2_gram805_run0 : Option (Grid 12) := box27686_2_gram805_run0Rows.map Grid.ofRows
private theorem box27686_2_gram805_run0_eq : (box27686_2_gram804_left.bind (run row27686Orientation.signs 9 0x7183817387a18193918391749783817387a1)) = box27686_2_gram805_run0 := by decide +kernel

private theorem box27686_2_gram805_run : box27686_2_gram804_left.bind (run row27686Orientation.signs 9 0x7183817387a18193918391749783817387a1) = box27686_2_gram805_run0 :=
  box27686_2_gram805_run0_eq

def box27686_2_gram805 : Tree 12 := .close 9 0x7183817387a18193918391749783817387a1
private theorem box27686_2_gram805_checked : box27686_2_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram804_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram805_run (by decide +kernel)

private def box27686_2_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram804_right.bind (run row27686Orientation.signs 32 0xb094b453b562b06252a14391b481b2814081847154718271527153415431903160218490218082404230b398b19884a743a782a742a732a7b197a487a38771849174b7938193978391839083827381738073607287a1b7814081847187317031849032709840))).map Grid.toRows)
private def box27686_2_gram806_run0 : Option (Grid 12) := box27686_2_gram806_run0Rows.map Grid.ofRows
private theorem box27686_2_gram806_run0_eq : (box27686_2_gram804_right.bind (run row27686Orientation.signs 32 0xb094b453b562b06252a14391b481b2814081847154718271527153415431903160218490218082404230b398b19884a743a782a742a732a7b197a487a38771849174b7938193978391839083827381738073607287a1b7814081847187317031849032709840)) = box27686_2_gram806_run0 := by decide +kernel

private def box27686_2_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram806_run0.bind (run row27686Orientation.signs 19 0xb094b453b562b06252a14391b481b28140818471547182715271534154319031602184902180))).map Grid.toRows)
private def box27686_2_gram806_run32 : Option (Grid 12) := box27686_2_gram806_run32Rows.map Grid.ofRows
private theorem box27686_2_gram806_run32_eq : (box27686_2_gram806_run0.bind (run row27686Orientation.signs 19 0xb094b453b562b06252a14391b481b28140818471547182715271534154319031602184902180)) = box27686_2_gram806_run32 := by decide +kernel

private theorem box27686_2_gram806_run : box27686_2_gram804_right.bind (run row27686Orientation.signs 51 0xb094b453b562b06252a14391b481b2814081847154718271527153415431903160218490218082404230b398b19884a743a782a742a732a7b197a487a38771849174b7938193978391839083827381738073607287a1b7814081847187317031849032709840) = box27686_2_gram806_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb094b453b562b06252a14391b481b2814081847154718271527153415431903160218490218082404230b398b19884a743a782a742a732a7b197a487a38771849174b7938193978391839083827381738073607287a1b7814081847187317031849032709840 box27686_2_gram806_run0_eq (box27686_2_gram806_run32_eq)

def box27686_2_gram806 : Tree 12 := .close 51 0xb094b453b562b06252a14391b481b2814081847154718271527153415431903160218490218082404230b398b19884a743a782a742a732a7b197a487a38771849174b7938193978391839083827381738073607287a1b7814081847187317031849032709840
private theorem box27686_2_gram806_checked : box27686_2_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram804_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram806_run (by decide +kernel)

def box27686_2_gram804 : Tree 12 := .split 117 0xb3987084917481939783b1838173807387a140818471874184909840b3989174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a1408184718741849098409174819397838173807387a140818471874184909174819397838173807387a1408184718741849091748193978391738173807387a14081847187418490984091749783817380734081874184909840408184718490807387a184a1408154718490984084a78173807387a175a1a47187317031 3 7 (119430307908637) box27686_2_gram805 box27686_2_gram806
private theorem box27686_2_gram804_checked : box27686_2_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram803_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram804_run box27686_2_gram804_left_eq box27686_2_gram804_right_eq box27686_2_gram805_checked box27686_2_gram806_checked

private def box27686_2_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram803_right.bind (run row27686Orientation.signs 5 0xa273327075a1a4717031))).map Grid.toRows)
private def box27686_2_gram807_run0 : Option (Grid 12) := box27686_2_gram807_run0Rows.map Grid.ofRows
private theorem box27686_2_gram807_run0_eq : (box27686_2_gram803_right.bind (run row27686Orientation.signs 5 0xa273327075a1a4717031)) = box27686_2_gram807_run0 := by decide +kernel

private theorem box27686_2_gram807_run : box27686_2_gram803_right.bind (run row27686Orientation.signs 5 0xa273327075a1a4717031) = box27686_2_gram807_run0 :=
  box27686_2_gram807_run0_eq

private def box27686_2_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram807_run0 0 0 3 7 (119430307908637) false).map Grid.toRows)
private def box27686_2_gram807_left : Option (Grid 12) := box27686_2_gram807_leftRows.map Grid.ofRows
private theorem box27686_2_gram807_left_eq : splitChild? row27686Orientation.signs box27686_2_gram807_run0 0 0 3 7 (119430307908637) false = box27686_2_gram807_left := by decide +kernel

private def box27686_2_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram807_run0 0 0 3 7 (119430307908637) true).map Grid.toRows)
private def box27686_2_gram807_right : Option (Grid 12) := box27686_2_gram807_rightRows.map Grid.ofRows
private theorem box27686_2_gram807_right_eq : splitChild? row27686Orientation.signs box27686_2_gram807_run0 0 0 3 7 (119430307908637) true = box27686_2_gram807_right := by decide +kernel

private def box27686_2_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram807_left.bind (run row27686Orientation.signs 5 0xa27332709230a3717031))).map Grid.toRows)
private def box27686_2_gram808_run0 : Option (Grid 12) := box27686_2_gram808_run0Rows.map Grid.ofRows
private theorem box27686_2_gram808_run0_eq : (box27686_2_gram807_left.bind (run row27686Orientation.signs 5 0xa27332709230a3717031)) = box27686_2_gram808_run0 := by decide +kernel

private theorem box27686_2_gram808_run : box27686_2_gram807_left.bind (run row27686Orientation.signs 5 0xa27332709230a3717031) = box27686_2_gram808_run0 :=
  box27686_2_gram808_run0_eq

private def box27686_2_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram808_run0 0 0 1 10 (97657554191196) false).map Grid.toRows)
private def box27686_2_gram808_left : Option (Grid 12) := box27686_2_gram808_leftRows.map Grid.ofRows
private theorem box27686_2_gram808_left_eq : splitChild? row27686Orientation.signs box27686_2_gram808_run0 0 0 1 10 (97657554191196) false = box27686_2_gram808_left := by decide +kernel

private def box27686_2_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram808_run0 0 0 1 10 (97657554191196) true).map Grid.toRows)
private def box27686_2_gram808_right : Option (Grid 12) := box27686_2_gram808_rightRows.map Grid.ofRows
private theorem box27686_2_gram808_right_eq : splitChild? row27686Orientation.signs box27686_2_gram808_run0 0 0 1 10 (97657554191196) true = box27686_2_gram808_right := by decide +kernel

private def box27686_2_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram808_left.bind (run row27686Orientation.signs 4 0x403143a7817387a1))).map Grid.toRows)
private def box27686_2_gram809_run0 : Option (Grid 12) := box27686_2_gram809_run0Rows.map Grid.ofRows
private theorem box27686_2_gram809_run0_eq : (box27686_2_gram808_left.bind (run row27686Orientation.signs 4 0x403143a7817387a1)) = box27686_2_gram809_run0 := by decide +kernel

private theorem box27686_2_gram809_run : box27686_2_gram808_left.bind (run row27686Orientation.signs 4 0x403143a7817387a1) = box27686_2_gram809_run0 :=
  box27686_2_gram809_run0_eq

private def box27686_2_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram809_run0 0 0 1 7 (-24145484957320) false).map Grid.toRows)
private def box27686_2_gram809_left : Option (Grid 12) := box27686_2_gram809_leftRows.map Grid.ofRows
private theorem box27686_2_gram809_left_eq : splitChild? row27686Orientation.signs box27686_2_gram809_run0 0 0 1 7 (-24145484957320) false = box27686_2_gram809_left := by decide +kernel

private def box27686_2_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram809_run0 0 0 1 7 (-24145484957320) true).map Grid.toRows)
private def box27686_2_gram809_right : Option (Grid 12) := box27686_2_gram809_rightRows.map Grid.ofRows
private theorem box27686_2_gram809_right_eq : splitChild? row27686Orientation.signs box27686_2_gram809_run0 0 0 1 7 (-24145484957320) true = box27686_2_gram809_right := by decide +kernel

private def box27686_2_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram809_left.bind (run row27686Orientation.signs 32 0x8760762086b960a996b8a685807396728571a05187418541503192a08490a980a9409840864081738073975364536472607287a142a140818471547153714371a2717651954184a021a084909830632043a797838173a073807350739143a072607287a175a154a19871a471a371637197317031))).map Grid.toRows)
private def box27686_2_gram810_run0 : Option (Grid 12) := box27686_2_gram810_run0Rows.map Grid.ofRows
private theorem box27686_2_gram810_run0_eq : (box27686_2_gram809_left.bind (run row27686Orientation.signs 32 0x8760762086b960a996b8a685807396728571a05187418541503192a08490a980a9409840864081738073975364536472607287a142a140818471547153714371a2717651954184a021a084909830632043a797838173a073807350739143a072607287a175a154a19871a471a371637197317031)) = box27686_2_gram810_run0 := by decide +kernel

private def box27686_2_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram810_run0.bind (run row27686Orientation.signs 26 0x8760762086b960a996b8a685807396728571a05187418541503192a08490a980a9409840864081738073975364536472607287a1))).map Grid.toRows)
private def box27686_2_gram810_run32 : Option (Grid 12) := box27686_2_gram810_run32Rows.map Grid.ofRows
private theorem box27686_2_gram810_run32_eq : (box27686_2_gram810_run0.bind (run row27686Orientation.signs 26 0x8760762086b960a996b8a685807396728571a05187418541503192a08490a980a9409840864081738073975364536472607287a1)) = box27686_2_gram810_run32 := by decide +kernel

private theorem box27686_2_gram810_run : box27686_2_gram809_left.bind (run row27686Orientation.signs 58 0x8760762086b960a996b8a685807396728571a05187418541503192a08490a980a9409840864081738073975364536472607287a142a140818471547153714371a2717651954184a021a084909830632043a797838173a073807350739143a072607287a175a154a19871a471a371637197317031) = box27686_2_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8760762086b960a996b8a685807396728571a05187418541503192a08490a980a9409840864081738073975364536472607287a142a140818471547153714371a2717651954184a021a084909830632043a797838173a073807350739143a072607287a175a154a19871a471a371637197317031 box27686_2_gram810_run0_eq (box27686_2_gram810_run32_eq)

def box27686_2_gram810 : Tree 12 := .close 58 0x8760762086b960a996b8a685807396728571a05187418541503192a08490a980a9409840864081738073975364536472607287a142a140818471547153714371a2717651954184a021a084909830632043a797838173a073807350739143a072607287a175a154a19871a471a371637197317031
private theorem box27686_2_gram810_checked : box27686_2_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram809_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram810_run (by decide +kernel)

private def box27686_2_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram809_right.bind (run row27686Orientation.signs 27 0x8176617576212130321021a761a5a653635287a152a1a271527121306320321021a760725371a2717651213032a721a775a1a3717031))).map Grid.toRows)
private def box27686_2_gram811_run0 : Option (Grid 12) := box27686_2_gram811_run0Rows.map Grid.ofRows
private theorem box27686_2_gram811_run0_eq : (box27686_2_gram809_right.bind (run row27686Orientation.signs 27 0x8176617576212130321021a761a5a653635287a152a1a271527121306320321021a760725371a2717651213032a721a775a1a3717031)) = box27686_2_gram811_run0 := by decide +kernel

private theorem box27686_2_gram811_run : box27686_2_gram809_right.bind (run row27686Orientation.signs 27 0x8176617576212130321021a761a5a653635287a152a1a271527121306320321021a760725371a2717651213032a721a775a1a3717031) = box27686_2_gram811_run0 :=
  box27686_2_gram811_run0_eq

def box27686_2_gram811 : Tree 12 := .close 27 0x8176617576212130321021a761a5a653635287a152a1a271527121306320321021a760725371a2717651213032a721a775a1a3717031
private theorem box27686_2_gram811_checked : box27686_2_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram809_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram811_run (by decide +kernel)

def box27686_2_gram809 : Tree 12 := .split 4 0x403143a7817387a1 1 7 (-24145484957320) box27686_2_gram810 box27686_2_gram811
private theorem box27686_2_gram809_checked : box27686_2_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram809_run box27686_2_gram809_left_eq box27686_2_gram809_right_eq box27686_2_gram810_checked box27686_2_gram811_checked

private def box27686_2_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram808_right.bind (run row27686Orientation.signs 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371))).map Grid.toRows)
private def box27686_2_gram812_run0 : Option (Grid 12) := box27686_2_gram812_run0Rows.map Grid.ofRows
private theorem box27686_2_gram812_run0_eq : (box27686_2_gram808_right.bind (run row27686Orientation.signs 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371)) = box27686_2_gram812_run0 := by decide +kernel

private theorem box27686_2_gram812_run : box27686_2_gram808_right.bind (run row27686Orientation.signs 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371) = box27686_2_gram812_run0 :=
  box27686_2_gram812_run0_eq

def box27686_2_gram812 : Tree 12 := .close 29 0x8176617587a3a3727621a3212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371
private theorem box27686_2_gram812_checked : box27686_2_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram808_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram812_run (by decide +kernel)

def box27686_2_gram808 : Tree 12 := .split 5 0xa27332709230a3717031 1 10 (97657554191196) box27686_2_gram809 box27686_2_gram812
private theorem box27686_2_gram808_checked : box27686_2_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram807_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram808_run box27686_2_gram808_left_eq box27686_2_gram808_right_eq box27686_2_gram809_checked box27686_2_gram812_checked

private def box27686_2_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram807_right.bind (run row27686Orientation.signs 32 0x64909680648086b964b996b898b696758671957164717621602184a0849061a59783914376a24031a621983021306120321043a721a7a0738073a2712130321021a787a1a2712130321021a7a271213032a7a0726072a37187317031))).map Grid.toRows)
private def box27686_2_gram813_run0 : Option (Grid 12) := box27686_2_gram813_run0Rows.map Grid.ofRows
private theorem box27686_2_gram813_run0_eq : (box27686_2_gram807_right.bind (run row27686Orientation.signs 32 0x64909680648086b964b996b898b696758671957164717621602184a0849061a59783914376a24031a621983021306120321043a721a7a0738073a2712130321021a787a1a2712130321021a7a271213032a7a0726072a37187317031)) = box27686_2_gram813_run0 := by decide +kernel

private def box27686_2_gram813_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram813_run0.bind (run row27686Orientation.signs 14 0x64909680648086b964b996b898b696758671957164717621602184a0))).map Grid.toRows)
private def box27686_2_gram813_run32 : Option (Grid 12) := box27686_2_gram813_run32Rows.map Grid.ofRows
private theorem box27686_2_gram813_run32_eq : (box27686_2_gram813_run0.bind (run row27686Orientation.signs 14 0x64909680648086b964b996b898b696758671957164717621602184a0)) = box27686_2_gram813_run32 := by decide +kernel

private theorem box27686_2_gram813_run : box27686_2_gram807_right.bind (run row27686Orientation.signs 46 0x64909680648086b964b996b898b696758671957164717621602184a0849061a59783914376a24031a621983021306120321043a721a7a0738073a2712130321021a787a1a2712130321021a7a271213032a7a0726072a37187317031) = box27686_2_gram813_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x64909680648086b964b996b898b696758671957164717621602184a0849061a59783914376a24031a621983021306120321043a721a7a0738073a2712130321021a787a1a2712130321021a7a271213032a7a0726072a37187317031 box27686_2_gram813_run0_eq (box27686_2_gram813_run32_eq)

def box27686_2_gram813 : Tree 12 := .close 46 0x64909680648086b964b996b898b696758671957164717621602184a0849061a59783914376a24031a621983021306120321043a721a7a0738073a2712130321021a787a1a2712130321021a7a271213032a7a0726072a37187317031
private theorem box27686_2_gram813_checked : box27686_2_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram807_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram813_run (by decide +kernel)

def box27686_2_gram807 : Tree 12 := .split 5 0xa273327075a1a4717031 3 7 (119430307908637) box27686_2_gram808 box27686_2_gram813
private theorem box27686_2_gram807_checked : box27686_2_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram803_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram807_run box27686_2_gram807_left_eq box27686_2_gram807_right_eq box27686_2_gram808_checked box27686_2_gram813_checked

def box27686_2_gram803 : Tree 12 := .split 0 0x0 1 7 (-33610235685000) box27686_2_gram804 box27686_2_gram807
theorem box27686_2_gram803_checked : box27686_2_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram787_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram803_run box27686_2_gram803_left_eq box27686_2_gram803_right_eq box27686_2_gram804_checked box27686_2_gram807_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

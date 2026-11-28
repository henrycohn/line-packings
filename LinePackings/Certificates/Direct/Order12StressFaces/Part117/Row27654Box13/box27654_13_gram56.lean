module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box13.Bounds

/-! # Gram checks for row 27654 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram36_right.bind (run row27654Orientation.signs 2 0xb1747351))).map Grid.toRows)
private def box27654_13_gram56_run0 : Option (Grid 12) := box27654_13_gram56_run0Rows.map Grid.ofRows
private theorem box27654_13_gram56_run0_eq : (box27654_13_gram36_right.bind (run row27654Orientation.signs 2 0xb1747351)) = box27654_13_gram56_run0 := by decide +kernel

private theorem box27654_13_gram56_run : box27654_13_gram36_right.bind (run row27654Orientation.signs 2 0xb1747351) = box27654_13_gram56_run0 :=
  box27654_13_gram56_run0_eq

private def box27654_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram56_run0 0 0 0 7 (109218515763106) false).map Grid.toRows)
private def box27654_13_gram56_left : Option (Grid 12) := box27654_13_gram56_leftRows.map Grid.ofRows
private theorem box27654_13_gram56_left_eq : splitChild? row27654Orientation.signs box27654_13_gram56_run0 0 0 0 7 (109218515763106) false = box27654_13_gram56_left := by decide +kernel

private def box27654_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram56_run0 0 0 0 7 (109218515763106) true).map Grid.toRows)
private def box27654_13_gram56_right : Option (Grid 12) := box27654_13_gram56_rightRows.map Grid.ofRows
private theorem box27654_13_gram56_right_eq : splitChild? row27654Orientation.signs box27654_13_gram56_run0 0 0 0 7 (109218515763106) true = box27654_13_gram56_right := by decide +kernel

private def box27654_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram56_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787208072))).map Grid.toRows)
private def box27654_13_gram57_run0 : Option (Grid 12) := box27654_13_gram57_run0Rows.map Grid.ofRows
private theorem box27654_13_gram57_run0_eq : (box27654_13_gram56_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787208072)) = box27654_13_gram57_run0 := by decide +kernel

private theorem box27654_13_gram57_run : box27654_13_gram56_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787208072) = box27654_13_gram57_run0 :=
  box27654_13_gram57_run0_eq

private def box27654_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram57_run0 0 0 1 7 (-71028374999432) false).map Grid.toRows)
private def box27654_13_gram57_left : Option (Grid 12) := box27654_13_gram57_leftRows.map Grid.ofRows
private theorem box27654_13_gram57_left_eq : splitChild? row27654Orientation.signs box27654_13_gram57_run0 0 0 1 7 (-71028374999432) false = box27654_13_gram57_left := by decide +kernel

private def box27654_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram57_run0 0 0 1 7 (-71028374999432) true).map Grid.toRows)
private def box27654_13_gram57_right : Option (Grid 12) := box27654_13_gram57_rightRows.map Grid.ofRows
private theorem box27654_13_gram57_right_eq : splitChild? row27654Orientation.signs box27654_13_gram57_run0 0 0 1 7 (-71028374999432) true = box27654_13_gram57_right := by decide +kernel

private def box27654_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram57_left.bind (run row27654Orientation.signs 32 0xa095a0b4b0848493807390534371a4519841872184b098604350a1509540914073105310b0a5a09521748493a052605284325071734142704350b54095404310b074507454715071407132707310))).map Grid.toRows)
private def box27654_13_gram58_run0 : Option (Grid 12) := box27654_13_gram58_run0Rows.map Grid.ofRows
private theorem box27654_13_gram58_run0_eq : (box27654_13_gram57_left.bind (run row27654Orientation.signs 32 0xa095a0b4b0848493807390534371a4519841872184b098604350a1509540914073105310b0a5a09521748493a052605284325071734142704350b54095404310b074507454715071407132707310)) = box27654_13_gram58_run0 := by decide +kernel

private def box27654_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram58_run0.bind (run row27654Orientation.signs 7 0xa095a0b4b0848493807390534371))).map Grid.toRows)
private def box27654_13_gram58_run32 : Option (Grid 12) := box27654_13_gram58_run32Rows.map Grid.ofRows
private theorem box27654_13_gram58_run32_eq : (box27654_13_gram58_run0.bind (run row27654Orientation.signs 7 0xa095a0b4b0848493807390534371)) = box27654_13_gram58_run32 := by decide +kernel

private theorem box27654_13_gram58_run : box27654_13_gram57_left.bind (run row27654Orientation.signs 39 0xa095a0b4b0848493807390534371a4519841872184b098604350a1509540914073105310b0a5a09521748493a052605284325071734142704350b54095404310b074507454715071407132707310) = box27654_13_gram58_run32 :=
  run_from_eq row27654Orientation.signs 32 7 0xa095a0b4b0848493807390534371a4519841872184b098604350a1509540914073105310b0a5a09521748493a052605284325071734142704350b54095404310b074507454715071407132707310 box27654_13_gram58_run0_eq (box27654_13_gram58_run32_eq)

def box27654_13_gram58 : Tree 12 := .close 39 0xa095a0b4b0848493807390534371a4519841872184b098604350a1509540914073105310b0a5a09521748493a052605284325071734142704350b54095404310b074507454715071407132707310
private theorem box27654_13_gram58_checked : box27654_13_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram58_run (by decide +kernel)

private def box27654_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram57_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_13_gram59_run0 : Option (Grid 12) := box27654_13_gram59_run0Rows.map Grid.ofRows
private theorem box27654_13_gram59_run0_eq : (box27654_13_gram57_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_13_gram59_run0 := by decide +kernel

private theorem box27654_13_gram59_run : box27654_13_gram57_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_13_gram59_run0 :=
  box27654_13_gram59_run0_eq

def box27654_13_gram59 : Tree 12 := .close 1 0x5471
private theorem box27654_13_gram59_checked : box27654_13_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram59_run (by decide +kernel)

def box27654_13_gram57 : Tree 12 := .split 5 0xb07242b7b28787208072 1 7 (-71028374999432) box27654_13_gram58 box27654_13_gram59
private theorem box27654_13_gram57_checked : box27654_13_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram57_run box27654_13_gram57_left_eq box27654_13_gram57_right_eq box27654_13_gram58_checked box27654_13_gram59_checked

private theorem box27654_13_gram60_run : box27654_13_gram56_right.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram56_right :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram56_right

private def box27654_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram56_right 0 0 1 7 (-71028374999432) false).map Grid.toRows)
private def box27654_13_gram60_left : Option (Grid 12) := box27654_13_gram60_leftRows.map Grid.ofRows
private theorem box27654_13_gram60_left_eq : splitChild? row27654Orientation.signs box27654_13_gram56_right 0 0 1 7 (-71028374999432) false = box27654_13_gram60_left := by decide +kernel

private def box27654_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram56_right 0 0 1 7 (-71028374999432) true).map Grid.toRows)
private def box27654_13_gram60_right : Option (Grid 12) := box27654_13_gram60_rightRows.map Grid.ofRows
private theorem box27654_13_gram60_right_eq : splitChild? row27654Orientation.signs box27654_13_gram56_right 0 0 1 7 (-71028374999432) true = box27654_13_gram60_right := by decide +kernel

private def box27654_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram60_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_13_gram61_run0 : Option (Grid 12) := box27654_13_gram61_run0Rows.map Grid.ofRows
private theorem box27654_13_gram61_run0_eq : (box27654_13_gram60_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_13_gram61_run0 := by decide +kernel

private theorem box27654_13_gram61_run : box27654_13_gram60_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_13_gram61_run0 :=
  box27654_13_gram61_run0_eq

private def box27654_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram61_run0 0 0 0 7 (114258242827143) false).map Grid.toRows)
private def box27654_13_gram61_left : Option (Grid 12) := box27654_13_gram61_leftRows.map Grid.ofRows
private theorem box27654_13_gram61_left_eq : splitChild? row27654Orientation.signs box27654_13_gram61_run0 0 0 0 7 (114258242827143) false = box27654_13_gram61_left := by decide +kernel

private def box27654_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram61_run0 0 0 0 7 (114258242827143) true).map Grid.toRows)
private def box27654_13_gram61_right : Option (Grid 12) := box27654_13_gram61_rightRows.map Grid.ofRows
private theorem box27654_13_gram61_right_eq : splitChild? row27654Orientation.signs box27654_13_gram61_run0 0 0 0 7 (114258242827143) true = box27654_13_gram61_right := by decide +kernel

private theorem box27654_13_gram62_run : box27654_13_gram61_left.bind (run row27654Orientation.signs 0 0x0) = box27654_13_gram61_left :=
  run_from_zero row27654Orientation.signs 0 box27654_13_gram61_left

private def box27654_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram61_left 0 0 1 7 (-75362983289142) false).map Grid.toRows)
private def box27654_13_gram62_left : Option (Grid 12) := box27654_13_gram62_leftRows.map Grid.ofRows
private theorem box27654_13_gram62_left_eq : splitChild? row27654Orientation.signs box27654_13_gram61_left 0 0 1 7 (-75362983289142) false = box27654_13_gram62_left := by decide +kernel

private def box27654_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram61_left 0 0 1 7 (-75362983289142) true).map Grid.toRows)
private def box27654_13_gram62_right : Option (Grid 12) := box27654_13_gram62_rightRows.map Grid.ofRows
private theorem box27654_13_gram62_right_eq : splitChild? row27654Orientation.signs box27654_13_gram61_left 0 0 1 7 (-75362983289142) true = box27654_13_gram62_right := by decide +kernel

private def box27654_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram62_left.bind (run row27654Orientation.signs 1 0x5071))).map Grid.toRows)
private def box27654_13_gram63_run0 : Option (Grid 12) := box27654_13_gram63_run0Rows.map Grid.ofRows
private theorem box27654_13_gram63_run0_eq : (box27654_13_gram62_left.bind (run row27654Orientation.signs 1 0x5071)) = box27654_13_gram63_run0 := by decide +kernel

private theorem box27654_13_gram63_run : box27654_13_gram62_left.bind (run row27654Orientation.signs 1 0x5071) = box27654_13_gram63_run0 :=
  box27654_13_gram63_run0_eq

private def box27654_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram63_run0 0 0 0 7 (111738379295124) false).map Grid.toRows)
private def box27654_13_gram63_left : Option (Grid 12) := box27654_13_gram63_leftRows.map Grid.ofRows
private theorem box27654_13_gram63_left_eq : splitChild? row27654Orientation.signs box27654_13_gram63_run0 0 0 0 7 (111738379295124) false = box27654_13_gram63_left := by decide +kernel

private def box27654_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram63_run0 0 0 0 7 (111738379295124) true).map Grid.toRows)
private def box27654_13_gram63_right : Option (Grid 12) := box27654_13_gram63_rightRows.map Grid.ofRows
private theorem box27654_13_gram63_right_eq : splitChild? row27654Orientation.signs box27654_13_gram63_run0 0 0 0 7 (111738379295124) true = box27654_13_gram63_right := by decide +kernel

private def box27654_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram63_left.bind (run row27654Orientation.signs 22 0xa095a0b4b08484939053b0729852b2715271507153418521a021802121704350925021509540431050744071))).map Grid.toRows)
private def box27654_13_gram64_run0 : Option (Grid 12) := box27654_13_gram64_run0Rows.map Grid.ofRows
private theorem box27654_13_gram64_run0_eq : (box27654_13_gram63_left.bind (run row27654Orientation.signs 22 0xa095a0b4b08484939053b0729852b2715271507153418521a021802121704350925021509540431050744071)) = box27654_13_gram64_run0 := by decide +kernel

private theorem box27654_13_gram64_run : box27654_13_gram63_left.bind (run row27654Orientation.signs 22 0xa095a0b4b08484939053b0729852b2715271507153418521a021802121704350925021509540431050744071) = box27654_13_gram64_run0 :=
  box27654_13_gram64_run0_eq

def box27654_13_gram64 : Tree 12 := .close 22 0xa095a0b4b08484939053b0729852b2715271507153418521a021802121704350925021509540431050744071
private theorem box27654_13_gram64_checked : box27654_13_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram64_run (by decide +kernel)

private def box27654_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram63_right.bind (run row27654Orientation.signs 3 0x435095405071))).map Grid.toRows)
private def box27654_13_gram65_run0 : Option (Grid 12) := box27654_13_gram65_run0Rows.map Grid.ofRows
private theorem box27654_13_gram65_run0_eq : (box27654_13_gram63_right.bind (run row27654Orientation.signs 3 0x435095405071)) = box27654_13_gram65_run0 := by decide +kernel

private theorem box27654_13_gram65_run : box27654_13_gram63_right.bind (run row27654Orientation.signs 3 0x435095405071) = box27654_13_gram65_run0 :=
  box27654_13_gram65_run0_eq

private def box27654_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram65_run0 0 0 1 7 (-77530287433997) false).map Grid.toRows)
private def box27654_13_gram65_left : Option (Grid 12) := box27654_13_gram65_leftRows.map Grid.ofRows
private theorem box27654_13_gram65_left_eq : splitChild? row27654Orientation.signs box27654_13_gram65_run0 0 0 1 7 (-77530287433997) false = box27654_13_gram65_left := by decide +kernel

private def box27654_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram65_run0 0 0 1 7 (-77530287433997) true).map Grid.toRows)
private def box27654_13_gram65_right : Option (Grid 12) := box27654_13_gram65_rightRows.map Grid.ofRows
private theorem box27654_13_gram65_right_eq : splitChild? row27654Orientation.signs box27654_13_gram65_run0 0 0 1 7 (-77530287433997) true = box27654_13_gram65_right := by decide +kernel

private def box27654_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram65_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a09580758593b983905387b1b5715071b321b270b170b9409840954050b7b0a5a095b17587b084b0b9a0b5409540b0a5a095905384325341954042b7b287849390539852853254714371b07150717341327021707310))).map Grid.toRows)
private def box27654_13_gram66_run0 : Option (Grid 12) := box27654_13_gram66_run0Rows.map Grid.ofRows
private theorem box27654_13_gram66_run0_eq : (box27654_13_gram65_left.bind (run row27654Orientation.signs 32 0xb098b9a5b0a5a09580758593b983905387b1b5715071b321b270b170b9409840954050b7b0a5a095b17587b084b0b9a0b5409540b0a5a095905384325341954042b7b287849390539852853254714371b07150717341327021707310)) = box27654_13_gram66_run0 := by decide +kernel

private def box27654_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram66_run0.bind (run row27654Orientation.signs 14 0xb098b9a5b0a5a09580758593b983905387b1b5715071b321b270b170))).map Grid.toRows)
private def box27654_13_gram66_run32 : Option (Grid 12) := box27654_13_gram66_run32Rows.map Grid.ofRows
private theorem box27654_13_gram66_run32_eq : (box27654_13_gram66_run0.bind (run row27654Orientation.signs 14 0xb098b9a5b0a5a09580758593b983905387b1b5715071b321b270b170)) = box27654_13_gram66_run32 := by decide +kernel

private theorem box27654_13_gram66_run : box27654_13_gram65_left.bind (run row27654Orientation.signs 46 0xb098b9a5b0a5a09580758593b983905387b1b5715071b321b270b170b9409840954050b7b0a5a095b17587b084b0b9a0b5409540b0a5a095905384325341954042b7b287849390539852853254714371b07150717341327021707310) = box27654_13_gram66_run32 :=
  run_from_eq row27654Orientation.signs 32 14 0xb098b9a5b0a5a09580758593b983905387b1b5715071b321b270b170b9409840954050b7b0a5a095b17587b084b0b9a0b5409540b0a5a095905384325341954042b7b287849390539852853254714371b07150717341327021707310 box27654_13_gram66_run0_eq (box27654_13_gram66_run32_eq)

def box27654_13_gram66 : Tree 12 := .close 46 0xb098b9a5b0a5a09580758593b983905387b1b5715071b321b270b170b9409840954050b7b0a5a095b17587b084b0b9a0b5409540b0a5a095905384325341954042b7b287849390539852853254714371b07150717341327021707310
private theorem box27654_13_gram66_checked : box27654_13_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram66_run (by decide +kernel)

private def box27654_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram65_right.bind (run row27654Orientation.signs 19 0xa095a0b4b08484939053987191509740954091405310431050749053b0715071407187212170))).map Grid.toRows)
private def box27654_13_gram67_run0 : Option (Grid 12) := box27654_13_gram67_run0Rows.map Grid.ofRows
private theorem box27654_13_gram67_run0_eq : (box27654_13_gram65_right.bind (run row27654Orientation.signs 19 0xa095a0b4b08484939053987191509740954091405310431050749053b0715071407187212170)) = box27654_13_gram67_run0 := by decide +kernel

private theorem box27654_13_gram67_run : box27654_13_gram65_right.bind (run row27654Orientation.signs 19 0xa095a0b4b08484939053987191509740954091405310431050749053b0715071407187212170) = box27654_13_gram67_run0 :=
  box27654_13_gram67_run0_eq

def box27654_13_gram67 : Tree 12 := .close 19 0xa095a0b4b08484939053987191509740954091405310431050749053b0715071407187212170
private theorem box27654_13_gram67_checked : box27654_13_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram67_run (by decide +kernel)

def box27654_13_gram65 : Tree 12 := .split 3 0x435095405071 1 7 (-77530287433997) box27654_13_gram66 box27654_13_gram67
private theorem box27654_13_gram65_checked : box27654_13_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram63_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram65_run box27654_13_gram65_left_eq box27654_13_gram65_right_eq box27654_13_gram66_checked box27654_13_gram67_checked

def box27654_13_gram63 : Tree 12 := .split 1 0x5071 0 7 (111738379295124) box27654_13_gram64 box27654_13_gram65
private theorem box27654_13_gram63_checked : box27654_13_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram63_run box27654_13_gram63_left_eq box27654_13_gram63_right_eq box27654_13_gram64_checked box27654_13_gram65_checked

private def box27654_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram62_right.bind (run row27654Orientation.signs 25 0xa095a0b4b08484939053b0729852923185218421a02180219270427021709750435042502150954043105074547150714071))).map Grid.toRows)
private def box27654_13_gram68_run0 : Option (Grid 12) := box27654_13_gram68_run0Rows.map Grid.ofRows
private theorem box27654_13_gram68_run0_eq : (box27654_13_gram62_right.bind (run row27654Orientation.signs 25 0xa095a0b4b08484939053b0729852923185218421a02180219270427021709750435042502150954043105074547150714071)) = box27654_13_gram68_run0 := by decide +kernel

private theorem box27654_13_gram68_run : box27654_13_gram62_right.bind (run row27654Orientation.signs 25 0xa095a0b4b08484939053b0729852923185218421a02180219270427021709750435042502150954043105074547150714071) = box27654_13_gram68_run0 :=
  box27654_13_gram68_run0_eq

def box27654_13_gram68 : Tree 12 := .close 25 0xa095a0b4b08484939053b0729852923185218421a02180219270427021709750435042502150954043105074547150714071
private theorem box27654_13_gram68_checked : box27654_13_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram68_run (by decide +kernel)

def box27654_13_gram62 : Tree 12 := .split 0 0x0 1 7 (-75362983289142) box27654_13_gram63 box27654_13_gram68
private theorem box27654_13_gram62_checked : box27654_13_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram61_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram62_run box27654_13_gram62_left_eq box27654_13_gram62_right_eq box27654_13_gram63_checked box27654_13_gram68_checked

private def box27654_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram61_right.bind (run row27654Orientation.signs 2 0x95405071))).map Grid.toRows)
private def box27654_13_gram69_run0 : Option (Grid 12) := box27654_13_gram69_run0Rows.map Grid.ofRows
private theorem box27654_13_gram69_run0_eq : (box27654_13_gram61_right.bind (run row27654Orientation.signs 2 0x95405071)) = box27654_13_gram69_run0 := by decide +kernel

private theorem box27654_13_gram69_run : box27654_13_gram61_right.bind (run row27654Orientation.signs 2 0x95405071) = box27654_13_gram69_run0 :=
  box27654_13_gram69_run0_eq

private def box27654_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram69_run0 0 0 1 7 (-75362983289142) false).map Grid.toRows)
private def box27654_13_gram69_left : Option (Grid 12) := box27654_13_gram69_leftRows.map Grid.ofRows
private theorem box27654_13_gram69_left_eq : splitChild? row27654Orientation.signs box27654_13_gram69_run0 0 0 1 7 (-75362983289142) false = box27654_13_gram69_left := by decide +kernel

private def box27654_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram69_run0 0 0 1 7 (-75362983289142) true).map Grid.toRows)
private def box27654_13_gram69_right : Option (Grid 12) := box27654_13_gram69_rightRows.map Grid.ofRows
private theorem box27654_13_gram69_right_eq : splitChild? row27654Orientation.signs box27654_13_gram69_run0 0 0 1 7 (-75362983289142) true = box27654_13_gram69_right := by decide +kernel

private def box27654_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram69_left.bind (run row27654Orientation.signs 32 0x90b8b9a58094b9838471b940984087b18471b071b32184b0b9a0b270b170954050b7b0a5a095b175a0b4849390539852853287b1a4513270b170a150b5409540b0a5a0959253905384324371734132704350954042b7b2879053b5a25471b0715071872121707310))).map Grid.toRows)
private def box27654_13_gram70_run0 : Option (Grid 12) := box27654_13_gram70_run0Rows.map Grid.ofRows
private theorem box27654_13_gram70_run0_eq : (box27654_13_gram69_left.bind (run row27654Orientation.signs 32 0x90b8b9a58094b9838471b940984087b18471b071b32184b0b9a0b270b170954050b7b0a5a095b175a0b4849390539852853287b1a4513270b170a150b5409540b0a5a0959253905384324371734132704350954042b7b2879053b5a25471b0715071872121707310)) = box27654_13_gram70_run0 := by decide +kernel

private def box27654_13_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram70_run0.bind (run row27654Orientation.signs 20 0x90b8b9a58094b9838471b940984087b18471b071b32184b0b9a0b270b170954050b7b0a5a095b175))).map Grid.toRows)
private def box27654_13_gram70_run32 : Option (Grid 12) := box27654_13_gram70_run32Rows.map Grid.ofRows
private theorem box27654_13_gram70_run32_eq : (box27654_13_gram70_run0.bind (run row27654Orientation.signs 20 0x90b8b9a58094b9838471b940984087b18471b071b32184b0b9a0b270b170954050b7b0a5a095b175)) = box27654_13_gram70_run32 := by decide +kernel

private theorem box27654_13_gram70_run : box27654_13_gram69_left.bind (run row27654Orientation.signs 52 0x90b8b9a58094b9838471b940984087b18471b071b32184b0b9a0b270b170954050b7b0a5a095b175a0b4849390539852853287b1a4513270b170a150b5409540b0a5a0959253905384324371734132704350954042b7b2879053b5a25471b0715071872121707310) = box27654_13_gram70_run32 :=
  run_from_eq row27654Orientation.signs 32 20 0x90b8b9a58094b9838471b940984087b18471b071b32184b0b9a0b270b170954050b7b0a5a095b175a0b4849390539852853287b1a4513270b170a150b5409540b0a5a0959253905384324371734132704350954042b7b2879053b5a25471b0715071872121707310 box27654_13_gram70_run0_eq (box27654_13_gram70_run32_eq)

def box27654_13_gram70 : Tree 12 := .close 52 0x90b8b9a58094b9838471b940984087b18471b071b32184b0b9a0b270b170954050b7b0a5a095b175a0b4849390539852853287b1a4513270b170a150b5409540b0a5a0959253905384324371734132704350954042b7b2879053b5a25471b0715071872121707310
private theorem box27654_13_gram70_checked : box27654_13_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram70_run (by decide +kernel)

private def box27654_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram69_right.bind (run row27654Orientation.signs 11 0x9540905395409053b0719540b1749053547150717351))).map Grid.toRows)
private def box27654_13_gram71_run0 : Option (Grid 12) := box27654_13_gram71_run0Rows.map Grid.ofRows
private theorem box27654_13_gram71_run0_eq : (box27654_13_gram69_right.bind (run row27654Orientation.signs 11 0x9540905395409053b0719540b1749053547150717351)) = box27654_13_gram71_run0 := by decide +kernel

private theorem box27654_13_gram71_run : box27654_13_gram69_right.bind (run row27654Orientation.signs 11 0x9540905395409053b0719540b1749053547150717351) = box27654_13_gram71_run0 :=
  box27654_13_gram71_run0_eq

private def box27654_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram71_run0 0 0 0 7 (116778106359161) false).map Grid.toRows)
private def box27654_13_gram71_left : Option (Grid 12) := box27654_13_gram71_leftRows.map Grid.ofRows
private theorem box27654_13_gram71_left_eq : splitChild? row27654Orientation.signs box27654_13_gram71_run0 0 0 0 7 (116778106359161) false = box27654_13_gram71_left := by decide +kernel

private def box27654_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_13_gram71_run0 0 0 0 7 (116778106359161) true).map Grid.toRows)
private def box27654_13_gram71_right : Option (Grid 12) := box27654_13_gram71_rightRows.map Grid.ofRows
private theorem box27654_13_gram71_right_eq : splitChild? row27654Orientation.signs box27654_13_gram71_run0 0 0 0 7 (116778106359161) true = box27654_13_gram71_right := by decide +kernel

private def box27654_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram71_left.bind (run row27654Orientation.signs 32 0x90b8b098b9a58052507198b0b940b0a950b7b0a5a0958593b9839852b9a0b540954085b750b7b0a5a0b487b1a451b321b270b170a150b540b0a5a095a052a2959253b5a28721327021707310))).map Grid.toRows)
private def box27654_13_gram72_run0 : Option (Grid 12) := box27654_13_gram72_run0Rows.map Grid.ofRows
private theorem box27654_13_gram72_run0_eq : (box27654_13_gram71_left.bind (run row27654Orientation.signs 32 0x90b8b098b9a58052507198b0b940b0a950b7b0a5a0958593b9839852b9a0b540954085b750b7b0a5a0b487b1a451b321b270b170a150b540b0a5a095a052a2959253b5a28721327021707310)) = box27654_13_gram72_run0 := by decide +kernel

private def box27654_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram72_run0.bind (run row27654Orientation.signs 6 0x90b8b098b9a58052507198b0))).map Grid.toRows)
private def box27654_13_gram72_run32 : Option (Grid 12) := box27654_13_gram72_run32Rows.map Grid.ofRows
private theorem box27654_13_gram72_run32_eq : (box27654_13_gram72_run0.bind (run row27654Orientation.signs 6 0x90b8b098b9a58052507198b0)) = box27654_13_gram72_run32 := by decide +kernel

private theorem box27654_13_gram72_run : box27654_13_gram71_left.bind (run row27654Orientation.signs 38 0x90b8b098b9a58052507198b0b940b0a950b7b0a5a0958593b9839852b9a0b540954085b750b7b0a5a0b487b1a451b321b270b170a150b540b0a5a095a052a2959253b5a28721327021707310) = box27654_13_gram72_run32 :=
  run_from_eq row27654Orientation.signs 32 6 0x90b8b098b9a58052507198b0b940b0a950b7b0a5a0958593b9839852b9a0b540954085b750b7b0a5a0b487b1a451b321b270b170a150b540b0a5a095a052a2959253b5a28721327021707310 box27654_13_gram72_run0_eq (box27654_13_gram72_run32_eq)

def box27654_13_gram72 : Tree 12 := .close 38 0x90b8b098b9a58052507198b0b940b0a950b7b0a5a0958593b9839852b9a0b540954085b750b7b0a5a0b487b1a451b321b270b170a150b540b0a5a095a052a2959253b5a28721327021707310
private theorem box27654_13_gram72_checked : box27654_13_gram72.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box27654_13_gram72_run (by decide +kernel)

private def box27654_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram71_right.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095b9839053b32198b0b270b940b5409540b0a950b7b0a5a095b98390539852b321b9a0b270b170b5409540b0a5a09592538532b0715071327021707310))).map Grid.toRows)
private def box27654_13_gram73_run0 : Option (Grid 12) := box27654_13_gram73_run0Rows.map Grid.ofRows
private theorem box27654_13_gram73_run0_eq : (box27654_13_gram71_right.bind (run row27654Orientation.signs 32 0x90b8b9a5b0a5a095b9839053b32198b0b270b940b5409540b0a950b7b0a5a095b98390539852b321b9a0b270b170b5409540b0a5a09592538532b0715071327021707310)) = box27654_13_gram73_run0 := by decide +kernel

private def box27654_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram73_run0.bind (run row27654Orientation.signs 2 0x90b8b9a5))).map Grid.toRows)
private def box27654_13_gram73_run32 : Option (Grid 12) := box27654_13_gram73_run32Rows.map Grid.ofRows
private theorem box27654_13_gram73_run32_eq : (box27654_13_gram73_run0.bind (run row27654Orientation.signs 2 0x90b8b9a5)) = box27654_13_gram73_run32 := by decide +kernel

private theorem box27654_13_gram73_run : box27654_13_gram71_right.bind (run row27654Orientation.signs 34 0x90b8b9a5b0a5a095b9839053b32198b0b270b940b5409540b0a950b7b0a5a095b98390539852b321b9a0b270b170b5409540b0a5a09592538532b0715071327021707310) = box27654_13_gram73_run32 :=
  run_from_eq row27654Orientation.signs 32 2 0x90b8b9a5b0a5a095b9839053b32198b0b270b940b5409540b0a950b7b0a5a095b98390539852b321b9a0b270b170b5409540b0a5a09592538532b0715071327021707310 box27654_13_gram73_run0_eq (box27654_13_gram73_run32_eq)

def box27654_13_gram73 : Tree 12 := .close 34 0x90b8b9a5b0a5a095b9839053b32198b0b270b940b5409540b0a950b7b0a5a095b98390539852b321b9a0b270b170b5409540b0a5a09592538532b0715071327021707310
private theorem box27654_13_gram73_checked : box27654_13_gram73.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram73_run (by decide +kernel)

def box27654_13_gram71 : Tree 12 := .split 11 0x9540905395409053b0719540b1749053547150717351 0 7 (116778106359161) box27654_13_gram72 box27654_13_gram73
private theorem box27654_13_gram71_checked : box27654_13_gram71.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram71_run box27654_13_gram71_left_eq box27654_13_gram71_right_eq box27654_13_gram72_checked box27654_13_gram73_checked

def box27654_13_gram69 : Tree 12 := .split 2 0x95405071 1 7 (-75362983289142) box27654_13_gram70 box27654_13_gram71
private theorem box27654_13_gram69_checked : box27654_13_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram69_run box27654_13_gram69_left_eq box27654_13_gram69_right_eq box27654_13_gram70_checked box27654_13_gram71_checked

def box27654_13_gram61 : Tree 12 := .split 1 0x5471 0 7 (114258242827143) box27654_13_gram62 box27654_13_gram69
private theorem box27654_13_gram61_checked : box27654_13_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box27654_13_gram61_run box27654_13_gram61_left_eq box27654_13_gram61_right_eq box27654_13_gram62_checked box27654_13_gram69_checked

private def box27654_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_13_gram60_right.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_13_gram74_run0 : Option (Grid 12) := box27654_13_gram74_run0Rows.map Grid.ofRows
private theorem box27654_13_gram74_run0_eq : (box27654_13_gram60_right.bind (run row27654Orientation.signs 1 0x5471)) = box27654_13_gram74_run0 := by decide +kernel

private theorem box27654_13_gram74_run : box27654_13_gram60_right.bind (run row27654Orientation.signs 1 0x5471) = box27654_13_gram74_run0 :=
  box27654_13_gram74_run0_eq

def box27654_13_gram74 : Tree 12 := .close 1 0x5471
private theorem box27654_13_gram74_checked : box27654_13_gram74.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box27654_13_gram74_run (by decide +kernel)

def box27654_13_gram60 : Tree 12 := .split 0 0x0 1 7 (-71028374999432) box27654_13_gram61 box27654_13_gram74
private theorem box27654_13_gram60_checked : box27654_13_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram60_run box27654_13_gram60_left_eq box27654_13_gram60_right_eq box27654_13_gram61_checked box27654_13_gram74_checked

def box27654_13_gram56 : Tree 12 := .split 2 0xb1747351 0 7 (109218515763106) box27654_13_gram57 box27654_13_gram60
theorem box27654_13_gram56_checked : box27654_13_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box27654_13_gram56_run box27654_13_gram56_left_eq box27654_13_gram56_right_eq box27654_13_gram57_checked box27654_13_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

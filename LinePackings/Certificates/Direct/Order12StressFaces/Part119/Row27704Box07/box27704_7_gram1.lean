module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box07.Bounds

/-! # Gram checks for row 27704 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27704_7_gram1_run : box27704_7_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_7_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_7_gram0_left

private def box27704_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram0_left 0 0 2 3 (86702369746827) false).map Grid.toRows)
private def box27704_7_gram1_left : Option (Grid 12) := box27704_7_gram1_leftRows.map Grid.ofRows
private theorem box27704_7_gram1_left_eq : splitChild? row27704Orientation.signs box27704_7_gram0_left 0 0 2 3 (86702369746827) false = box27704_7_gram1_left := by decide +kernel

private def box27704_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram0_left 0 0 2 3 (86702369746827) true).map Grid.toRows)
private def box27704_7_gram1_right : Option (Grid 12) := box27704_7_gram1_rightRows.map Grid.ofRows
private theorem box27704_7_gram1_right_eq : splitChild? row27704Orientation.signs box27704_7_gram0_left 0 0 2 3 (86702369746827) true = box27704_7_gram1_right := by decide +kernel

private theorem box27704_7_gram2_run : box27704_7_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_7_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_7_gram1_left

private def box27704_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram1_left 0 0 0 8 (70838004121503) false).map Grid.toRows)
private def box27704_7_gram2_left : Option (Grid 12) := box27704_7_gram2_leftRows.map Grid.ofRows
private theorem box27704_7_gram2_left_eq : splitChild? row27704Orientation.signs box27704_7_gram1_left 0 0 0 8 (70838004121503) false = box27704_7_gram2_left := by decide +kernel

private def box27704_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram1_left 0 0 0 8 (70838004121503) true).map Grid.toRows)
private def box27704_7_gram2_right : Option (Grid 12) := box27704_7_gram2_rightRows.map Grid.ofRows
private theorem box27704_7_gram2_right_eq : splitChild? row27704Orientation.signs box27704_7_gram1_left 0 0 0 8 (70838004121503) true = box27704_7_gram2_right := by decide +kernel

private def box27704_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram2_left.bind (run row27704Orientation.signs 6 0x40818490b083408184909180))).map Grid.toRows)
private def box27704_7_gram3_run0 : Option (Grid 12) := box27704_7_gram3_run0Rows.map Grid.ofRows
private theorem box27704_7_gram3_run0_eq : (box27704_7_gram2_left.bind (run row27704Orientation.signs 6 0x40818490b083408184909180)) = box27704_7_gram3_run0 := by decide +kernel

private theorem box27704_7_gram3_run : box27704_7_gram2_left.bind (run row27704Orientation.signs 6 0x40818490b083408184909180) = box27704_7_gram3_run0 :=
  box27704_7_gram3_run0_eq

private def box27704_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram3_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box27704_7_gram3_left : Option (Grid 12) := box27704_7_gram3_leftRows.map Grid.ofRows
private theorem box27704_7_gram3_left_eq : splitChild? row27704Orientation.signs box27704_7_gram3_run0 0 0 2 3 (53924485609803) false = box27704_7_gram3_left := by decide +kernel

private def box27704_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram3_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box27704_7_gram3_right : Option (Grid 12) := box27704_7_gram3_rightRows.map Grid.ofRows
private theorem box27704_7_gram3_right_eq : splitChild? row27704Orientation.signs box27704_7_gram3_run0 0 0 2 3 (53924485609803) true = box27704_7_gram3_right := by decide +kernel

private def box27704_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram3_left.bind (run row27704Orientation.signs 10 0x8532502152b3b132b032a28752b6b26382302130))).map Grid.toRows)
private def box27704_7_gram4_run0 : Option (Grid 12) := box27704_7_gram4_run0Rows.map Grid.ofRows
private theorem box27704_7_gram4_run0_eq : (box27704_7_gram3_left.bind (run row27704Orientation.signs 10 0x8532502152b3b132b032a28752b6b26382302130)) = box27704_7_gram4_run0 := by decide +kernel

private theorem box27704_7_gram4_run : box27704_7_gram3_left.bind (run row27704Orientation.signs 10 0x8532502152b3b132b032a28752b6b26382302130) = box27704_7_gram4_run0 :=
  box27704_7_gram4_run0_eq

private def box27704_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram4_run0 0 0 0 8 (48187109742757) false).map Grid.toRows)
private def box27704_7_gram4_left : Option (Grid 12) := box27704_7_gram4_leftRows.map Grid.ofRows
private theorem box27704_7_gram4_left_eq : splitChild? row27704Orientation.signs box27704_7_gram4_run0 0 0 0 8 (48187109742757) false = box27704_7_gram4_left := by decide +kernel

private def box27704_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram4_run0 0 0 0 8 (48187109742757) true).map Grid.toRows)
private def box27704_7_gram4_right : Option (Grid 12) := box27704_7_gram4_rightRows.map Grid.ofRows
private theorem box27704_7_gram4_right_eq : splitChild? row27704Orientation.signs box27704_7_gram4_run0 0 0 0 8 (48187109742757) true = box27704_7_gram4_right := by decide +kernel

private def box27704_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram4_left.bind (run row27704Orientation.signs 16 0x85212180854052b850b882b5b0848532b48152814081b4518541849054808230))).map Grid.toRows)
private def box27704_7_gram5_run0 : Option (Grid 12) := box27704_7_gram5_run0Rows.map Grid.ofRows
private theorem box27704_7_gram5_run0_eq : (box27704_7_gram4_left.bind (run row27704Orientation.signs 16 0x85212180854052b850b882b5b0848532b48152814081b4518541849054808230)) = box27704_7_gram5_run0 := by decide +kernel

private theorem box27704_7_gram5_run : box27704_7_gram4_left.bind (run row27704Orientation.signs 16 0x85212180854052b850b882b5b0848532b48152814081b4518541849054808230) = box27704_7_gram5_run0 :=
  box27704_7_gram5_run0_eq

def box27704_7_gram5 : Tree 12 := .close 16 0x85212180854052b850b882b5b0848532b48152814081b4518541849054808230
private theorem box27704_7_gram5_checked : box27704_7_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram5_run (by decide +kernel)

private def box27704_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram4_right.bind (run row27704Orientation.signs 32 0x42b842a782b4b453a481534154b084904380b450a2b882b5a1b5ba85b0848193b482ba328532b132b48152814281408185415041502184909180218082b59083a35252814081b4518541849054808130))).map Grid.toRows)
private def box27704_7_gram6_run0 : Option (Grid 12) := box27704_7_gram6_run0Rows.map Grid.ofRows
private theorem box27704_7_gram6_run0_eq : (box27704_7_gram4_right.bind (run row27704Orientation.signs 32 0x42b842a782b4b453a481534154b084904380b450a2b882b5a1b5ba85b0848193b482ba328532b132b48152814281408185415041502184909180218082b59083a35252814081b4518541849054808130)) = box27704_7_gram6_run0 := by decide +kernel

private def box27704_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram6_run0.bind (run row27704Orientation.signs 8 0x42b842a782b4b453a481534154b08490))).map Grid.toRows)
private def box27704_7_gram6_run32 : Option (Grid 12) := box27704_7_gram6_run32Rows.map Grid.ofRows
private theorem box27704_7_gram6_run32_eq : (box27704_7_gram6_run0.bind (run row27704Orientation.signs 8 0x42b842a782b4b453a481534154b08490)) = box27704_7_gram6_run32 := by decide +kernel

private theorem box27704_7_gram6_run : box27704_7_gram4_right.bind (run row27704Orientation.signs 40 0x42b842a782b4b453a481534154b084904380b450a2b882b5a1b5ba85b0848193b482ba328532b132b48152814281408185415041502184909180218082b59083a35252814081b4518541849054808130) = box27704_7_gram6_run32 :=
  run_from_eq row27704Orientation.signs 32 8 0x42b842a782b4b453a481534154b084904380b450a2b882b5a1b5ba85b0848193b482ba328532b132b48152814281408185415041502184909180218082b59083a35252814081b4518541849054808130 box27704_7_gram6_run0_eq (box27704_7_gram6_run32_eq)

def box27704_7_gram6 : Tree 12 := .close 40 0x42b842a782b4b453a481534154b084904380b450a2b882b5a1b5ba85b0848193b482ba328532b132b48152814281408185415041502184909180218082b59083a35252814081b4518541849054808130
private theorem box27704_7_gram6_checked : box27704_7_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram6_run (by decide +kernel)

def box27704_7_gram4 : Tree 12 := .split 10 0x8532502152b3b132b032a28752b6b26382302130 0 8 (48187109742757) box27704_7_gram5 box27704_7_gram6
private theorem box27704_7_gram4_checked : box27704_7_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram4_run box27704_7_gram4_left_eq box27704_7_gram4_right_eq box27704_7_gram5_checked box27704_7_gram6_checked

private def box27704_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram3_right.bind (run row27704Orientation.signs 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130))).map Grid.toRows)
private def box27704_7_gram7_run0 : Option (Grid 12) := box27704_7_gram7_run0Rows.map Grid.ofRows
private theorem box27704_7_gram7_run0_eq : (box27704_7_gram3_right.bind (run row27704Orientation.signs 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130)) = box27704_7_gram7_run0 := by decide +kernel

private theorem box27704_7_gram7_run : box27704_7_gram3_right.bind (run row27704Orientation.signs 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130) = box27704_7_gram7_run0 :=
  box27704_7_gram7_run0_eq

private def box27704_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram7_run0 0 0 0 8 (48187109742757) false).map Grid.toRows)
private def box27704_7_gram7_left : Option (Grid 12) := box27704_7_gram7_leftRows.map Grid.ofRows
private theorem box27704_7_gram7_left_eq : splitChild? row27704Orientation.signs box27704_7_gram7_run0 0 0 0 8 (48187109742757) false = box27704_7_gram7_left := by decide +kernel

private def box27704_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram7_run0 0 0 0 8 (48187109742757) true).map Grid.toRows)
private def box27704_7_gram7_right : Option (Grid 12) := box27704_7_gram7_rightRows.map Grid.ofRows
private theorem box27704_7_gram7_right_eq : splitChild? row27704Orientation.signs box27704_7_gram7_run0 0 0 0 8 (48187109742757) true = box27704_7_gram7_right := by decide +kernel

private def box27704_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram7_left.bind (run row27704Orientation.signs 32 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b5819340815041ba21872186218296a1b571949231ba2186219521849043809180a2878296a1b59231ba21a1b581934081ba218721862184909180a2877194908391808230))).map Grid.toRows)
private def box27704_7_gram8_run0 : Option (Grid 12) := box27704_7_gram8_run0Rows.map Grid.ofRows
private theorem box27704_7_gram8_run0_eq : (box27704_7_gram7_left.bind (run row27704Orientation.signs 32 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b5819340815041ba21872186218296a1b571949231ba2186219521849043809180a2878296a1b59231ba21a1b581934081ba218721862184909180a2877194908391808230)) = box27704_7_gram8_run0 := by decide +kernel

private def box27704_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram8_run0.bind (run row27704Orientation.signs 32 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b581934081))).map Grid.toRows)
private def box27704_7_gram8_run32 : Option (Grid 12) := box27704_7_gram8_run32Rows.map Grid.ofRows
private theorem box27704_7_gram8_run32_eq : (box27704_7_gram8_run0.bind (run row27704Orientation.signs 32 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b581934081)) = box27704_7_gram8_run32 := by decide +kernel

private def box27704_7_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram8_run32.bind (run row27704Orientation.signs 32 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281))).map Grid.toRows)
private def box27704_7_gram8_run64 : Option (Grid 12) := box27704_7_gram8_run64Rows.map Grid.ofRows
private theorem box27704_7_gram8_run64_eq : (box27704_7_gram8_run32.bind (run row27704Orientation.signs 32 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281)) = box27704_7_gram8_run64 := by decide +kernel

private def box27704_7_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram8_run64.bind (run row27704Orientation.signs 5 0xa1b5a274ba21a480a1b5))).map Grid.toRows)
private def box27704_7_gram8_run96 : Option (Grid 12) := box27704_7_gram8_run96Rows.map Grid.ofRows
private theorem box27704_7_gram8_run96_eq : (box27704_7_gram8_run64.bind (run row27704Orientation.signs 5 0xa1b5a274ba21a480a1b5)) = box27704_7_gram8_run96 := by decide +kernel

private theorem box27704_7_gram8_run : box27704_7_gram7_left.bind (run row27704Orientation.signs 101 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b5819340815041ba21872186218296a1b571949231ba2186219521849043809180a2878296a1b59231ba21a1b581934081ba218721862184909180a2877194908391808230) = box27704_7_gram8_run96 :=
  run_from_eq row27704Orientation.signs 32 69 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b5819340815041ba21872186218296a1b571949231ba2186219521849043809180a2878296a1b59231ba21a1b581934081ba218721862184909180a2877194908391808230 box27704_7_gram8_run0_eq (run_from_eq row27704Orientation.signs 32 37 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b581934081 box27704_7_gram8_run32_eq (run_from_eq row27704Orientation.signs 32 5 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281 box27704_7_gram8_run64_eq (box27704_7_gram8_run96_eq)))

private def box27704_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram8_run96 0 0 2 3 (70313427678315) false).map Grid.toRows)
private def box27704_7_gram8_left : Option (Grid 12) := box27704_7_gram8_leftRows.map Grid.ofRows
private theorem box27704_7_gram8_left_eq : splitChild? row27704Orientation.signs box27704_7_gram8_run96 0 0 2 3 (70313427678315) false = box27704_7_gram8_left := by decide +kernel

private def box27704_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram8_run96 0 0 2 3 (70313427678315) true).map Grid.toRows)
private def box27704_7_gram8_right : Option (Grid 12) := box27704_7_gram8_rightRows.map Grid.ofRows
private theorem box27704_7_gram8_right_eq : splitChild? row27704Orientation.signs box27704_7_gram8_run96 0 0 2 3 (70313427678315) true = box27704_7_gram8_right := by decide +kernel

private def box27704_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram8_left.bind (run row27704Orientation.signs 8 0x42a74280a2b882969231ba2182302130))).map Grid.toRows)
private def box27704_7_gram9_run0 : Option (Grid 12) := box27704_7_gram9_run0Rows.map Grid.ofRows
private theorem box27704_7_gram9_run0_eq : (box27704_7_gram8_left.bind (run row27704Orientation.signs 8 0x42a74280a2b882969231ba2182302130)) = box27704_7_gram9_run0 := by decide +kernel

private theorem box27704_7_gram9_run : box27704_7_gram8_left.bind (run row27704Orientation.signs 8 0x42a74280a2b882969231ba2182302130) = box27704_7_gram9_run0 :=
  box27704_7_gram9_run0_eq

def box27704_7_gram9 : Tree 12 := .close 8 0x42a74280a2b882969231ba2182302130
private theorem box27704_7_gram9_checked : box27704_7_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram9_run (by decide +kernel)

private def box27704_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram8_right.bind (run row27704Orientation.signs 20 0x42a74281a261a621a480a6b88296a1b5a095b1326132a681a0819231ba2186219521502182302130))).map Grid.toRows)
private def box27704_7_gram10_run0 : Option (Grid 12) := box27704_7_gram10_run0Rows.map Grid.ofRows
private theorem box27704_7_gram10_run0_eq : (box27704_7_gram8_right.bind (run row27704Orientation.signs 20 0x42a74281a261a621a480a6b88296a1b5a095b1326132a681a0819231ba2186219521502182302130)) = box27704_7_gram10_run0 := by decide +kernel

private theorem box27704_7_gram10_run : box27704_7_gram8_right.bind (run row27704Orientation.signs 20 0x42a74281a261a621a480a6b88296a1b5a095b1326132a681a0819231ba2186219521502182302130) = box27704_7_gram10_run0 :=
  box27704_7_gram10_run0_eq

def box27704_7_gram10 : Tree 12 := .close 20 0x42a74281a261a621a480a6b88296a1b5a095b1326132a681a0819231ba2186219521502182302130
private theorem box27704_7_gram10_checked : box27704_7_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram10_run (by decide +kernel)

def box27704_7_gram8 : Tree 12 := .split 101 0xa1b5a274ba21a480a1b5a095a27481934281a0814081ba219521a4809180954054308296a1b5a095a27481934281a0819231ba21862195218490a480438091808296a1b5a095a2744281a0814081ba218621a1b5a2748193ba2195218490a480954054308296a1b5a0954281a0814081a05150419231ba214380918095405430a2878296a1b5819340815041ba21872186218296a1b571949231ba2186219521849043809180a2878296a1b59231ba21a1b581934081ba218721862184909180a2877194908391808230 2 3 (70313427678315) box27704_7_gram9 box27704_7_gram10
private theorem box27704_7_gram8_checked : box27704_7_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram8_run box27704_7_gram8_left_eq box27704_7_gram8_right_eq box27704_7_gram9_checked box27704_7_gram10_checked

private def box27704_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram7_right.bind (run row27704Orientation.signs 32 0xa482a472a281428182418421824042a7a1b5a2748193a472a2814281ba218490a4809180a1b5a095a2748193a08242814081ba2195218490a480918095405410a2744281a081408150418490a480a0958193408150419231952184909180954054109083a081408192318490918082308130))).map Grid.toRows)
private def box27704_7_gram11_run0 : Option (Grid 12) := box27704_7_gram11_run0Rows.map Grid.ofRows
private theorem box27704_7_gram11_run0_eq : (box27704_7_gram7_right.bind (run row27704Orientation.signs 32 0xa482a472a281428182418421824042a7a1b5a2748193a472a2814281ba218490a4809180a1b5a095a2748193a08242814081ba2195218490a480918095405410a2744281a081408150418490a480a0958193408150419231952184909180954054109083a081408192318490918082308130)) = box27704_7_gram11_run0 := by decide +kernel

private def box27704_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram11_run0.bind (run row27704Orientation.signs 25 0xa482a472a281428182418421824042a7a1b5a2748193a472a2814281ba218490a4809180a1b5a095a2748193a08242814081))).map Grid.toRows)
private def box27704_7_gram11_run32 : Option (Grid 12) := box27704_7_gram11_run32Rows.map Grid.ofRows
private theorem box27704_7_gram11_run32_eq : (box27704_7_gram11_run0.bind (run row27704Orientation.signs 25 0xa482a472a281428182418421824042a7a1b5a2748193a472a2814281ba218490a4809180a1b5a095a2748193a08242814081)) = box27704_7_gram11_run32 := by decide +kernel

private theorem box27704_7_gram11_run : box27704_7_gram7_right.bind (run row27704Orientation.signs 57 0xa482a472a281428182418421824042a7a1b5a2748193a472a2814281ba218490a4809180a1b5a095a2748193a08242814081ba2195218490a480918095405410a2744281a081408150418490a480a0958193408150419231952184909180954054109083a081408192318490918082308130) = box27704_7_gram11_run32 :=
  run_from_eq row27704Orientation.signs 32 25 0xa482a472a281428182418421824042a7a1b5a2748193a472a2814281ba218490a4809180a1b5a095a2748193a08242814081ba2195218490a480918095405410a2744281a081408150418490a480a0958193408150419231952184909180954054109083a081408192318490918082308130 box27704_7_gram11_run0_eq (box27704_7_gram11_run32_eq)

def box27704_7_gram11 : Tree 12 := .close 57 0xa482a472a281428182418421824042a7a1b5a2748193a472a2814281ba218490a4809180a1b5a095a2748193a08242814081ba2195218490a480918095405410a2744281a081408150418490a480a0958193408150419231952184909180954054109083a081408192318490918082308130
private theorem box27704_7_gram11_checked : box27704_7_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram11_run (by decide +kernel)

def box27704_7_gram7 : Tree 12 := .split 17 0xa051a1b56132ba81954154215021526361b2b13252b6b263b2964281923182302130 0 8 (48187109742757) box27704_7_gram8 box27704_7_gram11
private theorem box27704_7_gram7_checked : box27704_7_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram7_run box27704_7_gram7_left_eq box27704_7_gram7_right_eq box27704_7_gram8_checked box27704_7_gram11_checked

def box27704_7_gram3 : Tree 12 := .split 6 0x40818490b083408184909180 2 3 (53924485609803) box27704_7_gram4 box27704_7_gram7
private theorem box27704_7_gram3_checked : box27704_7_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram3_run box27704_7_gram3_left_eq box27704_7_gram3_right_eq box27704_7_gram4_checked box27704_7_gram7_checked

private def box27704_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram2_right.bind (run row27704Orientation.signs 3 0xb098b083a083))).map Grid.toRows)
private def box27704_7_gram12_run0 : Option (Grid 12) := box27704_7_gram12_run0Rows.map Grid.ofRows
private theorem box27704_7_gram12_run0_eq : (box27704_7_gram2_right.bind (run row27704Orientation.signs 3 0xb098b083a083)) = box27704_7_gram12_run0 := by decide +kernel

private theorem box27704_7_gram12_run : box27704_7_gram2_right.bind (run row27704Orientation.signs 3 0xb098b083a083) = box27704_7_gram12_run0 :=
  box27704_7_gram12_run0_eq

private def box27704_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram12_run0 0 0 2 3 (53924485609803) false).map Grid.toRows)
private def box27704_7_gram12_left : Option (Grid 12) := box27704_7_gram12_leftRows.map Grid.ofRows
private theorem box27704_7_gram12_left_eq : splitChild? row27704Orientation.signs box27704_7_gram12_run0 0 0 2 3 (53924485609803) false = box27704_7_gram12_left := by decide +kernel

private def box27704_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram12_run0 0 0 2 3 (53924485609803) true).map Grid.toRows)
private def box27704_7_gram12_right : Option (Grid 12) := box27704_7_gram12_rightRows.map Grid.ofRows
private theorem box27704_7_gram12_right_eq : splitChild? row27704Orientation.signs box27704_7_gram12_run0 0 0 2 3 (53924485609803) true = box27704_7_gram12_right := by decide +kernel

private def box27704_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram12_left.bind (run row27704Orientation.signs 8 0xa1b5ba81502152b3b13252b6b2632130))).map Grid.toRows)
private def box27704_7_gram13_run0 : Option (Grid 12) := box27704_7_gram13_run0Rows.map Grid.ofRows
private theorem box27704_7_gram13_run0_eq : (box27704_7_gram12_left.bind (run row27704Orientation.signs 8 0xa1b5ba81502152b3b13252b6b2632130)) = box27704_7_gram13_run0 := by decide +kernel

private theorem box27704_7_gram13_run : box27704_7_gram12_left.bind (run row27704Orientation.signs 8 0xa1b5ba81502152b3b13252b6b2632130) = box27704_7_gram13_run0 :=
  box27704_7_gram13_run0_eq

private def box27704_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram13_run0 0 0 0 8 (93488898500248) false).map Grid.toRows)
private def box27704_7_gram13_left : Option (Grid 12) := box27704_7_gram13_leftRows.map Grid.ofRows
private theorem box27704_7_gram13_left_eq : splitChild? row27704Orientation.signs box27704_7_gram13_run0 0 0 0 8 (93488898500248) false = box27704_7_gram13_left := by decide +kernel

private def box27704_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram13_run0 0 0 0 8 (93488898500248) true).map Grid.toRows)
private def box27704_7_gram13_right : Option (Grid 12) := box27704_7_gram13_rightRows.map Grid.ofRows
private theorem box27704_7_gram13_right_eq : splitChild? row27704Orientation.signs box27704_7_gram13_run0 0 0 0 8 (93488898500248) true = box27704_7_gram13_right := by decide +kernel

private def box27704_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram13_left.bind (run row27704Orientation.signs 11 0x854184905410a4814081849040818490908340818130))).map Grid.toRows)
private def box27704_7_gram14_run0 : Option (Grid 12) := box27704_7_gram14_run0Rows.map Grid.ofRows
private theorem box27704_7_gram14_run0_eq : (box27704_7_gram13_left.bind (run row27704Orientation.signs 11 0x854184905410a4814081849040818490908340818130)) = box27704_7_gram14_run0 := by decide +kernel

private theorem box27704_7_gram14_run : box27704_7_gram13_left.bind (run row27704Orientation.signs 11 0x854184905410a4814081849040818490908340818130) = box27704_7_gram14_run0 :=
  box27704_7_gram14_run0_eq

private def box27704_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram14_run0 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box27704_7_gram14_left : Option (Grid 12) := box27704_7_gram14_leftRows.map Grid.ofRows
private theorem box27704_7_gram14_left_eq : splitChild? row27704Orientation.signs box27704_7_gram14_run0 0 0 2 3 (37535543541291) false = box27704_7_gram14_left := by decide +kernel

private def box27704_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram14_run0 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box27704_7_gram14_right : Option (Grid 12) := box27704_7_gram14_rightRows.map Grid.ofRows
private theorem box27704_7_gram14_right_eq : splitChild? row27704Orientation.signs box27704_7_gram14_run0 0 0 2 3 (37535543541291) true = box27704_7_gram14_right := by decide +kernel

private def box27704_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram14_left.bind (run row27704Orientation.signs 9 0x52b852a8a28782b552b3b263528182302130))).map Grid.toRows)
private def box27704_7_gram15_run0 : Option (Grid 12) := box27704_7_gram15_run0Rows.map Grid.ofRows
private theorem box27704_7_gram15_run0_eq : (box27704_7_gram14_left.bind (run row27704Orientation.signs 9 0x52b852a8a28782b552b3b263528182302130)) = box27704_7_gram15_run0 := by decide +kernel

private theorem box27704_7_gram15_run : box27704_7_gram14_left.bind (run row27704Orientation.signs 9 0x52b852a8a28782b552b3b263528182302130) = box27704_7_gram15_run0 :=
  box27704_7_gram15_run0_eq

def box27704_7_gram15 : Tree 12 := .close 9 0x52b852a8a28782b552b3b263528182302130
private theorem box27704_7_gram15_checked : box27704_7_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram15_run (by decide +kernel)

private def box27704_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram14_right.bind (run row27704Orientation.signs 14 0xa274a472a481a28142a7a1b5a274b182a472b132a281428182302130))).map Grid.toRows)
private def box27704_7_gram16_run0 : Option (Grid 12) := box27704_7_gram16_run0Rows.map Grid.ofRows
private theorem box27704_7_gram16_run0_eq : (box27704_7_gram14_right.bind (run row27704Orientation.signs 14 0xa274a472a481a28142a7a1b5a274b182a472b132a281428182302130)) = box27704_7_gram16_run0 := by decide +kernel

private theorem box27704_7_gram16_run : box27704_7_gram14_right.bind (run row27704Orientation.signs 14 0xa274a472a481a28142a7a1b5a274b182a472b132a281428182302130) = box27704_7_gram16_run0 :=
  box27704_7_gram16_run0_eq

def box27704_7_gram16 : Tree 12 := .close 14 0xa274a472a481a28142a7a1b5a274b182a472b132a281428182302130
private theorem box27704_7_gram16_checked : box27704_7_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram16_run (by decide +kernel)

def box27704_7_gram14 : Tree 12 := .split 11 0x854184905410a4814081849040818490908340818130 2 3 (37535543541291) box27704_7_gram15 box27704_7_gram16
private theorem box27704_7_gram14_checked : box27704_7_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram14_run box27704_7_gram14_left_eq box27704_7_gram14_right_eq box27704_7_gram15_checked box27704_7_gram16_checked

private def box27704_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram13_right.bind (run row27704Orientation.signs 5 0xb481a481428182308130))).map Grid.toRows)
private def box27704_7_gram17_run0 : Option (Grid 12) := box27704_7_gram17_run0Rows.map Grid.ofRows
private theorem box27704_7_gram17_run0_eq : (box27704_7_gram13_right.bind (run row27704Orientation.signs 5 0xb481a481428182308130)) = box27704_7_gram17_run0 := by decide +kernel

private theorem box27704_7_gram17_run : box27704_7_gram13_right.bind (run row27704Orientation.signs 5 0xb481a481428182308130) = box27704_7_gram17_run0 :=
  box27704_7_gram17_run0_eq

private def box27704_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram17_run0 0 0 2 3 (37535543541291) false).map Grid.toRows)
private def box27704_7_gram17_left : Option (Grid 12) := box27704_7_gram17_leftRows.map Grid.ofRows
private theorem box27704_7_gram17_left_eq : splitChild? row27704Orientation.signs box27704_7_gram17_run0 0 0 2 3 (37535543541291) false = box27704_7_gram17_left := by decide +kernel

private def box27704_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram17_run0 0 0 2 3 (37535543541291) true).map Grid.toRows)
private def box27704_7_gram17_right : Option (Grid 12) := box27704_7_gram17_rightRows.map Grid.ofRows
private theorem box27704_7_gram17_right_eq : splitChild? row27704Orientation.signs box27704_7_gram17_run0 0 0 2 3 (37535543541291) true = box27704_7_gram17_right := by decide +kernel

private def box27704_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram17_left.bind (run row27704Orientation.signs 32 0x42a7a287a2b5ba8552b3b26385b2b382a481854154b042b0b45082b5a1b5b482b132b032854154b0b2635263b053b482b03250324281b4515421823052302130))).map Grid.toRows)
private def box27704_7_gram18_run0 : Option (Grid 12) := box27704_7_gram18_run0Rows.map Grid.ofRows
private theorem box27704_7_gram18_run0_eq : (box27704_7_gram17_left.bind (run row27704Orientation.signs 32 0x42a7a287a2b5ba8552b3b26385b2b382a481854154b042b0b45082b5a1b5b482b132b032854154b0b2635263b053b482b03250324281b4515421823052302130)) = box27704_7_gram18_run0 := by decide +kernel

private theorem box27704_7_gram18_run : box27704_7_gram17_left.bind (run row27704Orientation.signs 32 0x42a7a287a2b5ba8552b3b26385b2b382a481854154b042b0b45082b5a1b5b482b132b032854154b0b2635263b053b482b03250324281b4515421823052302130) = box27704_7_gram18_run0 :=
  box27704_7_gram18_run0_eq

def box27704_7_gram18 : Tree 12 := .close 32 0x42a7a287a2b5ba8552b3b26385b2b382a481854154b042b0b45082b5a1b5b482b132b032854154b0b2635263b053b482b03250324281b4515421823052302130
private theorem box27704_7_gram18_checked : box27704_7_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram18_run (by decide +kernel)

private def box27704_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram17_right.bind (run row27704Orientation.signs 13 0xa274a472a481a28142a7a1b5a274a472b132a281428182302130))).map Grid.toRows)
private def box27704_7_gram19_run0 : Option (Grid 12) := box27704_7_gram19_run0Rows.map Grid.ofRows
private theorem box27704_7_gram19_run0_eq : (box27704_7_gram17_right.bind (run row27704Orientation.signs 13 0xa274a472a481a28142a7a1b5a274a472b132a281428182302130)) = box27704_7_gram19_run0 := by decide +kernel

private theorem box27704_7_gram19_run : box27704_7_gram17_right.bind (run row27704Orientation.signs 13 0xa274a472a481a28142a7a1b5a274a472b132a281428182302130) = box27704_7_gram19_run0 :=
  box27704_7_gram19_run0_eq

def box27704_7_gram19 : Tree 12 := .close 13 0xa274a472a481a28142a7a1b5a274a472b132a281428182302130
private theorem box27704_7_gram19_checked : box27704_7_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram19_run (by decide +kernel)

def box27704_7_gram17 : Tree 12 := .split 5 0xb481a481428182308130 2 3 (37535543541291) box27704_7_gram18 box27704_7_gram19
private theorem box27704_7_gram17_checked : box27704_7_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram17_run box27704_7_gram17_left_eq box27704_7_gram17_right_eq box27704_7_gram18_checked box27704_7_gram19_checked

def box27704_7_gram13 : Tree 12 := .split 8 0xa1b5ba81502152b3b13252b6b2632130 0 8 (93488898500248) box27704_7_gram14 box27704_7_gram17
private theorem box27704_7_gram13_checked : box27704_7_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram13_run box27704_7_gram13_left_eq box27704_7_gram13_right_eq box27704_7_gram14_checked box27704_7_gram17_checked

private def box27704_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram12_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_7_gram20_run0 : Option (Grid 12) := box27704_7_gram20_run0Rows.map Grid.ofRows
private theorem box27704_7_gram20_run0_eq : (box27704_7_gram12_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_7_gram20_run0 := by decide +kernel

private theorem box27704_7_gram20_run : box27704_7_gram12_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_7_gram20_run0 :=
  box27704_7_gram20_run0_eq

private def box27704_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram20_run0 0 0 0 8 (93488898500248) false).map Grid.toRows)
private def box27704_7_gram20_left : Option (Grid 12) := box27704_7_gram20_leftRows.map Grid.ofRows
private theorem box27704_7_gram20_left_eq : splitChild? row27704Orientation.signs box27704_7_gram20_run0 0 0 0 8 (93488898500248) false = box27704_7_gram20_left := by decide +kernel

private def box27704_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram20_run0 0 0 0 8 (93488898500248) true).map Grid.toRows)
private def box27704_7_gram20_right : Option (Grid 12) := box27704_7_gram20_rightRows.map Grid.ofRows
private theorem box27704_7_gram20_right_eq : splitChild? row27704Orientation.signs box27704_7_gram20_run0 0 0 0 8 (93488898500248) true = box27704_7_gram20_right := by decide +kernel

private def box27704_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram20_left.bind (run row27704Orientation.signs 32 0x842042a782a5a274a472a281824152a842a7a274a472854154218490a48042a7a095a481a2814281a0814081a49084909540a1b5ba81a0814081954195215421502184905263b13242814081849052b6b2639180b2969283908382308130))).map Grid.toRows)
private def box27704_7_gram21_run0 : Option (Grid 12) := box27704_7_gram21_run0Rows.map Grid.ofRows
private theorem box27704_7_gram21_run0_eq : (box27704_7_gram20_left.bind (run row27704Orientation.signs 32 0x842042a782a5a274a472a281824152a842a7a274a472854154218490a48042a7a095a481a2814281a0814081a49084909540a1b5ba81a0814081954195215421502184905263b13242814081849052b6b2639180b2969283908382308130)) = box27704_7_gram21_run0 := by decide +kernel

private def box27704_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram21_run0.bind (run row27704Orientation.signs 15 0x842042a782a5a274a472a281824152a842a7a274a472854154218490a480))).map Grid.toRows)
private def box27704_7_gram21_run32 : Option (Grid 12) := box27704_7_gram21_run32Rows.map Grid.ofRows
private theorem box27704_7_gram21_run32_eq : (box27704_7_gram21_run0.bind (run row27704Orientation.signs 15 0x842042a782a5a274a472a281824152a842a7a274a472854154218490a480)) = box27704_7_gram21_run32 := by decide +kernel

private theorem box27704_7_gram21_run : box27704_7_gram20_left.bind (run row27704Orientation.signs 47 0x842042a782a5a274a472a281824152a842a7a274a472854154218490a48042a7a095a481a2814281a0814081a49084909540a1b5ba81a0814081954195215421502184905263b13242814081849052b6b2639180b2969283908382308130) = box27704_7_gram21_run32 :=
  run_from_eq row27704Orientation.signs 32 15 0x842042a782a5a274a472a281824152a842a7a274a472854154218490a48042a7a095a481a2814281a0814081a49084909540a1b5ba81a0814081954195215421502184905263b13242814081849052b6b2639180b2969283908382308130 box27704_7_gram21_run0_eq (box27704_7_gram21_run32_eq)

def box27704_7_gram21 : Tree 12 := .close 47 0x842042a782a5a274a472a281824152a842a7a274a472854154218490a48042a7a095a481a2814281a0814081a49084909540a1b5ba81a0814081954195215421502184905263b13242814081849052b6b2639180b2969283908382308130
private theorem box27704_7_gram21_checked : box27704_7_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram21_run (by decide +kernel)

private def box27704_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram20_right.bind (run row27704Orientation.signs 7 0xba81b1329083b263b28182308130))).map Grid.toRows)
private def box27704_7_gram22_run0 : Option (Grid 12) := box27704_7_gram22_run0Rows.map Grid.ofRows
private theorem box27704_7_gram22_run0_eq : (box27704_7_gram20_right.bind (run row27704Orientation.signs 7 0xba81b1329083b263b28182308130)) = box27704_7_gram22_run0 := by decide +kernel

private theorem box27704_7_gram22_run : box27704_7_gram20_right.bind (run row27704Orientation.signs 7 0xba81b1329083b263b28182308130) = box27704_7_gram22_run0 :=
  box27704_7_gram22_run0_eq

private def box27704_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram22_run0 0 0 2 3 (70313427678315) false).map Grid.toRows)
private def box27704_7_gram22_left : Option (Grid 12) := box27704_7_gram22_leftRows.map Grid.ofRows
private theorem box27704_7_gram22_left_eq : splitChild? row27704Orientation.signs box27704_7_gram22_run0 0 0 2 3 (70313427678315) false = box27704_7_gram22_left := by decide +kernel

private def box27704_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram22_run0 0 0 2 3 (70313427678315) true).map Grid.toRows)
private def box27704_7_gram22_right : Option (Grid 12) := box27704_7_gram22_rightRows.map Grid.ofRows
private theorem box27704_7_gram22_right_eq : splitChild? row27704Orientation.signs box27704_7_gram22_run0 0 0 2 3 (70313427678315) true = box27704_7_gram22_right := by decide +kernel

private def box27704_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram22_left.bind (run row27704Orientation.signs 7 0x42a7a481a281a1b5b13242818230))).map Grid.toRows)
private def box27704_7_gram23_run0 : Option (Grid 12) := box27704_7_gram23_run0Rows.map Grid.ofRows
private theorem box27704_7_gram23_run0_eq : (box27704_7_gram22_left.bind (run row27704Orientation.signs 7 0x42a7a481a281a1b5b13242818230)) = box27704_7_gram23_run0 := by decide +kernel

private theorem box27704_7_gram23_run : box27704_7_gram22_left.bind (run row27704Orientation.signs 7 0x42a7a481a281a1b5b13242818230) = box27704_7_gram23_run0 :=
  box27704_7_gram23_run0_eq

def box27704_7_gram23 : Tree 12 := .close 7 0x42a7a481a281a1b5b13242818230
private theorem box27704_7_gram23_checked : box27704_7_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram23_run (by decide +kernel)

private def box27704_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram22_right.bind (run row27704Orientation.signs 11 0x42a7a274a472a281a490a1b5a082b132428182302130))).map Grid.toRows)
private def box27704_7_gram24_run0 : Option (Grid 12) := box27704_7_gram24_run0Rows.map Grid.ofRows
private theorem box27704_7_gram24_run0_eq : (box27704_7_gram22_right.bind (run row27704Orientation.signs 11 0x42a7a274a472a281a490a1b5a082b132428182302130)) = box27704_7_gram24_run0 := by decide +kernel

private theorem box27704_7_gram24_run : box27704_7_gram22_right.bind (run row27704Orientation.signs 11 0x42a7a274a472a281a490a1b5a082b132428182302130) = box27704_7_gram24_run0 :=
  box27704_7_gram24_run0_eq

def box27704_7_gram24 : Tree 12 := .close 11 0x42a7a274a472a281a490a1b5a082b132428182302130
private theorem box27704_7_gram24_checked : box27704_7_gram24.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram24_run (by decide +kernel)

def box27704_7_gram22 : Tree 12 := .split 7 0xba81b1329083b263b28182308130 2 3 (70313427678315) box27704_7_gram23 box27704_7_gram24
private theorem box27704_7_gram22_checked : box27704_7_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram22_run box27704_7_gram22_left_eq box27704_7_gram22_right_eq box27704_7_gram23_checked box27704_7_gram24_checked

def box27704_7_gram20 : Tree 12 := .split 1 0x2130 0 8 (93488898500248) box27704_7_gram21 box27704_7_gram22
private theorem box27704_7_gram20_checked : box27704_7_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram20_run box27704_7_gram20_left_eq box27704_7_gram20_right_eq box27704_7_gram21_checked box27704_7_gram22_checked

def box27704_7_gram12 : Tree 12 := .split 3 0xb098b083a083 2 3 (53924485609803) box27704_7_gram13 box27704_7_gram20
private theorem box27704_7_gram12_checked : box27704_7_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram12_run box27704_7_gram12_left_eq box27704_7_gram12_right_eq box27704_7_gram13_checked box27704_7_gram20_checked

def box27704_7_gram2 : Tree 12 := .split 0 0x0 0 8 (70838004121503) box27704_7_gram3 box27704_7_gram12
private theorem box27704_7_gram2_checked : box27704_7_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram2_run box27704_7_gram2_left_eq box27704_7_gram2_right_eq box27704_7_gram3_checked box27704_7_gram12_checked

private def box27704_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram1_right.bind (run row27704Orientation.signs 11 0x21303210213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_7_gram25_run0 : Option (Grid 12) := box27704_7_gram25_run0Rows.map Grid.ofRows
private theorem box27704_7_gram25_run0_eq : (box27704_7_gram1_right.bind (run row27704Orientation.signs 11 0x21303210213032102130321021303210213032102130)) = box27704_7_gram25_run0 := by decide +kernel

private theorem box27704_7_gram25_run : box27704_7_gram1_right.bind (run row27704Orientation.signs 11 0x21303210213032102130321021303210213032102130) = box27704_7_gram25_run0 :=
  box27704_7_gram25_run0_eq

private def box27704_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram25_run0 0 0 0 8 (70838004121503) false).map Grid.toRows)
private def box27704_7_gram25_left : Option (Grid 12) := box27704_7_gram25_leftRows.map Grid.ofRows
private theorem box27704_7_gram25_left_eq : splitChild? row27704Orientation.signs box27704_7_gram25_run0 0 0 0 8 (70838004121503) false = box27704_7_gram25_left := by decide +kernel

private def box27704_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram25_run0 0 0 0 8 (70838004121503) true).map Grid.toRows)
private def box27704_7_gram25_right : Option (Grid 12) := box27704_7_gram25_rightRows.map Grid.ofRows
private theorem box27704_7_gram25_right_eq : splitChild? row27704Orientation.signs box27704_7_gram25_run0 0 0 0 8 (70838004121503) true = box27704_7_gram25_right := by decide +kernel

private def box27704_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram25_left.bind (run row27704Orientation.signs 8 0x4081849040818490b083a18240818230))).map Grid.toRows)
private def box27704_7_gram26_run0 : Option (Grid 12) := box27704_7_gram26_run0Rows.map Grid.ofRows
private theorem box27704_7_gram26_run0_eq : (box27704_7_gram25_left.bind (run row27704Orientation.signs 8 0x4081849040818490b083a18240818230)) = box27704_7_gram26_run0 := by decide +kernel

private theorem box27704_7_gram26_run : box27704_7_gram25_left.bind (run row27704Orientation.signs 8 0x4081849040818490b083a18240818230) = box27704_7_gram26_run0 :=
  box27704_7_gram26_run0_eq

private def box27704_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram26_run0 0 0 0 8 (48187109742757) false).map Grid.toRows)
private def box27704_7_gram26_left : Option (Grid 12) := box27704_7_gram26_leftRows.map Grid.ofRows
private theorem box27704_7_gram26_left_eq : splitChild? row27704Orientation.signs box27704_7_gram26_run0 0 0 0 8 (48187109742757) false = box27704_7_gram26_left := by decide +kernel

private def box27704_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram26_run0 0 0 0 8 (48187109742757) true).map Grid.toRows)
private def box27704_7_gram26_right : Option (Grid 12) := box27704_7_gram26_rightRows.map Grid.ofRows
private theorem box27704_7_gram26_right_eq : splitChild? row27704Orientation.signs box27704_7_gram26_run0 0 0 0 8 (48187109742757) true = box27704_7_gram26_right := by decide +kernel

private def box27704_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram26_left.bind (run row27704Orientation.signs 32 0x5342524154315321432152a842a7a274a472a2618541a621a4804380a6b8a1b5a274a082a051ba218490a480a165a274a6814281a081a051a4804280a165a681a0814081a0518621542150218490a1658193a68142814081526186219180a1b581936132ba8161b2b182b13291808193b26384909180b2969083923191808230))).map Grid.toRows)
private def box27704_7_gram27_run0 : Option (Grid 12) := box27704_7_gram27_run0Rows.map Grid.ofRows
private theorem box27704_7_gram27_run0_eq : (box27704_7_gram26_left.bind (run row27704Orientation.signs 32 0x5342524154315321432152a842a7a274a472a2618541a621a4804380a6b8a1b5a274a082a051ba218490a480a165a274a6814281a081a051a4804280a165a681a0814081a0518621542150218490a1658193a68142814081526186219180a1b581936132ba8161b2b182b13291808193b26384909180b2969083923191808230)) = box27704_7_gram27_run0 := by decide +kernel

private def box27704_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram27_run0.bind (run row27704Orientation.signs 32 0x5342524154315321432152a842a7a274a472a2618541a621a4804380a6b8a1b5a274a082a051ba218490a480a165a274a6814281a081a051a4804280a165a681))).map Grid.toRows)
private def box27704_7_gram27_run32 : Option (Grid 12) := box27704_7_gram27_run32Rows.map Grid.ofRows
private theorem box27704_7_gram27_run32_eq : (box27704_7_gram27_run0.bind (run row27704Orientation.signs 32 0x5342524154315321432152a842a7a274a472a2618541a621a4804380a6b8a1b5a274a082a051ba218490a480a165a274a6814281a081a051a4804280a165a681)) = box27704_7_gram27_run32 := by decide +kernel

private theorem box27704_7_gram27_run : box27704_7_gram26_left.bind (run row27704Orientation.signs 64 0x5342524154315321432152a842a7a274a472a2618541a621a4804380a6b8a1b5a274a082a051ba218490a480a165a274a6814281a081a051a4804280a165a681a0814081a0518621542150218490a1658193a68142814081526186219180a1b581936132ba8161b2b182b13291808193b26384909180b2969083923191808230) = box27704_7_gram27_run32 :=
  run_from_eq row27704Orientation.signs 32 32 0x5342524154315321432152a842a7a274a472a2618541a621a4804380a6b8a1b5a274a082a051ba218490a480a165a274a6814281a081a051a4804280a165a681a0814081a0518621542150218490a1658193a68142814081526186219180a1b581936132ba8161b2b182b13291808193b26384909180b2969083923191808230 box27704_7_gram27_run0_eq (box27704_7_gram27_run32_eq)

def box27704_7_gram27 : Tree 12 := .close 64 0x5342524154315321432152a842a7a274a472a2618541a621a4804380a6b8a1b5a274a082a051ba218490a480a165a274a6814281a081a051a4804280a165a681a0814081a0518621542150218490a1658193a68142814081526186219180a1b581936132ba8161b2b182b13291808193b26384909180b2969083923191808230
private theorem box27704_7_gram27_checked : box27704_7_gram27.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram27_run (by decide +kernel)

private def box27704_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram26_right.bind (run row27704Orientation.signs 32 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193a082b132428140815261a4908490a48042809180a2748193b263613242814081a490849091806120b0986098b2969283a08390838632a0814081849082308130))).map Grid.toRows)
private def box27704_7_gram28_run0 : Option (Grid 12) := box27704_7_gram28_run0Rows.map Grid.ofRows
private theorem box27704_7_gram28_run0_eq : (box27704_7_gram26_right.bind (run row27704Orientation.signs 32 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193a082b132428140815261a4908490a48042809180a2748193b263613242814081a490849091806120b0986098b2969283a08390838632a0814081849082308130)) = box27704_7_gram28_run0 := by decide +kernel

private def box27704_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram28_run0.bind (run row27704Orientation.signs 32 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193))).map Grid.toRows)
private def box27704_7_gram28_run32 : Option (Grid 12) := box27704_7_gram28_run32Rows.map Grid.ofRows
private theorem box27704_7_gram28_run32_eq : (box27704_7_gram28_run0.bind (run row27704Orientation.signs 32 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193)) = box27704_7_gram28_run32 := by decide +kernel

private def box27704_7_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram28_run32.bind (run row27704Orientation.signs 17 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081))).map Grid.toRows)
private def box27704_7_gram28_run64 : Option (Grid 12) := box27704_7_gram28_run64Rows.map Grid.ofRows
private theorem box27704_7_gram28_run64_eq : (box27704_7_gram28_run32.bind (run row27704Orientation.signs 17 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081)) = box27704_7_gram28_run64 := by decide +kernel

private theorem box27704_7_gram28_run : box27704_7_gram26_right.bind (run row27704Orientation.signs 81 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193a082b132428140815261a4908490a48042809180a2748193b263613242814081a490849091806120b0986098b2969283a08390838632a0814081849082308130) = box27704_7_gram28_run64 :=
  run_from_eq row27704Orientation.signs 32 49 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193a082b132428140815261a4908490a48042809180a2748193b263613242814081a490849091806120b0986098b2969283a08390838632a0814081849082308130 box27704_7_gram28_run0_eq (run_from_eq row27704Orientation.signs 32 17 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193 box27704_7_gram28_run32_eq (box27704_7_gram28_run64_eq))

def box27704_7_gram28 : Tree 12 := .close 81 0x42a7a2959562428152619541a4908490918052a8a0b5b084a27465b38193a0824081b4518541504154215321a4908490a4804280918052a8a0b5b084a2748193a082ba81b48142814081b4518541504154215021a4908490a48042809180a2748193a082b132428140815261a4908490a48042809180a2748193b263613242814081a490849091806120b0986098b2969283a08390838632a0814081849082308130
private theorem box27704_7_gram28_checked : box27704_7_gram28.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram28_run (by decide +kernel)

def box27704_7_gram26 : Tree 12 := .split 8 0x4081849040818490b083a18240818230 0 8 (48187109742757) box27704_7_gram27 box27704_7_gram28
private theorem box27704_7_gram26_checked : box27704_7_gram26.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram25_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram26_run box27704_7_gram26_left_eq box27704_7_gram26_right_eq box27704_7_gram27_checked box27704_7_gram28_checked

private def box27704_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram25_right.bind (run row27704Orientation.signs 10 0x50215261613261b2b1329283a083b263b2818230))).map Grid.toRows)
private def box27704_7_gram29_run0 : Option (Grid 12) := box27704_7_gram29_run0Rows.map Grid.ofRows
private theorem box27704_7_gram29_run0_eq : (box27704_7_gram25_right.bind (run row27704Orientation.signs 10 0x50215261613261b2b1329283a083b263b2818230)) = box27704_7_gram29_run0 := by decide +kernel

private theorem box27704_7_gram29_run : box27704_7_gram25_right.bind (run row27704Orientation.signs 10 0x50215261613261b2b1329283a083b263b2818230) = box27704_7_gram29_run0 :=
  box27704_7_gram29_run0_eq

private def box27704_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram29_run0 0 0 0 8 (93488898500248) false).map Grid.toRows)
private def box27704_7_gram29_left : Option (Grid 12) := box27704_7_gram29_leftRows.map Grid.ofRows
private theorem box27704_7_gram29_left_eq : splitChild? row27704Orientation.signs box27704_7_gram29_run0 0 0 0 8 (93488898500248) false = box27704_7_gram29_left := by decide +kernel

private def box27704_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram29_run0 0 0 0 8 (93488898500248) true).map Grid.toRows)
private def box27704_7_gram29_right : Option (Grid 12) := box27704_7_gram29_rightRows.map Grid.ofRows
private theorem box27704_7_gram29_right_eq : splitChild? row27704Orientation.signs box27704_7_gram29_run0 0 0 0 8 (93488898500248) true = box27704_7_gram29_right := by decide +kernel

private def box27704_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram29_left.bind (run row27704Orientation.signs 24 0x52a8a297a274428185415421a490849097407092a0824081849092839083708297424281408192318490918082308130))).map Grid.toRows)
private def box27704_7_gram30_run0 : Option (Grid 12) := box27704_7_gram30_run0Rows.map Grid.ofRows
private theorem box27704_7_gram30_run0_eq : (box27704_7_gram29_left.bind (run row27704Orientation.signs 24 0x52a8a297a274428185415421a490849097407092a0824081849092839083708297424281408192318490918082308130)) = box27704_7_gram30_run0 := by decide +kernel

private theorem box27704_7_gram30_run : box27704_7_gram29_left.bind (run row27704Orientation.signs 24 0x52a8a297a274428185415421a490849097407092a0824081849092839083708297424281408192318490918082308130) = box27704_7_gram30_run0 :=
  box27704_7_gram30_run0_eq

def box27704_7_gram30 : Tree 12 := .close 24 0x52a8a297a274428185415421a490849097407092a0824081849092839083708297424281408192318490918082308130
private theorem box27704_7_gram30_checked : box27704_7_gram30.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box27704_7_gram30_run (by decide +kernel)

private def box27704_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram29_right.bind (run row27704Orientation.signs 32 0x90a5a074a092709240319521432197a0a9709740924052a842a7a2747092a4724281a4908490a29043809180974095b89283a0839083b982a082708297424281408185618741862182308130))).map Grid.toRows)
private def box27704_7_gram31_run0 : Option (Grid 12) := box27704_7_gram31_run0Rows.map Grid.ofRows
private theorem box27704_7_gram31_run0_eq : (box27704_7_gram29_right.bind (run row27704Orientation.signs 32 0x90a5a074a092709240319521432197a0a9709740924052a842a7a2747092a4724281a4908490a29043809180974095b89283a0839083b982a082708297424281408185618741862182308130)) = box27704_7_gram31_run0 := by decide +kernel

private def box27704_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_gram31_run0.bind (run row27704Orientation.signs 6 0x90a5a074a092709240319521))).map Grid.toRows)
private def box27704_7_gram31_run32 : Option (Grid 12) := box27704_7_gram31_run32Rows.map Grid.ofRows
private theorem box27704_7_gram31_run32_eq : (box27704_7_gram31_run0.bind (run row27704Orientation.signs 6 0x90a5a074a092709240319521)) = box27704_7_gram31_run32 := by decide +kernel

private theorem box27704_7_gram31_run : box27704_7_gram29_right.bind (run row27704Orientation.signs 38 0x90a5a074a092709240319521432197a0a9709740924052a842a7a2747092a4724281a4908490a29043809180974095b89283a0839083b982a082708297424281408185618741862182308130) = box27704_7_gram31_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0x90a5a074a092709240319521432197a0a9709740924052a842a7a2747092a4724281a4908490a29043809180974095b89283a0839083b982a082708297424281408185618741862182308130 box27704_7_gram31_run0_eq (box27704_7_gram31_run32_eq)

def box27704_7_gram31 : Tree 12 := .close 38 0x90a5a074a092709240319521432197a0a9709740924052a842a7a2747092a4724281a4908490a29043809180974095b89283a0839083b982a082708297424281408185618741862182308130
private theorem box27704_7_gram31_checked : box27704_7_gram31.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box27704_7_gram31_run (by decide +kernel)

def box27704_7_gram29 : Tree 12 := .split 10 0x50215261613261b2b1329283a083b263b2818230 0 8 (93488898500248) box27704_7_gram30 box27704_7_gram31
private theorem box27704_7_gram29_checked : box27704_7_gram29.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram29_run box27704_7_gram29_left_eq box27704_7_gram29_right_eq box27704_7_gram30_checked box27704_7_gram31_checked

def box27704_7_gram25 : Tree 12 := .split 11 0x21303210213032102130321021303210213032102130 0 8 (70838004121503) box27704_7_gram26 box27704_7_gram29
private theorem box27704_7_gram25_checked : box27704_7_gram25.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_7_gram25_run box27704_7_gram25_left_eq box27704_7_gram25_right_eq box27704_7_gram26_checked box27704_7_gram29_checked

def box27704_7_gram1 : Tree 12 := .split 0 0x0 2 3 (86702369746827) box27704_7_gram2 box27704_7_gram25
theorem box27704_7_gram1_checked : box27704_7_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_7_gram1_run box27704_7_gram1_left_eq box27704_7_gram1_right_eq box27704_7_gram2_checked box27704_7_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

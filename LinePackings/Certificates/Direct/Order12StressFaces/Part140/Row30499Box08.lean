module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30499_8_start : Option (Grid 12) := box30499_8_startRows.map Grid.ofRows
private theorem box30499_8_start_eq : (some (angleStart row30499Pattern row30499Cuts (208221114021707, 208590549928640))) = box30499_8_start := by decide +kernel

private def box30499_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_start.bind (run row30499Orientation.signs 9 0x70a2a07265b742a7549770a6a0828762a062))).map Grid.toRows)
private def box30499_8_gram0_run0 : Option (Grid 12) := box30499_8_gram0_run0Rows.map Grid.ofRows
private theorem box30499_8_gram0_run0_eq : (box30499_8_start.bind (run row30499Orientation.signs 9 0x70a2a07265b742a7549770a6a0828762a062)) = box30499_8_gram0_run0 := by decide +kernel

private theorem box30499_8_gram0_run : box30499_8_start.bind (run row30499Orientation.signs 9 0x70a2a07265b742a7549770a6a0828762a062) = box30499_8_gram0_run0 :=
  box30499_8_gram0_run0_eq

private def box30499_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram0_run0 0 0 5 10 (80662067664412) false).map Grid.toRows)
private def box30499_8_gram0_left : Option (Grid 12) := box30499_8_gram0_leftRows.map Grid.ofRows
private theorem box30499_8_gram0_left_eq : splitChild? row30499Orientation.signs box30499_8_gram0_run0 0 0 5 10 (80662067664412) false = box30499_8_gram0_left := by decide +kernel

private def box30499_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram0_run0 0 0 5 10 (80662067664412) true).map Grid.toRows)
private def box30499_8_gram0_right : Option (Grid 12) := box30499_8_gram0_rightRows.map Grid.ofRows
private theorem box30499_8_gram0_right_eq : splitChild? row30499Orientation.signs box30499_8_gram0_run0 0 0 5 10 (80662067664412) true = box30499_8_gram0_right := by decide +kernel

private def box30499_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram0_left.bind (run row30499Orientation.signs 8 0x547195b77562712065a2215065a750a2))).map Grid.toRows)
private def box30499_8_gram1_run0 : Option (Grid 12) := box30499_8_gram1_run0Rows.map Grid.ofRows
private theorem box30499_8_gram1_run0_eq : (box30499_8_gram0_left.bind (run row30499Orientation.signs 8 0x547195b77562712065a2215065a750a2)) = box30499_8_gram1_run0 := by decide +kernel

private theorem box30499_8_gram1_run : box30499_8_gram0_left.bind (run row30499Orientation.signs 8 0x547195b77562712065a2215065a750a2) = box30499_8_gram1_run0 :=
  box30499_8_gram1_run0_eq

private def box30499_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram1_run0 0 0 5 10 (53625114574435) false).map Grid.toRows)
private def box30499_8_gram1_left : Option (Grid 12) := box30499_8_gram1_leftRows.map Grid.ofRows
private theorem box30499_8_gram1_left_eq : splitChild? row30499Orientation.signs box30499_8_gram1_run0 0 0 5 10 (53625114574435) false = box30499_8_gram1_left := by decide +kernel

private def box30499_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram1_run0 0 0 5 10 (53625114574435) true).map Grid.toRows)
private def box30499_8_gram1_right : Option (Grid 12) := box30499_8_gram1_rightRows.map Grid.ofRows
private theorem box30499_8_gram1_right_eq : splitChild? row30499Orientation.signs box30499_8_gram1_run0 0 0 5 10 (53625114574435) true = box30499_8_gram1_right := by decide +kernel

private def box30499_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram1_left.bind (run row30499Orientation.signs 31 0xb391b371b7413160712071b991b7b497b7a674a5ba75b175b76591a4ba6275626152547121507120549774a521a5a975b275b265a15475a265a250a2a152))).map Grid.toRows)
private def box30499_8_gram2_run0 : Option (Grid 12) := box30499_8_gram2_run0Rows.map Grid.ofRows
private theorem box30499_8_gram2_run0_eq : (box30499_8_gram1_left.bind (run row30499Orientation.signs 31 0xb391b371b7413160712071b991b7b497b7a674a5ba75b175b76591a4ba6275626152547121507120549774a521a5a975b275b265a15475a265a250a2a152)) = box30499_8_gram2_run0 := by decide +kernel

private theorem box30499_8_gram2_run : box30499_8_gram1_left.bind (run row30499Orientation.signs 31 0xb391b371b7413160712071b991b7b497b7a674a5ba75b175b76591a4ba6275626152547121507120549774a521a5a975b275b265a15475a265a250a2a152) = box30499_8_gram2_run0 :=
  box30499_8_gram2_run0_eq

def box30499_8_gram2 : Tree 12 := .close 31 0xb391b371b7413160712071b991b7b497b7a674a5ba75b175b76591a4ba6275626152547121507120549774a521a5a975b275b265a15475a265a250a2a152
private theorem box30499_8_gram2_checked : box30499_8_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30499_8_gram2_run (by decide +kernel)

private theorem box30499_8_gram3_run : box30499_8_gram1_right.bind (run row30499Orientation.signs 0 0x0) = box30499_8_gram1_right :=
  run_from_zero row30499Orientation.signs 0 box30499_8_gram1_right

private def box30499_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram1_right 0 0 5 10 (67143591119423) false).map Grid.toRows)
private def box30499_8_gram3_left : Option (Grid 12) := box30499_8_gram3_leftRows.map Grid.ofRows
private theorem box30499_8_gram3_left_eq : splitChild? row30499Orientation.signs box30499_8_gram1_right 0 0 5 10 (67143591119423) false = box30499_8_gram3_left := by decide +kernel

private def box30499_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram1_right 0 0 5 10 (67143591119423) true).map Grid.toRows)
private def box30499_8_gram3_right : Option (Grid 12) := box30499_8_gram3_rightRows.map Grid.ofRows
private theorem box30499_8_gram3_right_eq : splitChild? row30499Orientation.signs box30499_8_gram1_right 0 0 5 10 (67143591119423) true = box30499_8_gram3_right := by decide +kernel

private def box30499_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram3_left.bind (run row30499Orientation.signs 15 0x719591a4a1947154547195b754b791b7b49774a5a975b76575a265a2a152))).map Grid.toRows)
private def box30499_8_gram4_run0 : Option (Grid 12) := box30499_8_gram4_run0Rows.map Grid.ofRows
private theorem box30499_8_gram4_run0_eq : (box30499_8_gram3_left.bind (run row30499Orientation.signs 15 0x719591a4a1947154547195b754b791b7b49774a5a975b76575a265a2a152)) = box30499_8_gram4_run0 := by decide +kernel

private theorem box30499_8_gram4_run : box30499_8_gram3_left.bind (run row30499Orientation.signs 15 0x719591a4a1947154547195b754b791b7b49774a5a975b76575a265a2a152) = box30499_8_gram4_run0 :=
  box30499_8_gram4_run0_eq

def box30499_8_gram4 : Tree 12 := .close 15 0x719591a4a1947154547195b754b791b7b49774a5a975b76575a265a2a152
private theorem box30499_8_gram4_checked : box30499_8_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box30499_8_gram4_run (by decide +kernel)

private def box30499_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram3_right.bind (run row30499Orientation.signs 31 0x7195917595a491a4975471545471712095b754b7b49774a521a5a975b475a15470a2a082b7627562547195b754b7b49774a582a5b765b26575a265a2a152))).map Grid.toRows)
private def box30499_8_gram5_run0 : Option (Grid 12) := box30499_8_gram5_run0Rows.map Grid.ofRows
private theorem box30499_8_gram5_run0_eq : (box30499_8_gram3_right.bind (run row30499Orientation.signs 31 0x7195917595a491a4975471545471712095b754b7b49774a521a5a975b475a15470a2a082b7627562547195b754b7b49774a582a5b765b26575a265a2a152)) = box30499_8_gram5_run0 := by decide +kernel

private theorem box30499_8_gram5_run : box30499_8_gram3_right.bind (run row30499Orientation.signs 31 0x7195917595a491a4975471545471712095b754b7b49774a521a5a975b475a15470a2a082b7627562547195b754b7b49774a582a5b765b26575a265a2a152) = box30499_8_gram5_run0 :=
  box30499_8_gram5_run0_eq

def box30499_8_gram5 : Tree 12 := .close 31 0x7195917595a491a4975471545471712095b754b7b49774a521a5a975b475a15470a2a082b7627562547195b754b7b49774a582a5b765b26575a265a2a152
private theorem box30499_8_gram5_checked : box30499_8_gram5.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box30499_8_gram5_run (by decide +kernel)

def box30499_8_gram3 : Tree 12 := .split 0 0x0 5 10 (67143591119423) box30499_8_gram4 box30499_8_gram5
private theorem box30499_8_gram3_checked : box30499_8_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30499_8_gram3_run box30499_8_gram3_left_eq box30499_8_gram3_right_eq box30499_8_gram4_checked box30499_8_gram5_checked

def box30499_8_gram1 : Tree 12 := .split 8 0x547195b77562712065a2215065a750a2 5 10 (53625114574435) box30499_8_gram2 box30499_8_gram3
private theorem box30499_8_gram1_checked : box30499_8_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30499_8_gram1_run box30499_8_gram1_left_eq box30499_8_gram1_right_eq box30499_8_gram2_checked box30499_8_gram3_checked

private theorem box30499_8_gram6_run : box30499_8_gram0_right.bind (run row30499Orientation.signs 0 0x0) = box30499_8_gram0_right :=
  run_from_zero row30499Orientation.signs 0 box30499_8_gram0_right

private def box30499_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram0_right 0 0 5 10 (107699020754389) false).map Grid.toRows)
private def box30499_8_gram6_left : Option (Grid 12) := box30499_8_gram6_leftRows.map Grid.ofRows
private theorem box30499_8_gram6_left_eq : splitChild? row30499Orientation.signs box30499_8_gram0_right 0 0 5 10 (107699020754389) false = box30499_8_gram6_left := by decide +kernel

private def box30499_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram0_right 0 0 5 10 (107699020754389) true).map Grid.toRows)
private def box30499_8_gram6_right : Option (Grid 12) := box30499_8_gram6_rightRows.map Grid.ofRows
private theorem box30499_8_gram6_right_eq : splitChild? row30499Orientation.signs box30499_8_gram0_right 0 0 5 10 (107699020754389) true = box30499_8_gram6_right := by decide +kernel

private def box30499_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram6_left.bind (run row30499Orientation.signs 4 0x53a8a38232606072))).map Grid.toRows)
private def box30499_8_gram7_run0 : Option (Grid 12) := box30499_8_gram7_run0Rows.map Grid.ofRows
private theorem box30499_8_gram7_run0_eq : (box30499_8_gram6_left.bind (run row30499Orientation.signs 4 0x53a8a38232606072)) = box30499_8_gram7_run0 := by decide +kernel

private theorem box30499_8_gram7_run : box30499_8_gram6_left.bind (run row30499Orientation.signs 4 0x53a8a38232606072) = box30499_8_gram7_run0 :=
  box30499_8_gram7_run0_eq

private def box30499_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram7_run0 0 0 5 10 (94180544209400) false).map Grid.toRows)
private def box30499_8_gram7_left : Option (Grid 12) := box30499_8_gram7_leftRows.map Grid.ofRows
private theorem box30499_8_gram7_left_eq : splitChild? row30499Orientation.signs box30499_8_gram7_run0 0 0 5 10 (94180544209400) false = box30499_8_gram7_left := by decide +kernel

private def box30499_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram7_run0 0 0 5 10 (94180544209400) true).map Grid.toRows)
private def box30499_8_gram7_right : Option (Grid 12) := box30499_8_gram7_rightRows.map Grid.ofRows
private theorem box30499_8_gram7_right_eq : splitChild? row30499Orientation.signs box30499_8_gram7_run0 0 0 5 10 (94180544209400) true = box30499_8_gram7_right := by decide +kernel

private def box30499_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram7_left.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382a08254712150712095b763a75497a387a386328682b5b8658063b8a287a286a270a250a2a082ba62b7627562215095b763a782a5a375b765b26575a265a250a2))).map Grid.toRows)
private def box30499_8_gram8_run0 : Option (Grid 12) := box30499_8_gram8_run0Rows.map Grid.ofRows
private theorem box30499_8_gram8_run0_eq : (box30499_8_gram7_left.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382a08254712150712095b763a75497a387a386328682b5b8658063b8a287a286a270a250a2a082ba62b7627562215095b763a782a5a375b765b26575a265a250a2)) = box30499_8_gram8_run0 := by decide +kernel

private def box30499_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram8_run0.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382))).map Grid.toRows)
private def box30499_8_gram8_run32 : Option (Grid 12) := box30499_8_gram8_run32Rows.map Grid.ofRows
private theorem box30499_8_gram8_run32_eq : (box30499_8_gram8_run0.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382)) = box30499_8_gram8_run32 := by decide +kernel

private def box30499_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram8_run32.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b5))).map Grid.toRows)
private def box30499_8_gram8_run64 : Option (Grid 12) := box30499_8_gram8_run64Rows.map Grid.ofRows
private theorem box30499_8_gram8_run64_eq : (box30499_8_gram8_run32.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b5)) = box30499_8_gram8_run64 := by decide +kernel

private def box30499_8_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram8_run64.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382))).map Grid.toRows)
private def box30499_8_gram8_run96 : Option (Grid 12) := box30499_8_gram8_run96Rows.map Grid.ofRows
private theorem box30499_8_gram8_run96_eq : (box30499_8_gram8_run64.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382)) = box30499_8_gram8_run96 := by decide +kernel

private def box30499_8_gram8_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram8_run96.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a082))).map Grid.toRows)
private def box30499_8_gram8_run128 : Option (Grid 12) := box30499_8_gram8_run128Rows.map Grid.ofRows
private theorem box30499_8_gram8_run128_eq : (box30499_8_gram8_run96.bind (run row30499Orientation.signs 32 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a082)) = box30499_8_gram8_run128 := by decide +kernel

private def box30499_8_gram8_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram8_run128.bind (run row30499Orientation.signs 1 0x5041))).map Grid.toRows)
private def box30499_8_gram8_run160 : Option (Grid 12) := box30499_8_gram8_run160Rows.map Grid.ofRows
private theorem box30499_8_gram8_run160_eq : (box30499_8_gram8_run128.bind (run row30499Orientation.signs 1 0x5041)) = box30499_8_gram8_run160 := by decide +kernel

private theorem box30499_8_gram8_run : box30499_8_gram7_left.bind (run row30499Orientation.signs 161 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382a08254712150712095b763a75497a387a386328682b5b8658063b8a287a286a270a250a2a082ba62b7627562215095b763a782a5a375b765b26575a265a250a2) = box30499_8_gram8_run160 :=
  run_from_eq row30499Orientation.signs 32 129 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382a08254712150712095b763a75497a387a386328682b5b8658063b8a287a286a270a250a2a082ba62b7627562215095b763a782a5a375b765b26575a265a250a2 box30499_8_gram8_run0_eq (run_from_eq row30499Orientation.signs 32 97 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382 box30499_8_gram8_run32_eq (run_from_eq row30499Orientation.signs 32 65 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b5 box30499_8_gram8_run64_eq (run_from_eq row30499Orientation.signs 32 33 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382 box30499_8_gram8_run96_eq (run_from_eq row30499Orientation.signs 32 1 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a082 box30499_8_gram8_run128_eq (box30499_8_gram8_run160_eq)))))

def box30499_8_gram8 : Tree 12 := .close 161 0x504140bab0a950a854b7ba97b49774a59783a94298425471a041428092a7549774a592a542a540a5a185a975b475a194719497838163806387a284a2b0a250a2a08260726152a942984254714051a04142a0428092308120712092ba63a732a75497328674a542a521a540a5a1859175a1947194a954806386a284a270a250a2a382a0826072547140514280812071205497328682b584a574a542a571a521a59175b865a1947194806386a270a250a2a082607254714051712063a75497a38782b574a571a5a1759175b865a1947194806387a286a270a250a2a382a08260725471712063a75497a387328682b574a590a5a9759175b865806387a286a270a2a382a08254712150712095b763a75497a387a386328682b5b8658063b8a287a286a270a250a2a082ba62b7627562215095b763a782a5a375b765b26575a265a250a2
private theorem box30499_8_gram8_checked : box30499_8_gram8.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30499_8_gram8_run (by decide +kernel)

private def box30499_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram7_right.bind (run row30499Orientation.signs 28 0x50a88063b0a2a082547171b02150712050a863a75386a3758063b0a2215053a863a7a38787a286a270a250a2a08282a5ba75b26575a265a2))).map Grid.toRows)
private def box30499_8_gram9_run0 : Option (Grid 12) := box30499_8_gram9_run0Rows.map Grid.ofRows
private theorem box30499_8_gram9_run0_eq : (box30499_8_gram7_right.bind (run row30499Orientation.signs 28 0x50a88063b0a2a082547171b02150712050a863a75386a3758063b0a2215053a863a7a38787a286a270a250a2a08282a5ba75b26575a265a2)) = box30499_8_gram9_run0 := by decide +kernel

private theorem box30499_8_gram9_run : box30499_8_gram7_right.bind (run row30499Orientation.signs 28 0x50a88063b0a2a082547171b02150712050a863a75386a3758063b0a2215053a863a7a38787a286a270a250a2a08282a5ba75b26575a265a2) = box30499_8_gram9_run0 :=
  box30499_8_gram9_run0_eq

private def box30499_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram9_run0 0 0 5 10 (100939782481894) false).map Grid.toRows)
private def box30499_8_gram9_left : Option (Grid 12) := box30499_8_gram9_leftRows.map Grid.ofRows
private theorem box30499_8_gram9_left_eq : splitChild? row30499Orientation.signs box30499_8_gram9_run0 0 0 5 10 (100939782481894) false = box30499_8_gram9_left := by decide +kernel

private def box30499_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram9_run0 0 0 5 10 (100939782481894) true).map Grid.toRows)
private def box30499_8_gram9_right : Option (Grid 12) := box30499_8_gram9_rightRows.map Grid.ofRows
private theorem box30499_8_gram9_right_eq : splitChild? row30499Orientation.signs box30499_8_gram9_run0 0 0 5 10 (100939782481894) true = box30499_8_gram9_right := by decide +kernel

private def box30499_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram9_left.bind (run row30499Orientation.signs 32 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a9548073806387a286a270a260a250a2a082ba6254714051a1b071b02150712095b754b763a7b497a38787a574a582a5a975b475a375b765b265b06575a265a270a250a2a082))).map Grid.toRows)
private def box30499_8_gram10_run0 : Option (Grid 12) := box30499_8_gram10_run0Rows.map Grid.ofRows
private theorem box30499_8_gram10_run0_eq : (box30499_8_gram9_left.bind (run row30499Orientation.signs 32 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a9548073806387a286a270a260a250a2a082ba6254714051a1b071b02150712095b754b763a7b497a38787a574a582a5a975b475a375b765b265b06575a265a270a250a2a082)) = box30499_8_gram10_run0 := by decide +kernel

private def box30499_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram10_run0.bind (run row30499Orientation.signs 32 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a95480738063))).map Grid.toRows)
private def box30499_8_gram10_run32 : Option (Grid 12) := box30499_8_gram10_run32Rows.map Grid.ofRows
private theorem box30499_8_gram10_run32_eq : (box30499_8_gram10_run0.bind (run row30499Orientation.signs 32 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a95480738063)) = box30499_8_gram10_run32 := by decide +kernel

private def box30499_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram10_run32.bind (run row30499Orientation.signs 14 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a194))).map Grid.toRows)
private def box30499_8_gram10_run64 : Option (Grid 12) := box30499_8_gram10_run64Rows.map Grid.ofRows
private theorem box30499_8_gram10_run64_eq : (box30499_8_gram10_run32.bind (run row30499Orientation.signs 14 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a194)) = box30499_8_gram10_run64 := by decide +kernel

private theorem box30499_8_gram10_run : box30499_8_gram9_left.bind (run row30499Orientation.signs 78 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a9548073806387a286a270a260a250a2a082ba6254714051a1b071b02150712095b754b763a7b497a38787a574a582a5a975b475a375b765b265b06575a265a270a250a2a082) = box30499_8_gram10_run64 :=
  run_from_eq row30499Orientation.signs 32 46 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a9548073806387a286a270a260a250a2a082ba6254714051a1b071b02150712095b754b763a7b497a38787a574a582a5a975b475a375b765b265b06575a265a270a250a2a082 box30499_8_gram10_run0_eq (run_from_eq row30499Orientation.signs 32 14 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a95480738063 box30499_8_gram10_run32_eq (box30499_8_gram10_run64_eq))

def box30499_8_gram10 : Tree 12 := .close 78 0x542142a02180214042ba40ba54b7b49774a581a57495b475b0a4a19497838063a953985398a2b0a2a382a0826072a9425471405142a09230712092ba53a863a732a75497a3875386328642a521a590a540a5a9759175a9548073806387a286a270a260a250a2a082ba6254714051a1b071b02150712095b754b763a7b497a38787a574a582a5a975b475a375b765b265b06575a265a270a250a2a082
private theorem box30499_8_gram10_checked : box30499_8_gram10.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box30499_8_gram10_run (by decide +kernel)

private def box30499_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram9_right.bind (run row30499Orientation.signs 32 0x9754978398539843874384a29842547142a0712043b995b7549792b684a521a59675b475b3754375975370a2a08254714051a1b071b02150712053a895b75497a387538621a58063975387a286a2b0a270a260a250a240a2a082a1b0215053a850a895b763a7a387538687a582a542a5ba75b175b765b265b06575a265a250a2))).map Grid.toRows)
private def box30499_8_gram11_run0 : Option (Grid 12) := box30499_8_gram11_run0Rows.map Grid.ofRows
private theorem box30499_8_gram11_run0_eq : (box30499_8_gram9_right.bind (run row30499Orientation.signs 32 0x9754978398539843874384a29842547142a0712043b995b7549792b684a521a59675b475b3754375975370a2a08254714051a1b071b02150712053a895b75497a387538621a58063975387a286a2b0a270a260a250a240a2a082a1b0215053a850a895b763a7a387538687a582a542a5ba75b175b765b265b06575a265a250a2)) = box30499_8_gram11_run0 := by decide +kernel

private def box30499_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram11_run0.bind (run row30499Orientation.signs 32 0x9754978398539843874384a29842547142a0712043b995b7549792b684a521a59675b475b3754375975370a2a08254714051a1b071b02150712053a895b75497))).map Grid.toRows)
private def box30499_8_gram11_run32 : Option (Grid 12) := box30499_8_gram11_run32Rows.map Grid.ofRows
private theorem box30499_8_gram11_run32_eq : (box30499_8_gram11_run0.bind (run row30499Orientation.signs 32 0x9754978398539843874384a29842547142a0712043b995b7549792b684a521a59675b475b3754375975370a2a08254714051a1b071b02150712053a895b75497)) = box30499_8_gram11_run32 := by decide +kernel

private theorem box30499_8_gram11_run : box30499_8_gram9_right.bind (run row30499Orientation.signs 64 0x9754978398539843874384a29842547142a0712043b995b7549792b684a521a59675b475b3754375975370a2a08254714051a1b071b02150712053a895b75497a387538621a58063975387a286a2b0a270a260a250a240a2a082a1b0215053a850a895b763a7a387538687a582a542a5ba75b175b765b265b06575a265a250a2) = box30499_8_gram11_run32 :=
  run_from_eq row30499Orientation.signs 32 32 0x9754978398539843874384a29842547142a0712043b995b7549792b684a521a59675b475b3754375975370a2a08254714051a1b071b02150712053a895b75497a387538621a58063975387a286a2b0a270a260a250a240a2a082a1b0215053a850a895b763a7a387538687a582a542a5ba75b175b765b265b06575a265a250a2 box30499_8_gram11_run0_eq (box30499_8_gram11_run32_eq)

def box30499_8_gram11 : Tree 12 := .close 64 0x9754978398539843874384a29842547142a0712043b995b7549792b684a521a59675b475b3754375975370a2a08254714051a1b071b02150712053a895b75497a387538621a58063975387a286a2b0a270a260a250a240a2a082a1b0215053a850a895b763a7a387538687a582a542a5ba75b175b765b265b06575a265a250a2
private theorem box30499_8_gram11_checked : box30499_8_gram11.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box30499_8_gram11_run (by decide +kernel)

def box30499_8_gram9 : Tree 12 := .split 28 0x50a88063b0a2a082547171b02150712050a863a75386a3758063b0a2215053a863a7a38787a286a270a250a2a08282a5ba75b26575a265a2 5 10 (100939782481894) box30499_8_gram10 box30499_8_gram11
private theorem box30499_8_gram9_checked : box30499_8_gram9.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box30499_8_gram9_run box30499_8_gram9_left_eq box30499_8_gram9_right_eq box30499_8_gram10_checked box30499_8_gram11_checked

def box30499_8_gram7 : Tree 12 := .split 4 0x53a8a38232606072 5 10 (94180544209400) box30499_8_gram8 box30499_8_gram9
private theorem box30499_8_gram7_checked : box30499_8_gram7.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30499_8_gram7_run box30499_8_gram7_left_eq box30499_8_gram7_right_eq box30499_8_gram8_checked box30499_8_gram9_checked

private def box30499_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram6_right.bind (run row30499Orientation.signs 32 0x92ba82b542a5b175b0a270a2a082a942547171b0b8a092ba82b542a5b175806386a2a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562547171b0b8a065b782b542a6a9756475b175806386a27562547171b0b8a065b78063b0a2ba627562a5b765b7b7a5b2a5a37565a2ba52))).map Grid.toRows)
private def box30499_8_gram12_run0 : Option (Grid 12) := box30499_8_gram12_run0Rows.map Grid.ofRows
private theorem box30499_8_gram12_run0_eq : (box30499_8_gram6_right.bind (run row30499Orientation.signs 32 0x92ba82b542a5b175b0a270a2a082a942547171b0b8a092ba82b542a5b175806386a2a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562547171b0b8a065b782b542a6a9756475b175806386a27562547171b0b8a065b78063b0a2ba627562a5b765b7b7a5b2a5a37565a2ba52)) = box30499_8_gram12_run0 := by decide +kernel

private def box30499_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram12_run0.bind (run row30499Orientation.signs 29 0x92ba82b542a5b175b0a270a2a082a942547171b0b8a092ba82b542a5b175806386a2a942547171b0b8a092ba63a7a38782b542a5b175806387a2))).map Grid.toRows)
private def box30499_8_gram12_run32 : Option (Grid 12) := box30499_8_gram12_run32Rows.map Grid.ofRows
private theorem box30499_8_gram12_run32_eq : (box30499_8_gram12_run0.bind (run row30499Orientation.signs 29 0x92ba82b542a5b175b0a270a2a082a942547171b0b8a092ba82b542a5b175806386a2a942547171b0b8a092ba63a7a38782b542a5b175806387a2)) = box30499_8_gram12_run32 := by decide +kernel

private theorem box30499_8_gram12_run : box30499_8_gram6_right.bind (run row30499Orientation.signs 61 0x92ba82b542a5b175b0a270a2a082a942547171b0b8a092ba82b542a5b175806386a2a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562547171b0b8a065b782b542a6a9756475b175806386a27562547171b0b8a065b78063b0a2ba627562a5b765b7b7a5b2a5a37565a2ba52) = box30499_8_gram12_run32 :=
  run_from_eq row30499Orientation.signs 32 29 0x92ba82b542a5b175b0a270a2a082a942547171b0b8a092ba82b542a5b175806386a2a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562547171b0b8a065b782b542a6a9756475b175806386a27562547171b0b8a065b78063b0a2ba627562a5b765b7b7a5b2a5a37565a2ba52 box30499_8_gram12_run0_eq (box30499_8_gram12_run32_eq)

private def box30499_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram12_run32 0 0 5 10 (120287841653316) false).map Grid.toRows)
private def box30499_8_gram12_left : Option (Grid 12) := box30499_8_gram12_leftRows.map Grid.ofRows
private theorem box30499_8_gram12_left_eq : splitChild? row30499Orientation.signs box30499_8_gram12_run32 0 0 5 10 (120287841653316) false = box30499_8_gram12_left := by decide +kernel

private def box30499_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_8_gram12_run32 0 0 5 10 (120287841653316) true).map Grid.toRows)
private def box30499_8_gram12_right : Option (Grid 12) := box30499_8_gram12_rightRows.map Grid.ofRows
private theorem box30499_8_gram12_right_eq : splitChild? row30499Orientation.signs box30499_8_gram12_run32 0 0 5 10 (120287841653316) true = box30499_8_gram12_right := by decide +kernel

private def box30499_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram12_left.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082a942547171b092ba95b782b5b8a542a5ba75b175b86586a275a265a2b0a270a2a082a942547171b0))).map Grid.toRows)
private def box30499_8_gram13_run0 : Option (Grid 12) := box30499_8_gram13_run0Rows.map Grid.ofRows
private theorem box30499_8_gram13_run0_eq : (box30499_8_gram12_left.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082a942547171b092ba95b782b5b8a542a5ba75b175b86586a275a265a2b0a270a2a082a942547171b0)) = box30499_8_gram13_run0 := by decide +kernel

private def box30499_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram13_run0.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082))).map Grid.toRows)
private def box30499_8_gram13_run32 : Option (Grid 12) := box30499_8_gram13_run32Rows.map Grid.ofRows
private theorem box30499_8_gram13_run32_eq : (box30499_8_gram13_run0.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082)) = box30499_8_gram13_run32 := by decide +kernel

private def box30499_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram13_run32.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842))).map Grid.toRows)
private def box30499_8_gram13_run64 : Option (Grid 12) := box30499_8_gram13_run64Rows.map Grid.ofRows
private theorem box30499_8_gram13_run64_eq : (box30499_8_gram13_run32.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842)) = box30499_8_gram13_run64 := by decide +kernel

private def box30499_8_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram13_run64.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b0))).map Grid.toRows)
private def box30499_8_gram13_run96 : Option (Grid 12) := box30499_8_gram13_run96Rows.map Grid.ofRows
private theorem box30499_8_gram13_run96_eq : (box30499_8_gram13_run64.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b0)) = box30499_8_gram13_run96 := by decide +kernel

private def box30499_8_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram13_run96.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375))).map Grid.toRows)
private def box30499_8_gram13_run128 : Option (Grid 12) := box30499_8_gram13_run128Rows.map Grid.ofRows
private theorem box30499_8_gram13_run128_eq : (box30499_8_gram13_run96.bind (run row30499Orientation.signs 32 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375)) = box30499_8_gram13_run128 := by decide +kernel

private def box30499_8_gram13_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram13_run128.bind (run row30499Orientation.signs 11 0x8051504140212180812050a8549781a521a5a1b4a154))).map Grid.toRows)
private def box30499_8_gram13_run160 : Option (Grid 12) := box30499_8_gram13_run160Rows.map Grid.ofRows
private theorem box30499_8_gram13_run160_eq : (box30499_8_gram13_run128.bind (run row30499Orientation.signs 11 0x8051504140212180812050a8549781a521a5a1b4a154)) = box30499_8_gram13_run160 := by decide +kernel

private theorem box30499_8_gram13_run : box30499_8_gram12_left.bind (run row30499Orientation.signs 171 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082a942547171b092ba95b782b5b8a542a5ba75b175b86586a275a265a2b0a270a2a082a942547171b0) = box30499_8_gram13_run160 :=
  run_from_eq row30499Orientation.signs 32 139 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082a942547171b092ba95b782b5b8a542a5ba75b175b86586a275a265a2b0a270a2a082a942547171b0 box30499_8_gram13_run0_eq (run_from_eq row30499Orientation.signs 32 107 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082 box30499_8_gram13_run32_eq (run_from_eq row30499Orientation.signs 32 75 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842 box30499_8_gram13_run64_eq (run_from_eq row30499Orientation.signs 32 43 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b0 box30499_8_gram13_run96_eq (run_from_eq row30499Orientation.signs 32 11 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375 box30499_8_gram13_run128_eq (box30499_8_gram13_run160_eq)))))

def box30499_8_gram13 : Tree 12 := .close 171 0x8051504140212180812050a8549781a521a5a1b4a15497839842a0424051a1b04280215092ba50a895b792a7b4975497b1759783806384a2a9429842a0424051504171b092ba50a895b763a792a7549742a5b475a375b17521949783806387a284a240a2a9429842547171b092ba53a895b763a7a38782b542a5a375b1759175b86571949274978387a286a284a2a9429842547171b092ba53a882b542a5b1759175b8657194978387a286a284a2a9429842547171b092ba95b782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba95b7a38782b542a5b1759175b8657194978387a286a284a2b0a2a082a9429842547171b092ba82b542a5b1759175b86586a284a2b0a270a2a082a942547171b092ba82b542a5b175b86586a2b0a270a2a082a942547171b092ba95b782b5b8a542a5ba75b175b86586a275a265a2b0a270a2a082a942547171b0
private theorem box30499_8_gram13_checked : box30499_8_gram13.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box30499_8_gram13_run (by decide +kernel)

private def box30499_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_8_gram12_right.bind (run row30499Orientation.signs 9 0x6310318681a5617561a4a15465a254a2a1b0))).map Grid.toRows)
private def box30499_8_gram14_run0 : Option (Grid 12) := box30499_8_gram14_run0Rows.map Grid.ofRows
private theorem box30499_8_gram14_run0_eq : (box30499_8_gram12_right.bind (run row30499Orientation.signs 9 0x6310318681a5617561a4a15465a254a2a1b0)) = box30499_8_gram14_run0 := by decide +kernel

private theorem box30499_8_gram14_run : box30499_8_gram12_right.bind (run row30499Orientation.signs 9 0x6310318681a5617561a4a15465a254a2a1b0) = box30499_8_gram14_run0 :=
  box30499_8_gram14_run0_eq

def box30499_8_gram14 : Tree 12 := .close 9 0x6310318681a5617561a4a15465a254a2a1b0
private theorem box30499_8_gram14_checked : box30499_8_gram14.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box30499_8_gram14_run (by decide +kernel)

def box30499_8_gram12 : Tree 12 := .split 61 0x92ba82b542a5b175b0a270a2a082a942547171b0b8a092ba82b542a5b175806386a2a942547171b0b8a092ba63a7a38782b542a5b175806387a286a2b0a270a2a0827562547171b0b8a065b782b542a6a9756475b175806386a27562547171b0b8a065b78063b0a2ba627562a5b765b7b7a5b2a5a37565a2ba52 5 10 (120287841653316) box30499_8_gram13 box30499_8_gram14
private theorem box30499_8_gram12_checked : box30499_8_gram12.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box30499_8_gram12_run box30499_8_gram12_left_eq box30499_8_gram12_right_eq box30499_8_gram13_checked box30499_8_gram14_checked

def box30499_8_gram6 : Tree 12 := .split 0 0x0 5 10 (107699020754389) box30499_8_gram7 box30499_8_gram12
private theorem box30499_8_gram6_checked : box30499_8_gram6.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_8_gram6_run box30499_8_gram6_left_eq box30499_8_gram6_right_eq box30499_8_gram7_checked box30499_8_gram12_checked

def box30499_8_gram0 : Tree 12 := .split 9 0x70a2a07265b742a7549770a6a0828762a062 5 10 (80662067664412) box30499_8_gram1 box30499_8_gram6
private theorem box30499_8_gram0_checked : box30499_8_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_8_start = true :=
  Tree.checkToFrom_split_eq box30499_8_gram0_run box30499_8_gram0_left_eq box30499_8_gram0_right_eq box30499_8_gram1_checked box30499_8_gram6_checked

def box30499_8 : CoherenceTree 12 := .box box30499_8_gram0

theorem box30499_8_checked : box30499_8.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30499_8_gram0)
    box30499_8_start_eq box30499_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

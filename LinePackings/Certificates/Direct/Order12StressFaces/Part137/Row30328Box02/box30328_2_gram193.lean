module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box02.Bounds

/-! # Gram checks for row 30328 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_2_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram89_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7))).map Grid.toRows)
private def box30328_2_gram193_run0 : Option (Grid 12) := box30328_2_gram193_run0Rows.map Grid.ofRows
private theorem box30328_2_gram193_run0_eq : (box30328_2_gram89_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7)) = box30328_2_gram193_run0 := by decide +kernel

private theorem box30328_2_gram193_run : box30328_2_gram89_right.bind (run row30328Orientation.signs 4 0x75a6605265b765a7) = box30328_2_gram193_run0 :=
  box30328_2_gram193_run0_eq

private def box30328_2_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram193_run0 0 0 0 5 (156926711306594) false).map Grid.toRows)
private def box30328_2_gram193_left : Option (Grid 12) := box30328_2_gram193_leftRows.map Grid.ofRows
private theorem box30328_2_gram193_left_eq : splitChild? row30328Orientation.signs box30328_2_gram193_run0 0 0 0 5 (156926711306594) false = box30328_2_gram193_left := by decide +kernel

private def box30328_2_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram193_run0 0 0 0 5 (156926711306594) true).map Grid.toRows)
private def box30328_2_gram193_right : Option (Grid 12) := box30328_2_gram193_rightRows.map Grid.ofRows
private theorem box30328_2_gram193_right_eq : splitChild? row30328Orientation.signs box30328_2_gram193_run0 0 0 0 5 (156926711306594) true = box30328_2_gram193_right := by decide +kernel

private def box30328_2_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram193_left.bind (run row30328Orientation.signs 18 0x50a770a6a076a6b5ba756052a05165707560a120a076a6b5ba75a0626052a05165702150))).map Grid.toRows)
private def box30328_2_gram194_run0 : Option (Grid 12) := box30328_2_gram194_run0Rows.map Grid.ofRows
private theorem box30328_2_gram194_run0_eq : (box30328_2_gram193_left.bind (run row30328Orientation.signs 18 0x50a770a6a076a6b5ba756052a05165707560a120a076a6b5ba75a0626052a05165702150)) = box30328_2_gram194_run0 := by decide +kernel

private theorem box30328_2_gram194_run : box30328_2_gram193_left.bind (run row30328Orientation.signs 18 0x50a770a6a076a6b5ba756052a05165707560a120a076a6b5ba75a0626052a05165702150) = box30328_2_gram194_run0 :=
  box30328_2_gram194_run0_eq

def box30328_2_gram194 : Tree 12 := .close 18 0x50a770a6a076a6b5ba756052a05165707560a120a076a6b5ba75a0626052a05165702150
private theorem box30328_2_gram194_checked : box30328_2_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram193_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram194_run (by decide +kernel)

private def box30328_2_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram193_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_2_gram195_run0 : Option (Grid 12) := box30328_2_gram195_run0Rows.map Grid.ofRows
private theorem box30328_2_gram195_run0_eq : (box30328_2_gram193_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_2_gram195_run0 := by decide +kernel

private theorem box30328_2_gram195_run : box30328_2_gram193_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_2_gram195_run0 :=
  box30328_2_gram195_run0_eq

private def box30328_2_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram195_run0 0 0 0 7 (62096059921958) false).map Grid.toRows)
private def box30328_2_gram195_left : Option (Grid 12) := box30328_2_gram195_leftRows.map Grid.ofRows
private theorem box30328_2_gram195_left_eq : splitChild? row30328Orientation.signs box30328_2_gram195_run0 0 0 0 7 (62096059921958) false = box30328_2_gram195_left := by decide +kernel

private def box30328_2_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram195_run0 0 0 0 7 (62096059921958) true).map Grid.toRows)
private def box30328_2_gram195_right : Option (Grid 12) := box30328_2_gram195_rightRows.map Grid.ofRows
private theorem box30328_2_gram195_right_eq : splitChild? row30328Orientation.signs box30328_2_gram195_run0 0 0 0 7 (62096059921958) true = box30328_2_gram195_right := by decide +kernel

private def box30328_2_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram195_left.bind (run row30328Orientation.signs 8 0x60755062657075606520506260526570))).map Grid.toRows)
private def box30328_2_gram196_run0 : Option (Grid 12) := box30328_2_gram196_run0Rows.map Grid.ofRows
private theorem box30328_2_gram196_run0_eq : (box30328_2_gram195_left.bind (run row30328Orientation.signs 8 0x60755062657075606520506260526570)) = box30328_2_gram196_run0 := by decide +kernel

private theorem box30328_2_gram196_run : box30328_2_gram195_left.bind (run row30328Orientation.signs 8 0x60755062657075606520506260526570) = box30328_2_gram196_run0 :=
  box30328_2_gram196_run0_eq

def box30328_2_gram196 : Tree 12 := .close 8 0x60755062657075606520506260526570
private theorem box30328_2_gram196_checked : box30328_2_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram196_run (by decide +kernel)

private def box30328_2_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram195_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_2_gram197_run0 : Option (Grid 12) := box30328_2_gram197_run0Rows.map Grid.ofRows
private theorem box30328_2_gram197_run0_eq : (box30328_2_gram195_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_2_gram197_run0 := by decide +kernel

private theorem box30328_2_gram197_run : box30328_2_gram195_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_2_gram197_run0 :=
  box30328_2_gram197_run0_eq

private def box30328_2_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram197_run0 0 0 5 7 (-69973799230109) false).map Grid.toRows)
private def box30328_2_gram197_left : Option (Grid 12) := box30328_2_gram197_leftRows.map Grid.ofRows
private theorem box30328_2_gram197_left_eq : splitChild? row30328Orientation.signs box30328_2_gram197_run0 0 0 5 7 (-69973799230109) false = box30328_2_gram197_left := by decide +kernel

private def box30328_2_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram197_run0 0 0 5 7 (-69973799230109) true).map Grid.toRows)
private def box30328_2_gram197_right : Option (Grid 12) := box30328_2_gram197_rightRows.map Grid.ofRows
private theorem box30328_2_gram197_right_eq : splitChild? row30328Orientation.signs box30328_2_gram197_run0 0 0 5 7 (-69973799230109) true = box30328_2_gram197_right := by decide +kernel

private def box30328_2_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram197_left.bind (run row30328Orientation.signs 7 0x8073605265b772a687b5a6b5ba75))).map Grid.toRows)
private def box30328_2_gram198_run0 : Option (Grid 12) := box30328_2_gram198_run0Rows.map Grid.ofRows
private theorem box30328_2_gram198_run0_eq : (box30328_2_gram197_left.bind (run row30328Orientation.signs 7 0x8073605265b772a687b5a6b5ba75)) = box30328_2_gram198_run0 := by decide +kernel

private theorem box30328_2_gram198_run : box30328_2_gram197_left.bind (run row30328Orientation.signs 7 0x8073605265b772a687b5a6b5ba75) = box30328_2_gram198_run0 :=
  box30328_2_gram198_run0_eq

private def box30328_2_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram198_run0 0 0 0 5 (180634374152753) false).map Grid.toRows)
private def box30328_2_gram198_left : Option (Grid 12) := box30328_2_gram198_leftRows.map Grid.ofRows
private theorem box30328_2_gram198_left_eq : splitChild? row30328Orientation.signs box30328_2_gram198_run0 0 0 0 5 (180634374152753) false = box30328_2_gram198_left := by decide +kernel

private def box30328_2_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram198_run0 0 0 0 5 (180634374152753) true).map Grid.toRows)
private def box30328_2_gram198_right : Option (Grid 12) := box30328_2_gram198_rightRows.map Grid.ofRows
private theorem box30328_2_gram198_right_eq : splitChild? row30328Orientation.signs box30328_2_gram198_run0 0 0 0 5 (180634374152753) true = box30328_2_gram198_right := by decide +kernel

private def box30328_2_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram198_left.bind (run row30328Orientation.signs 23 0x60b880b6b06580736052867087606520b0a78065b0526052a051867065706520a120b2a6a076a6b5605265702150))).map Grid.toRows)
private def box30328_2_gram199_run0 : Option (Grid 12) := box30328_2_gram199_run0Rows.map Grid.ofRows
private theorem box30328_2_gram199_run0_eq : (box30328_2_gram198_left.bind (run row30328Orientation.signs 23 0x60b880b6b06580736052867087606520b0a78065b0526052a051867065706520a120b2a6a076a6b5605265702150)) = box30328_2_gram199_run0 := by decide +kernel

private theorem box30328_2_gram199_run : box30328_2_gram198_left.bind (run row30328Orientation.signs 23 0x60b880b6b06580736052867087606520b0a78065b0526052a051867065706520a120b2a6a076a6b5605265702150) = box30328_2_gram199_run0 :=
  box30328_2_gram199_run0_eq

def box30328_2_gram199 : Tree 12 := .close 23 0x60b880b6b06580736052867087606520b0a78065b0526052a051867065706520a120b2a6a076a6b5605265702150
private theorem box30328_2_gram199_checked : box30328_2_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram198_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram199_run (by decide +kernel)

private def box30328_2_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram198_right.bind (run row30328Orientation.signs 19 0x867580736052652087656052652060526520605265206052652072b5a0526052b25121506520))).map Grid.toRows)
private def box30328_2_gram200_run0 : Option (Grid 12) := box30328_2_gram200_run0Rows.map Grid.ofRows
private theorem box30328_2_gram200_run0_eq : (box30328_2_gram198_right.bind (run row30328Orientation.signs 19 0x867580736052652087656052652060526520605265206052652072b5a0526052b25121506520)) = box30328_2_gram200_run0 := by decide +kernel

private theorem box30328_2_gram200_run : box30328_2_gram198_right.bind (run row30328Orientation.signs 19 0x867580736052652087656052652060526520605265206052652072b5a0526052b25121506520) = box30328_2_gram200_run0 :=
  box30328_2_gram200_run0_eq

private def box30328_2_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram200_run0 0 0 0 7 (85803722768117) false).map Grid.toRows)
private def box30328_2_gram200_left : Option (Grid 12) := box30328_2_gram200_leftRows.map Grid.ofRows
private theorem box30328_2_gram200_left_eq : splitChild? row30328Orientation.signs box30328_2_gram200_run0 0 0 0 7 (85803722768117) false = box30328_2_gram200_left := by decide +kernel

private def box30328_2_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_2_gram200_run0 0 0 0 7 (85803722768117) true).map Grid.toRows)
private def box30328_2_gram200_right : Option (Grid 12) := box30328_2_gram200_rightRows.map Grid.ofRows
private theorem box30328_2_gram200_right_eq : splitChild? row30328Orientation.signs box30328_2_gram200_run0 0 0 0 7 (85803722768117) true = box30328_2_gram200_right := by decide +kernel

private def box30328_2_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram200_left.bind (run row30328Orientation.signs 26 0x85626580867087608560825087308230652082b680b68073b062605286706570327087606520b0a78073605272a0867065708760))).map Grid.toRows)
private def box30328_2_gram201_run0 : Option (Grid 12) := box30328_2_gram201_run0Rows.map Grid.ofRows
private theorem box30328_2_gram201_run0_eq : (box30328_2_gram200_left.bind (run row30328Orientation.signs 26 0x85626580867087608560825087308230652082b680b68073b062605286706570327087606520b0a78073605272a0867065708760)) = box30328_2_gram201_run0 := by decide +kernel

private theorem box30328_2_gram201_run : box30328_2_gram200_left.bind (run row30328Orientation.signs 26 0x85626580867087608560825087308230652082b680b68073b062605286706570327087606520b0a78073605272a0867065708760) = box30328_2_gram201_run0 :=
  box30328_2_gram201_run0_eq

def box30328_2_gram201 : Tree 12 := .close 26 0x85626580867087608560825087308230652082b680b68073b062605286706570327087606520b0a78073605272a0867065708760
private theorem box30328_2_gram201_checked : box30328_2_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_2_gram201_run (by decide +kernel)

private def box30328_2_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram200_right.bind (run row30328Orientation.signs 13 0x852082b68073805282a0867087608230a8b782b6a07380733270))).map Grid.toRows)
private def box30328_2_gram202_run0 : Option (Grid 12) := box30328_2_gram202_run0Rows.map Grid.ofRows
private theorem box30328_2_gram202_run0_eq : (box30328_2_gram200_right.bind (run row30328Orientation.signs 13 0x852082b68073805282a0867087608230a8b782b6a07380733270)) = box30328_2_gram202_run0 := by decide +kernel

private theorem box30328_2_gram202_run : box30328_2_gram200_right.bind (run row30328Orientation.signs 13 0x852082b68073805282a0867087608230a8b782b6a07380733270) = box30328_2_gram202_run0 :=
  box30328_2_gram202_run0_eq

def box30328_2_gram202 : Tree 12 := .close 13 0x852082b68073805282a0867087608230a8b782b6a07380733270
private theorem box30328_2_gram202_checked : box30328_2_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram202_run (by decide +kernel)

def box30328_2_gram200 : Tree 12 := .split 19 0x867580736052652087656052652060526520605265206052652072b5a0526052b25121506520 0 7 (85803722768117) box30328_2_gram201 box30328_2_gram202
private theorem box30328_2_gram200_checked : box30328_2_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram200_run box30328_2_gram200_left_eq box30328_2_gram200_right_eq box30328_2_gram201_checked box30328_2_gram202_checked

def box30328_2_gram198 : Tree 12 := .split 7 0x8073605265b772a687b5a6b5ba75 0 5 (180634374152753) box30328_2_gram199 box30328_2_gram200
private theorem box30328_2_gram198_checked : box30328_2_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram197_left = true :=
  Tree.checkToFrom_split_eq box30328_2_gram198_run box30328_2_gram198_left_eq box30328_2_gram198_right_eq box30328_2_gram199_checked box30328_2_gram200_checked

private def box30328_2_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_2_gram197_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_2_gram203_run0 : Option (Grid 12) := box30328_2_gram203_run0Rows.map Grid.ofRows
private theorem box30328_2_gram203_run0_eq : (box30328_2_gram197_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_2_gram203_run0 := by decide +kernel

private theorem box30328_2_gram203_run : box30328_2_gram197_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_2_gram203_run0 :=
  box30328_2_gram203_run0_eq

def box30328_2_gram203 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_2_gram203_checked : box30328_2_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram197_right = true :=
  Tree.checkToFrom_close_eq box30328_2_gram203_run (by decide +kernel)

def box30328_2_gram197 : Tree 12 := .split 1 0xa073 5 7 (-69973799230109) box30328_2_gram198 box30328_2_gram203
private theorem box30328_2_gram197_checked : box30328_2_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram195_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram197_run box30328_2_gram197_left_eq box30328_2_gram197_right_eq box30328_2_gram198_checked box30328_2_gram203_checked

def box30328_2_gram195 : Tree 12 := .split 1 0xa052 0 7 (62096059921958) box30328_2_gram196 box30328_2_gram197
private theorem box30328_2_gram195_checked : box30328_2_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram195_run box30328_2_gram195_left_eq box30328_2_gram195_right_eq box30328_2_gram196_checked box30328_2_gram197_checked

def box30328_2_gram193 : Tree 12 := .split 4 0x75a6605265b765a7 0 5 (156926711306594) box30328_2_gram194 box30328_2_gram195
theorem box30328_2_gram193_checked : box30328_2_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_2_gram89_right = true :=
  Tree.checkToFrom_split_eq box30328_2_gram193_run box30328_2_gram193_left_eq box30328_2_gram193_right_eq box30328_2_gram194_checked box30328_2_gram195_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

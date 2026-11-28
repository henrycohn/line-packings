module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box11.Bounds

/-! # Gram checks for row 27654 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27654_11_gram34_run : box27654_11_gram26_right.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram26_right :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram26_right

private def box27654_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram26_right 0 0 1 7 (-79974951329477) false).map Grid.toRows)
private def box27654_11_gram34_left : Option (Grid 12) := box27654_11_gram34_leftRows.map Grid.ofRows
private theorem box27654_11_gram34_left_eq : splitChild? row27654Orientation.signs box27654_11_gram26_right 0 0 1 7 (-79974951329477) false = box27654_11_gram34_left := by decide +kernel

private def box27654_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram26_right 0 0 1 7 (-79974951329477) true).map Grid.toRows)
private def box27654_11_gram34_right : Option (Grid 12) := box27654_11_gram34_rightRows.map Grid.ofRows
private theorem box27654_11_gram34_right_eq : splitChild? row27654Orientation.signs box27654_11_gram26_right 0 0 1 7 (-79974951329477) true = box27654_11_gram34_right := by decide +kernel

private theorem box27654_11_gram35_run : box27654_11_gram34_left.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram34_left :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram34_left

private def box27654_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram34_left 0 0 0 7 (107314887375130) false).map Grid.toRows)
private def box27654_11_gram35_left : Option (Grid 12) := box27654_11_gram35_leftRows.map Grid.ofRows
private theorem box27654_11_gram35_left_eq : splitChild? row27654Orientation.signs box27654_11_gram34_left 0 0 0 7 (107314887375130) false = box27654_11_gram35_left := by decide +kernel

private def box27654_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram34_left 0 0 0 7 (107314887375130) true).map Grid.toRows)
private def box27654_11_gram35_right : Option (Grid 12) := box27654_11_gram35_rightRows.map Grid.ofRows
private theorem box27654_11_gram35_right_eq : splitChild? row27654Orientation.signs box27654_11_gram34_left 0 0 0 7 (107314887375130) true = box27654_11_gram35_right := by decide +kernel

private def box27654_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram35_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787212170))).map Grid.toRows)
private def box27654_11_gram36_run0 : Option (Grid 12) := box27654_11_gram36_run0Rows.map Grid.ofRows
private theorem box27654_11_gram36_run0_eq : (box27654_11_gram35_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787212170)) = box27654_11_gram36_run0 := by decide +kernel

private theorem box27654_11_gram36_run : box27654_11_gram35_left.bind (run row27654Orientation.signs 5 0xb07242b7b28787212170) = box27654_11_gram36_run0 :=
  box27654_11_gram36_run0_eq

private def box27654_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram36_run0 0 0 1 7 (-89054781483540) false).map Grid.toRows)
private def box27654_11_gram36_left : Option (Grid 12) := box27654_11_gram36_leftRows.map Grid.ofRows
private theorem box27654_11_gram36_left_eq : splitChild? row27654Orientation.signs box27654_11_gram36_run0 0 0 1 7 (-89054781483540) false = box27654_11_gram36_left := by decide +kernel

private def box27654_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram36_run0 0 0 1 7 (-89054781483540) true).map Grid.toRows)
private def box27654_11_gram36_right : Option (Grid 12) := box27654_11_gram36_rightRows.map Grid.ofRows
private theorem box27654_11_gram36_right_eq : splitChild? row27654Orientation.signs box27654_11_gram36_run0 0 0 1 7 (-89054781483540) true = box27654_11_gram36_right := by decide +kernel

private def box27654_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram36_left.bind (run row27654Orientation.signs 5 0x73414350954054715071))).map Grid.toRows)
private def box27654_11_gram37_run0 : Option (Grid 12) := box27654_11_gram37_run0Rows.map Grid.ofRows
private theorem box27654_11_gram37_run0_eq : (box27654_11_gram36_left.bind (run row27654Orientation.signs 5 0x73414350954054715071)) = box27654_11_gram37_run0 := by decide +kernel

private theorem box27654_11_gram37_run : box27654_11_gram36_left.bind (run row27654Orientation.signs 5 0x73414350954054715071) = box27654_11_gram37_run0 :=
  box27654_11_gram37_run0_eq

private def box27654_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram37_run0 0 0 0 7 (102068368019302) false).map Grid.toRows)
private def box27654_11_gram37_left : Option (Grid 12) := box27654_11_gram37_leftRows.map Grid.ofRows
private theorem box27654_11_gram37_left_eq : splitChild? row27654Orientation.signs box27654_11_gram37_run0 0 0 0 7 (102068368019302) false = box27654_11_gram37_left := by decide +kernel

private def box27654_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram37_run0 0 0 0 7 (102068368019302) true).map Grid.toRows)
private def box27654_11_gram37_right : Option (Grid 12) := box27654_11_gram37_rightRows.map Grid.ofRows
private theorem box27654_11_gram37_right_eq : splitChild? row27654Orientation.signs box27654_11_gram37_run0 0 0 0 7 (102068368019302) true = box27654_11_gram37_right := by decide +kernel

private def box27654_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram37_left.bind (run row27654Orientation.signs 3 0xb07280728721))).map Grid.toRows)
private def box27654_11_gram38_run0 : Option (Grid 12) := box27654_11_gram38_run0Rows.map Grid.ofRows
private theorem box27654_11_gram38_run0_eq : (box27654_11_gram37_left.bind (run row27654Orientation.signs 3 0xb07280728721)) = box27654_11_gram38_run0 := by decide +kernel

private theorem box27654_11_gram38_run : box27654_11_gram37_left.bind (run row27654Orientation.signs 3 0xb07280728721) = box27654_11_gram38_run0 :=
  box27654_11_gram38_run0_eq

private def box27654_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram38_run0 0 0 1 7 (-93594696560572) false).map Grid.toRows)
private def box27654_11_gram38_left : Option (Grid 12) := box27654_11_gram38_leftRows.map Grid.ofRows
private theorem box27654_11_gram38_left_eq : splitChild? row27654Orientation.signs box27654_11_gram38_run0 0 0 1 7 (-93594696560572) false = box27654_11_gram38_left := by decide +kernel

private def box27654_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram38_run0 0 0 1 7 (-93594696560572) true).map Grid.toRows)
private def box27654_11_gram38_right : Option (Grid 12) := box27654_11_gram38_rightRows.map Grid.ofRows
private theorem box27654_11_gram38_right_eq : splitChild? row27654Orientation.signs box27654_11_gram38_run0 0 0 1 7 (-93594696560572) true = box27654_11_gram38_right := by decide +kernel

private def box27654_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram38_left.bind (run row27654Orientation.signs 32 0x80b4b0a48094b0849053a45184b0a490a1509540b0a9a0958493b9839053a052b071b32198703270b17097409540a495a295b17597539253905373415341b5409540b287547143715071872121707310))).map Grid.toRows)
private def box27654_11_gram39_run0 : Option (Grid 12) := box27654_11_gram39_run0Rows.map Grid.ofRows
private theorem box27654_11_gram39_run0_eq : (box27654_11_gram38_left.bind (run row27654Orientation.signs 32 0x80b4b0a48094b0849053a45184b0a490a1509540b0a9a0958493b9839053a052b071b32198703270b17097409540a495a295b17597539253905373415341b5409540b287547143715071872121707310)) = box27654_11_gram39_run0 := by decide +kernel

private def box27654_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram39_run0.bind (run row27654Orientation.signs 8 0x80b4b0a48094b0849053a45184b0a490))).map Grid.toRows)
private def box27654_11_gram39_run32 : Option (Grid 12) := box27654_11_gram39_run32Rows.map Grid.ofRows
private theorem box27654_11_gram39_run32_eq : (box27654_11_gram39_run0.bind (run row27654Orientation.signs 8 0x80b4b0a48094b0849053a45184b0a490)) = box27654_11_gram39_run32 := by decide +kernel

private theorem box27654_11_gram39_run : box27654_11_gram38_left.bind (run row27654Orientation.signs 40 0x80b4b0a48094b0849053a45184b0a490a1509540b0a9a0958493b9839053a052b071b32198703270b17097409540a495a295b17597539253905373415341b5409540b287547143715071872121707310) = box27654_11_gram39_run32 :=
  run_from_eq row27654Orientation.signs 32 8 0x80b4b0a48094b0849053a45184b0a490a1509540b0a9a0958493b9839053a052b071b32198703270b17097409540a495a295b17597539253905373415341b5409540b287547143715071872121707310 box27654_11_gram39_run0_eq (box27654_11_gram39_run32_eq)

def box27654_11_gram39 : Tree 12 := .close 40 0x80b4b0a48094b0849053a45184b0a490a1509540b0a9a0958493b9839053a052b071b32198703270b17097409540a495a295b17597539253905373415341b5409540b287547143715071872121707310
private theorem box27654_11_gram39_checked : box27654_11_gram39.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram39_run (by decide +kernel)

private def box27654_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram38_right.bind (run row27654Orientation.signs 21 0x20a5a095a0b4b08450748493807390539852853284325471537143715071407192703270974097307310))).map Grid.toRows)
private def box27654_11_gram40_run0 : Option (Grid 12) := box27654_11_gram40_run0Rows.map Grid.ofRows
private theorem box27654_11_gram40_run0_eq : (box27654_11_gram38_right.bind (run row27654Orientation.signs 21 0x20a5a095a0b4b08450748493807390539852853284325471537143715071407192703270974097307310)) = box27654_11_gram40_run0 := by decide +kernel

private theorem box27654_11_gram40_run : box27654_11_gram38_right.bind (run row27654Orientation.signs 21 0x20a5a095a0b4b08450748493807390539852853284325471537143715071407192703270974097307310) = box27654_11_gram40_run0 :=
  box27654_11_gram40_run0_eq

def box27654_11_gram40 : Tree 12 := .close 21 0x20a5a095a0b4b08450748493807390539852853284325471537143715071407192703270974097307310
private theorem box27654_11_gram40_checked : box27654_11_gram40.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram40_run (by decide +kernel)

def box27654_11_gram38 : Tree 12 := .split 3 0xb07280728721 1 7 (-93594696560572) box27654_11_gram39 box27654_11_gram40
private theorem box27654_11_gram38_checked : box27654_11_gram38.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram38_run box27654_11_gram38_left_eq box27654_11_gram38_right_eq box27654_11_gram39_checked box27654_11_gram40_checked

private def box27654_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram37_right.bind (run row27654Orientation.signs 7 0x9540b17590535341b54050717310))).map Grid.toRows)
private def box27654_11_gram41_run0 : Option (Grid 12) := box27654_11_gram41_run0Rows.map Grid.ofRows
private theorem box27654_11_gram41_run0_eq : (box27654_11_gram37_right.bind (run row27654Orientation.signs 7 0x9540b17590535341b54050717310)) = box27654_11_gram41_run0 := by decide +kernel

private theorem box27654_11_gram41_run : box27654_11_gram37_right.bind (run row27654Orientation.signs 7 0x9540b17590535341b54050717310) = box27654_11_gram41_run0 :=
  box27654_11_gram41_run0_eq

private def box27654_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram41_run0 0 0 1 7 (-93594696560572) false).map Grid.toRows)
private def box27654_11_gram41_left : Option (Grid 12) := box27654_11_gram41_leftRows.map Grid.ofRows
private theorem box27654_11_gram41_left_eq : splitChild? row27654Orientation.signs box27654_11_gram41_run0 0 0 1 7 (-93594696560572) false = box27654_11_gram41_left := by decide +kernel

private def box27654_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram41_run0 0 0 1 7 (-93594696560572) true).map Grid.toRows)
private def box27654_11_gram41_right : Option (Grid 12) := box27654_11_gram41_rightRows.map Grid.ofRows
private theorem box27654_11_gram41_right_eq : splitChild? row27654Orientation.signs box27654_11_gram41_run0 0 0 1 7 (-93594696560572) true = box27654_11_gram41_right := by decide +kernel

private def box27654_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram41_left.bind (run row27654Orientation.signs 28 0x80b4b0a4a094b08484939053807298528532a451534184b0a490a470a1709540b0a9a09592539053843254714371b0715071407132707310))).map Grid.toRows)
private def box27654_11_gram42_run0 : Option (Grid 12) := box27654_11_gram42_run0Rows.map Grid.ofRows
private theorem box27654_11_gram42_run0_eq : (box27654_11_gram41_left.bind (run row27654Orientation.signs 28 0x80b4b0a4a094b08484939053807298528532a451534184b0a490a470a1709540b0a9a09592539053843254714371b0715071407132707310)) = box27654_11_gram42_run0 := by decide +kernel

private theorem box27654_11_gram42_run : box27654_11_gram41_left.bind (run row27654Orientation.signs 28 0x80b4b0a4a094b08484939053807298528532a451534184b0a490a470a1709540b0a9a09592539053843254714371b0715071407132707310) = box27654_11_gram42_run0 :=
  box27654_11_gram42_run0_eq

def box27654_11_gram42 : Tree 12 := .close 28 0x80b4b0a4a094b08484939053807298528532a451534184b0a490a470a1709540b0a9a09592539053843254714371b0715071407132707310
private theorem box27654_11_gram42_checked : box27654_11_gram42.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram42_run (by decide +kernel)

private def box27654_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram41_right.bind (run row27654Orientation.signs 32 0x40a940b8a4b7a0b7b0a7a795a095a7b497a4b0848493a753905380729852b071a751a45184b0a490a3709270a17097409540a310b0a5a495a095b1759753925390538532843253413270b5409540905354714371b0715071))).map Grid.toRows)
private def box27654_11_gram43_run0 : Option (Grid 12) := box27654_11_gram43_run0Rows.map Grid.ofRows
private theorem box27654_11_gram43_run0_eq : (box27654_11_gram41_right.bind (run row27654Orientation.signs 32 0x40a940b8a4b7a0b7b0a7a795a095a7b497a4b0848493a753905380729852b071a751a45184b0a490a3709270a17097409540a310b0a5a495a095b1759753925390538532843253413270b5409540905354714371b0715071)) = box27654_11_gram43_run0 := by decide +kernel

private def box27654_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram43_run0.bind (run row27654Orientation.signs 12 0x40a940b8a4b7a0b7b0a7a795a095a7b497a4b0848493a753))).map Grid.toRows)
private def box27654_11_gram43_run32 : Option (Grid 12) := box27654_11_gram43_run32Rows.map Grid.ofRows
private theorem box27654_11_gram43_run32_eq : (box27654_11_gram43_run0.bind (run row27654Orientation.signs 12 0x40a940b8a4b7a0b7b0a7a795a095a7b497a4b0848493a753)) = box27654_11_gram43_run32 := by decide +kernel

private theorem box27654_11_gram43_run : box27654_11_gram41_right.bind (run row27654Orientation.signs 44 0x40a940b8a4b7a0b7b0a7a795a095a7b497a4b0848493a753905380729852b071a751a45184b0a490a3709270a17097409540a310b0a5a495a095b1759753925390538532843253413270b5409540905354714371b0715071) = box27654_11_gram43_run32 :=
  run_from_eq row27654Orientation.signs 32 12 0x40a940b8a4b7a0b7b0a7a795a095a7b497a4b0848493a753905380729852b071a751a45184b0a490a3709270a17097409540a310b0a5a495a095b1759753925390538532843253413270b5409540905354714371b0715071 box27654_11_gram43_run0_eq (box27654_11_gram43_run32_eq)

def box27654_11_gram43 : Tree 12 := .close 44 0x40a940b8a4b7a0b7b0a7a795a095a7b497a4b0848493a753905380729852b071a751a45184b0a490a3709270a17097409540a310b0a5a495a095b1759753925390538532843253413270b5409540905354714371b0715071
private theorem box27654_11_gram43_checked : box27654_11_gram43.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram43_run (by decide +kernel)

def box27654_11_gram41 : Tree 12 := .split 7 0x9540b17590535341b54050717310 1 7 (-93594696560572) box27654_11_gram42 box27654_11_gram43
private theorem box27654_11_gram41_checked : box27654_11_gram41.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram41_run box27654_11_gram41_left_eq box27654_11_gram41_right_eq box27654_11_gram42_checked box27654_11_gram43_checked

def box27654_11_gram37 : Tree 12 := .split 5 0x73414350954054715071 0 7 (102068368019302) box27654_11_gram38 box27654_11_gram41
private theorem box27654_11_gram37_checked : box27654_11_gram37.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram37_run box27654_11_gram37_left_eq box27654_11_gram37_right_eq box27654_11_gram38_checked box27654_11_gram41_checked

private def box27654_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram36_right.bind (run row27654Orientation.signs 6 0xa45173414350954054715071))).map Grid.toRows)
private def box27654_11_gram44_run0 : Option (Grid 12) := box27654_11_gram44_run0Rows.map Grid.ofRows
private theorem box27654_11_gram44_run0_eq : (box27654_11_gram36_right.bind (run row27654Orientation.signs 6 0xa45173414350954054715071)) = box27654_11_gram44_run0 := by decide +kernel

private theorem box27654_11_gram44_run : box27654_11_gram36_right.bind (run row27654Orientation.signs 6 0xa45173414350954054715071) = box27654_11_gram44_run0 :=
  box27654_11_gram44_run0_eq

private def box27654_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram44_run0 0 0 0 7 (102068368019302) false).map Grid.toRows)
private def box27654_11_gram44_left : Option (Grid 12) := box27654_11_gram44_leftRows.map Grid.ofRows
private theorem box27654_11_gram44_left_eq : splitChild? row27654Orientation.signs box27654_11_gram44_run0 0 0 0 7 (102068368019302) false = box27654_11_gram44_left := by decide +kernel

private def box27654_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram44_run0 0 0 0 7 (102068368019302) true).map Grid.toRows)
private def box27654_11_gram44_right : Option (Grid 12) := box27654_11_gram44_rightRows.map Grid.ofRows
private theorem box27654_11_gram44_right_eq : splitChild? row27654Orientation.signs box27654_11_gram44_run0 0 0 0 7 (102068368019302) true = box27654_11_gram44_right := by decide +kernel

private def box27654_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram44_left.bind (run row27654Orientation.signs 24 0x84b084909870b470872080b780b4b084b0748493b0738073985287328532843243714071b37092703270974097307310))).map Grid.toRows)
private def box27654_11_gram45_run0 : Option (Grid 12) := box27654_11_gram45_run0Rows.map Grid.ofRows
private theorem box27654_11_gram45_run0_eq : (box27654_11_gram44_left.bind (run row27654Orientation.signs 24 0x84b084909870b470872080b780b4b084b0748493b0738073985287328532843243714071b37092703270974097307310)) = box27654_11_gram45_run0 := by decide +kernel

private theorem box27654_11_gram45_run : box27654_11_gram44_left.bind (run row27654Orientation.signs 24 0x84b084909870b470872080b780b4b084b0748493b0738073985287328532843243714071b37092703270974097307310) = box27654_11_gram45_run0 :=
  box27654_11_gram45_run0_eq

def box27654_11_gram45 : Tree 12 := .close 24 0x84b084909870b470872080b780b4b084b0748493b0738073985287328532843243714071b37092703270974097307310
private theorem box27654_11_gram45_checked : box27654_11_gram45.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram45_run (by decide +kernel)

private def box27654_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram44_right.bind (run row27654Orientation.signs 4 0x7341435095405071))).map Grid.toRows)
private def box27654_11_gram46_run0 : Option (Grid 12) := box27654_11_gram46_run0Rows.map Grid.ofRows
private theorem box27654_11_gram46_run0_eq : (box27654_11_gram44_right.bind (run row27654Orientation.signs 4 0x7341435095405071)) = box27654_11_gram46_run0 := by decide +kernel

private theorem box27654_11_gram46_run : box27654_11_gram44_right.bind (run row27654Orientation.signs 4 0x7341435095405071) = box27654_11_gram46_run0 :=
  box27654_11_gram46_run0_eq

private def box27654_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram46_run0 0 0 1 7 (-84514866406509) false).map Grid.toRows)
private def box27654_11_gram46_left : Option (Grid 12) := box27654_11_gram46_leftRows.map Grid.ofRows
private theorem box27654_11_gram46_left_eq : splitChild? row27654Orientation.signs box27654_11_gram46_run0 0 0 1 7 (-84514866406509) false = box27654_11_gram46_left := by decide +kernel

private def box27654_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram46_run0 0 0 1 7 (-84514866406509) true).map Grid.toRows)
private def box27654_11_gram46_right : Option (Grid 12) := box27654_11_gram46_rightRows.map Grid.ofRows
private theorem box27654_11_gram46_right_eq : splitChild? row27654Orientation.signs box27654_11_gram46_run0 0 0 1 7 (-84514866406509) true = box27654_11_gram46_right := by decide +kernel

private def box27654_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram46_left.bind (run row27654Orientation.signs 22 0xa095a0b4b0848493905380728421879098704270435021509740954053104310b07450745471507140719741))).map Grid.toRows)
private def box27654_11_gram47_run0 : Option (Grid 12) := box27654_11_gram47_run0Rows.map Grid.ofRows
private theorem box27654_11_gram47_run0_eq : (box27654_11_gram46_left.bind (run row27654Orientation.signs 22 0xa095a0b4b0848493905380728421879098704270435021509740954053104310b07450745471507140719741)) = box27654_11_gram47_run0 := by decide +kernel

private theorem box27654_11_gram47_run : box27654_11_gram46_left.bind (run row27654Orientation.signs 22 0xa095a0b4b0848493905380728421879098704270435021509740954053104310b07450745471507140719741) = box27654_11_gram47_run0 :=
  box27654_11_gram47_run0_eq

def box27654_11_gram47 : Tree 12 := .close 22 0xa095a0b4b0848493905380728421879098704270435021509740954053104310b07450745471507140719741
private theorem box27654_11_gram47_checked : box27654_11_gram47.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram47_run (by decide +kernel)

private def box27654_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram46_right.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939852853284328032547143715071407192703270974097307310))).map Grid.toRows)
private def box27654_11_gram48_run0 : Option (Grid 12) := box27654_11_gram48_run0Rows.map Grid.ofRows
private theorem box27654_11_gram48_run0_eq : (box27654_11_gram46_right.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939852853284328032547143715071407192703270974097307310)) = box27654_11_gram48_run0 := by decide +kernel

private theorem box27654_11_gram48_run : box27654_11_gram46_right.bind (run row27654Orientation.signs 19 0x20a5a095a0b4b084507484939852853284328032547143715071407192703270974097307310) = box27654_11_gram48_run0 :=
  box27654_11_gram48_run0_eq

def box27654_11_gram48 : Tree 12 := .close 19 0x20a5a095a0b4b084507484939852853284328032547143715071407192703270974097307310
private theorem box27654_11_gram48_checked : box27654_11_gram48.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram48_run (by decide +kernel)

def box27654_11_gram46 : Tree 12 := .split 4 0x7341435095405071 1 7 (-84514866406509) box27654_11_gram47 box27654_11_gram48
private theorem box27654_11_gram46_checked : box27654_11_gram46.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram46_run box27654_11_gram46_left_eq box27654_11_gram46_right_eq box27654_11_gram47_checked box27654_11_gram48_checked

def box27654_11_gram44 : Tree 12 := .split 6 0xa45173414350954054715071 0 7 (102068368019302) box27654_11_gram45 box27654_11_gram46
private theorem box27654_11_gram44_checked : box27654_11_gram44.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram44_run box27654_11_gram44_left_eq box27654_11_gram44_right_eq box27654_11_gram45_checked box27654_11_gram46_checked

def box27654_11_gram36 : Tree 12 := .split 5 0xb07242b7b28787212170 1 7 (-89054781483540) box27654_11_gram37 box27654_11_gram44
private theorem box27654_11_gram36_checked : box27654_11_gram36.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram36_run box27654_11_gram36_left_eq box27654_11_gram36_right_eq box27654_11_gram37_checked box27654_11_gram44_checked

private def box27654_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram35_right.bind (run row27654Orientation.signs 3 0xb072b287b074))).map Grid.toRows)
private def box27654_11_gram49_run0 : Option (Grid 12) := box27654_11_gram49_run0Rows.map Grid.ofRows
private theorem box27654_11_gram49_run0_eq : (box27654_11_gram35_right.bind (run row27654Orientation.signs 3 0xb072b287b074)) = box27654_11_gram49_run0 := by decide +kernel

private theorem box27654_11_gram49_run : box27654_11_gram35_right.bind (run row27654Orientation.signs 3 0xb072b287b074) = box27654_11_gram49_run0 :=
  box27654_11_gram49_run0_eq

private def box27654_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram49_run0 0 0 1 7 (-89054781483540) false).map Grid.toRows)
private def box27654_11_gram49_left : Option (Grid 12) := box27654_11_gram49_leftRows.map Grid.ofRows
private theorem box27654_11_gram49_left_eq : splitChild? row27654Orientation.signs box27654_11_gram49_run0 0 0 1 7 (-89054781483540) false = box27654_11_gram49_left := by decide +kernel

private def box27654_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram49_run0 0 0 1 7 (-89054781483540) true).map Grid.toRows)
private def box27654_11_gram49_right : Option (Grid 12) := box27654_11_gram49_rightRows.map Grid.ofRows
private theorem box27654_11_gram49_right_eq : splitChild? row27654Orientation.signs box27654_11_gram49_run0 0 0 1 7 (-89054781483540) true = box27654_11_gram49_right := by decide +kernel

private def box27654_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram49_left.bind (run row27654Orientation.signs 32 0xa431a4904350a310431050a940a950b7a395a095a475a175a7b4a0b4b0a4a3949053b071a751a451b541a490b170a170a450a3509540b0a5a095b175905353414350b540954054715071))).map Grid.toRows)
private def box27654_11_gram50_run0 : Option (Grid 12) := box27654_11_gram50_run0Rows.map Grid.ofRows
private theorem box27654_11_gram50_run0_eq : (box27654_11_gram49_left.bind (run row27654Orientation.signs 32 0xa431a4904350a310431050a940a950b7a395a095a475a175a7b4a0b4b0a4a3949053b071a751a451b541a490b170a170a450a3509540b0a5a095b175905353414350b540954054715071)) = box27654_11_gram50_run0 := by decide +kernel

private def box27654_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram50_run0.bind (run row27654Orientation.signs 5 0xa431a4904350a3104310))).map Grid.toRows)
private def box27654_11_gram50_run32 : Option (Grid 12) := box27654_11_gram50_run32Rows.map Grid.ofRows
private theorem box27654_11_gram50_run32_eq : (box27654_11_gram50_run0.bind (run row27654Orientation.signs 5 0xa431a4904350a3104310)) = box27654_11_gram50_run32 := by decide +kernel

private theorem box27654_11_gram50_run : box27654_11_gram49_left.bind (run row27654Orientation.signs 37 0xa431a4904350a310431050a940a950b7a395a095a475a175a7b4a0b4b0a4a3949053b071a751a451b541a490b170a170a450a3509540b0a5a095b175905353414350b540954054715071) = box27654_11_gram50_run32 :=
  run_from_eq row27654Orientation.signs 32 5 0xa431a4904350a310431050a940a950b7a395a095a475a175a7b4a0b4b0a4a3949053b071a751a451b541a490b170a170a450a3509540b0a5a095b175905353414350b540954054715071 box27654_11_gram50_run0_eq (box27654_11_gram50_run32_eq)

def box27654_11_gram50 : Tree 12 := .close 37 0xa431a4904350a310431050a940a950b7a395a095a475a175a7b4a0b4b0a4a3949053b071a751a451b541a490b170a170a450a3509540b0a5a095b175905353414350b540954054715071
private theorem box27654_11_gram50_checked : box27654_11_gram50.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram50_run (by decide +kernel)

private def box27654_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram49_right.bind (run row27654Orientation.signs 6 0x534143509540b17454715071))).map Grid.toRows)
private def box27654_11_gram51_run0 : Option (Grid 12) := box27654_11_gram51_run0Rows.map Grid.ofRows
private theorem box27654_11_gram51_run0_eq : (box27654_11_gram49_right.bind (run row27654Orientation.signs 6 0x534143509540b17454715071)) = box27654_11_gram51_run0 := by decide +kernel

private theorem box27654_11_gram51_run : box27654_11_gram49_right.bind (run row27654Orientation.signs 6 0x534143509540b17454715071) = box27654_11_gram51_run0 :=
  box27654_11_gram51_run0_eq

private def box27654_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram51_run0 0 0 0 7 (112561406730957) false).map Grid.toRows)
private def box27654_11_gram51_left : Option (Grid 12) := box27654_11_gram51_leftRows.map Grid.ofRows
private theorem box27654_11_gram51_left_eq : splitChild? row27654Orientation.signs box27654_11_gram51_run0 0 0 0 7 (112561406730957) false = box27654_11_gram51_left := by decide +kernel

private def box27654_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram51_run0 0 0 0 7 (112561406730957) true).map Grid.toRows)
private def box27654_11_gram51_right : Option (Grid 12) := box27654_11_gram51_rightRows.map Grid.ofRows
private theorem box27654_11_gram51_right_eq : splitChild? row27654Orientation.signs box27654_11_gram51_run0 0 0 0 7 (112561406730957) true = box27654_11_gram51_right := by decide +kernel

private def box27654_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram51_left.bind (run row27654Orientation.signs 5 0xb072b287872121707310))).map Grid.toRows)
private def box27654_11_gram52_run0 : Option (Grid 12) := box27654_11_gram52_run0Rows.map Grid.ofRows
private theorem box27654_11_gram52_run0_eq : (box27654_11_gram51_left.bind (run row27654Orientation.signs 5 0xb072b287872121707310)) = box27654_11_gram52_run0 := by decide +kernel

private theorem box27654_11_gram52_run : box27654_11_gram51_left.bind (run row27654Orientation.signs 5 0xb072b287872121707310) = box27654_11_gram52_run0 :=
  box27654_11_gram52_run0_eq

private def box27654_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram52_run0 0 0 1 7 (-84514866406509) false).map Grid.toRows)
private def box27654_11_gram52_left : Option (Grid 12) := box27654_11_gram52_leftRows.map Grid.ofRows
private theorem box27654_11_gram52_left_eq : splitChild? row27654Orientation.signs box27654_11_gram52_run0 0 0 1 7 (-84514866406509) false = box27654_11_gram52_left := by decide +kernel

private def box27654_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram52_run0 0 0 1 7 (-84514866406509) true).map Grid.toRows)
private def box27654_11_gram52_right : Option (Grid 12) := box27654_11_gram52_rightRows.map Grid.ofRows
private theorem box27654_11_gram52_right_eq : splitChild? row27654Orientation.signs box27654_11_gram52_run0 0 0 1 7 (-84514866406509) true = box27654_11_gram52_right := by decide +kernel

private def box27654_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram52_left.bind (run row27654Orientation.signs 32 0x905495a39053a34195a0a490a350a310531050a950b7a095a175a7b4a0b4b0a4b071a451a490a150b5409540b0a5a495a095b17590535341b5409540905354714371b071507173417310))).map Grid.toRows)
private def box27654_11_gram53_run0 : Option (Grid 12) := box27654_11_gram53_run0Rows.map Grid.ofRows
private theorem box27654_11_gram53_run0_eq : (box27654_11_gram52_left.bind (run row27654Orientation.signs 32 0x905495a39053a34195a0a490a350a310531050a950b7a095a175a7b4a0b4b0a4b071a451a490a150b5409540b0a5a495a095b17590535341b5409540905354714371b071507173417310)) = box27654_11_gram53_run0 := by decide +kernel

private def box27654_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram53_run0.bind (run row27654Orientation.signs 5 0x905495a39053a34195a0))).map Grid.toRows)
private def box27654_11_gram53_run32 : Option (Grid 12) := box27654_11_gram53_run32Rows.map Grid.ofRows
private theorem box27654_11_gram53_run32_eq : (box27654_11_gram53_run0.bind (run row27654Orientation.signs 5 0x905495a39053a34195a0)) = box27654_11_gram53_run32 := by decide +kernel

private theorem box27654_11_gram53_run : box27654_11_gram52_left.bind (run row27654Orientation.signs 37 0x905495a39053a34195a0a490a350a310531050a950b7a095a175a7b4a0b4b0a4b071a451a490a150b5409540b0a5a495a095b17590535341b5409540905354714371b071507173417310) = box27654_11_gram53_run32 :=
  run_from_eq row27654Orientation.signs 32 5 0x905495a39053a34195a0a490a350a310531050a950b7a095a175a7b4a0b4b0a4b071a451a490a150b5409540b0a5a495a095b17590535341b5409540905354714371b071507173417310 box27654_11_gram53_run0_eq (box27654_11_gram53_run32_eq)

def box27654_11_gram53 : Tree 12 := .close 37 0x905495a39053a34195a0a490a350a310531050a950b7a095a175a7b4a0b4b0a4b071a451a490a150b5409540b0a5a495a095b17590535341b5409540905354714371b071507173417310
private theorem box27654_11_gram53_checked : box27654_11_gram53.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram52_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram53_run (by decide +kernel)

private def box27654_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram52_right.bind (run row27654Orientation.signs 32 0xb094b9839053b3824071405198b095a0b270b940b930b310b0a950a950b7a095a0b4b0a4b98390539852b071a451b321b270a150954085b750b7b175a175a7b4b0a49253905387b1a451a490b170a150b5409540b0a5a495a0959053a0523270b5409540a29592539053b07173415341327043509540b174905354715071))).map Grid.toRows)
private def box27654_11_gram54_run0 : Option (Grid 12) := box27654_11_gram54_run0Rows.map Grid.ofRows
private theorem box27654_11_gram54_run0_eq : (box27654_11_gram52_right.bind (run row27654Orientation.signs 32 0xb094b9839053b3824071405198b095a0b270b940b930b310b0a950a950b7a095a0b4b0a4b98390539852b071a451b321b270a150954085b750b7b175a175a7b4b0a49253905387b1a451a490b170a150b5409540b0a5a495a0959053a0523270b5409540a29592539053b07173415341327043509540b174905354715071)) = box27654_11_gram54_run0 := by decide +kernel

private def box27654_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram54_run0.bind (run row27654Orientation.signs 31 0xb094b9839053b3824071405198b095a0b270b940b930b310b0a950a950b7a095a0b4b0a4b98390539852b071a451b321b270a150954085b750b7b175a175))).map Grid.toRows)
private def box27654_11_gram54_run32 : Option (Grid 12) := box27654_11_gram54_run32Rows.map Grid.ofRows
private theorem box27654_11_gram54_run32_eq : (box27654_11_gram54_run0.bind (run row27654Orientation.signs 31 0xb094b9839053b3824071405198b095a0b270b940b930b310b0a950a950b7a095a0b4b0a4b98390539852b071a451b321b270a150954085b750b7b175a175)) = box27654_11_gram54_run32 := by decide +kernel

private theorem box27654_11_gram54_run : box27654_11_gram52_right.bind (run row27654Orientation.signs 63 0xb094b9839053b3824071405198b095a0b270b940b930b310b0a950a950b7a095a0b4b0a4b98390539852b071a451b321b270a150954085b750b7b175a175a7b4b0a49253905387b1a451a490b170a150b5409540b0a5a495a0959053a0523270b5409540a29592539053b07173415341327043509540b174905354715071) = box27654_11_gram54_run32 :=
  run_from_eq row27654Orientation.signs 32 31 0xb094b9839053b3824071405198b095a0b270b940b930b310b0a950a950b7a095a0b4b0a4b98390539852b071a451b321b270a150954085b750b7b175a175a7b4b0a49253905387b1a451a490b170a150b5409540b0a5a495a0959053a0523270b5409540a29592539053b07173415341327043509540b174905354715071 box27654_11_gram54_run0_eq (box27654_11_gram54_run32_eq)

def box27654_11_gram54 : Tree 12 := .close 63 0xb094b9839053b3824071405198b095a0b270b940b930b310b0a950a950b7a095a0b4b0a4b98390539852b071a451b321b270a150954085b750b7b175a175a7b4b0a49253905387b1a451a490b170a150b5409540b0a5a495a0959053a0523270b5409540a29592539053b07173415341327043509540b174905354715071
private theorem box27654_11_gram54_checked : box27654_11_gram54.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram54_run (by decide +kernel)

def box27654_11_gram52 : Tree 12 := .split 5 0xb072b287872121707310 1 7 (-84514866406509) box27654_11_gram53 box27654_11_gram54
private theorem box27654_11_gram52_checked : box27654_11_gram52.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram52_run box27654_11_gram52_left_eq box27654_11_gram52_right_eq box27654_11_gram53_checked box27654_11_gram54_checked

private def box27654_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram51_right.bind (run row27654Orientation.signs 32 0x90a4a0949053a45195a0a490a150954050a950b7a095a175a7b4a0b4b0a4b071a451a490a17050b7a095b175a175a7b4a0b4b0a4a451a490a470a150b5409540b0a5a0959053a0529540a295925390535341435095409053b071507132707310))).map Grid.toRows)
private def box27654_11_gram55_run0 : Option (Grid 12) := box27654_11_gram55_run0Rows.map Grid.ofRows
private theorem box27654_11_gram55_run0_eq : (box27654_11_gram51_right.bind (run row27654Orientation.signs 32 0x90a4a0949053a45195a0a490a150954050a950b7a095a175a7b4a0b4b0a4b071a451a490a17050b7a095b175a175a7b4a0b4b0a4a451a490a470a150b5409540b0a5a0959053a0529540a295925390535341435095409053b071507132707310)) = box27654_11_gram55_run0 := by decide +kernel

private def box27654_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram55_run0.bind (run row27654Orientation.signs 16 0x90a4a0949053a45195a0a490a150954050a950b7a095a175a7b4a0b4b0a4b071))).map Grid.toRows)
private def box27654_11_gram55_run32 : Option (Grid 12) := box27654_11_gram55_run32Rows.map Grid.ofRows
private theorem box27654_11_gram55_run32_eq : (box27654_11_gram55_run0.bind (run row27654Orientation.signs 16 0x90a4a0949053a45195a0a490a150954050a950b7a095a175a7b4a0b4b0a4b071)) = box27654_11_gram55_run32 := by decide +kernel

private theorem box27654_11_gram55_run : box27654_11_gram51_right.bind (run row27654Orientation.signs 48 0x90a4a0949053a45195a0a490a150954050a950b7a095a175a7b4a0b4b0a4b071a451a490a17050b7a095b175a175a7b4a0b4b0a4a451a490a470a150b5409540b0a5a0959053a0529540a295925390535341435095409053b071507132707310) = box27654_11_gram55_run32 :=
  run_from_eq row27654Orientation.signs 32 16 0x90a4a0949053a45195a0a490a150954050a950b7a095a175a7b4a0b4b0a4b071a451a490a17050b7a095b175a175a7b4a0b4b0a4a451a490a470a150b5409540b0a5a0959053a0529540a295925390535341435095409053b071507132707310 box27654_11_gram55_run0_eq (box27654_11_gram55_run32_eq)

def box27654_11_gram55 : Tree 12 := .close 48 0x90a4a0949053a45195a0a490a150954050a950b7a095a175a7b4a0b4b0a4b071a451a490a17050b7a095b175a175a7b4a0b4b0a4a451a490a470a150b5409540b0a5a0959053a0529540a295925390535341435095409053b071507132707310
private theorem box27654_11_gram55_checked : box27654_11_gram55.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram55_run (by decide +kernel)

def box27654_11_gram51 : Tree 12 := .split 6 0x534143509540b17454715071 0 7 (112561406730957) box27654_11_gram52 box27654_11_gram55
private theorem box27654_11_gram51_checked : box27654_11_gram51.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram51_run box27654_11_gram51_left_eq box27654_11_gram51_right_eq box27654_11_gram52_checked box27654_11_gram55_checked

def box27654_11_gram49 : Tree 12 := .split 3 0xb072b287b074 1 7 (-89054781483540) box27654_11_gram50 box27654_11_gram51
private theorem box27654_11_gram49_checked : box27654_11_gram49.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram49_run box27654_11_gram49_left_eq box27654_11_gram49_right_eq box27654_11_gram50_checked box27654_11_gram51_checked

def box27654_11_gram35 : Tree 12 := .split 0 0x0 0 7 (107314887375130) box27654_11_gram36 box27654_11_gram49
private theorem box27654_11_gram35_checked : box27654_11_gram35.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram35_run box27654_11_gram35_left_eq box27654_11_gram35_right_eq box27654_11_gram36_checked box27654_11_gram49_checked

private def box27654_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram34_right.bind (run row27654Orientation.signs 4 0x4350b17450717351))).map Grid.toRows)
private def box27654_11_gram56_run0 : Option (Grid 12) := box27654_11_gram56_run0Rows.map Grid.ofRows
private theorem box27654_11_gram56_run0_eq : (box27654_11_gram34_right.bind (run row27654Orientation.signs 4 0x4350b17450717351)) = box27654_11_gram56_run0 := by decide +kernel

private theorem box27654_11_gram56_run : box27654_11_gram34_right.bind (run row27654Orientation.signs 4 0x4350b17450717351) = box27654_11_gram56_run0 :=
  box27654_11_gram56_run0_eq

private def box27654_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram56_run0 0 0 0 7 (107314887375130) false).map Grid.toRows)
private def box27654_11_gram56_left : Option (Grid 12) := box27654_11_gram56_leftRows.map Grid.ofRows
private theorem box27654_11_gram56_left_eq : splitChild? row27654Orientation.signs box27654_11_gram56_run0 0 0 0 7 (107314887375130) false = box27654_11_gram56_left := by decide +kernel

private def box27654_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram56_run0 0 0 0 7 (107314887375130) true).map Grid.toRows)
private def box27654_11_gram56_right : Option (Grid 12) := box27654_11_gram56_rightRows.map Grid.ofRows
private theorem box27654_11_gram56_right_eq : splitChild? row27654Orientation.signs box27654_11_gram56_run0 0 0 0 7 (107314887375130) true = box27654_11_gram56_right := by decide +kernel

private def box27654_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram56_left.bind (run row27654Orientation.signs 3 0x42b7b2878720))).map Grid.toRows)
private def box27654_11_gram57_run0 : Option (Grid 12) := box27654_11_gram57_run0Rows.map Grid.ofRows
private theorem box27654_11_gram57_run0_eq : (box27654_11_gram56_left.bind (run row27654Orientation.signs 3 0x42b7b2878720)) = box27654_11_gram57_run0 := by decide +kernel

private theorem box27654_11_gram57_run : box27654_11_gram56_left.bind (run row27654Orientation.signs 3 0x42b7b2878720) = box27654_11_gram57_run0 :=
  box27654_11_gram57_run0_eq

private def box27654_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram57_run0 0 0 1 7 (-70895121175414) false).map Grid.toRows)
private def box27654_11_gram57_left : Option (Grid 12) := box27654_11_gram57_leftRows.map Grid.ofRows
private theorem box27654_11_gram57_left_eq : splitChild? row27654Orientation.signs box27654_11_gram57_run0 0 0 1 7 (-70895121175414) false = box27654_11_gram57_left := by decide +kernel

private def box27654_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram57_run0 0 0 1 7 (-70895121175414) true).map Grid.toRows)
private def box27654_11_gram57_right : Option (Grid 12) := box27654_11_gram57_rightRows.map Grid.ofRows
private theorem box27654_11_gram57_right_eq : splitChild? row27654Orientation.signs box27654_11_gram57_run0 0 0 1 7 (-70895121175414) true = box27654_11_gram57_right := by decide +kernel

private def box27654_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram57_left.bind (run row27654Orientation.signs 31 0xa095a0b4b0848493807398714371a4518721842121704350a150974095407310a0952174a0525071974173414270954091404310b0745074547150714071))).map Grid.toRows)
private def box27654_11_gram58_run0 : Option (Grid 12) := box27654_11_gram58_run0Rows.map Grid.ofRows
private theorem box27654_11_gram58_run0_eq : (box27654_11_gram57_left.bind (run row27654Orientation.signs 31 0xa095a0b4b0848493807398714371a4518721842121704350a150974095407310a0952174a0525071974173414270954091404310b0745074547150714071)) = box27654_11_gram58_run0 := by decide +kernel

private theorem box27654_11_gram58_run : box27654_11_gram57_left.bind (run row27654Orientation.signs 31 0xa095a0b4b0848493807398714371a4518721842121704350a150974095407310a0952174a0525071974173414270954091404310b0745074547150714071) = box27654_11_gram58_run0 :=
  box27654_11_gram58_run0_eq

def box27654_11_gram58 : Tree 12 := .close 31 0xa095a0b4b0848493807398714371a4518721842121704350a150974095407310a0952174a0525071974173414270954091404310b0745074547150714071
private theorem box27654_11_gram58_checked : box27654_11_gram58.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram58_run (by decide +kernel)

private def box27654_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram57_right.bind (run row27654Orientation.signs 15 0x80b7b084b0748493b0738073983284324371407192703270973087307310))).map Grid.toRows)
private def box27654_11_gram59_run0 : Option (Grid 12) := box27654_11_gram59_run0Rows.map Grid.ofRows
private theorem box27654_11_gram59_run0_eq : (box27654_11_gram57_right.bind (run row27654Orientation.signs 15 0x80b7b084b0748493b0738073983284324371407192703270973087307310)) = box27654_11_gram59_run0 := by decide +kernel

private theorem box27654_11_gram59_run : box27654_11_gram57_right.bind (run row27654Orientation.signs 15 0x80b7b084b0748493b0738073983284324371407192703270973087307310) = box27654_11_gram59_run0 :=
  box27654_11_gram59_run0_eq

def box27654_11_gram59 : Tree 12 := .close 15 0x80b7b084b0748493b0738073983284324371407192703270973087307310
private theorem box27654_11_gram59_checked : box27654_11_gram59.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram59_run (by decide +kernel)

def box27654_11_gram57 : Tree 12 := .split 3 0x42b7b2878720 1 7 (-70895121175414) box27654_11_gram58 box27654_11_gram59
private theorem box27654_11_gram57_checked : box27654_11_gram57.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram56_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram57_run box27654_11_gram57_left_eq box27654_11_gram57_right_eq box27654_11_gram58_checked box27654_11_gram59_checked

private def box27654_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram56_right.bind (run row27654Orientation.signs 3 0xb07242b7b287))).map Grid.toRows)
private def box27654_11_gram60_run0 : Option (Grid 12) := box27654_11_gram60_run0Rows.map Grid.ofRows
private theorem box27654_11_gram60_run0_eq : (box27654_11_gram56_right.bind (run row27654Orientation.signs 3 0xb07242b7b287)) = box27654_11_gram60_run0 := by decide +kernel

private theorem box27654_11_gram60_run : box27654_11_gram56_right.bind (run row27654Orientation.signs 3 0xb07242b7b287) = box27654_11_gram60_run0 :=
  box27654_11_gram60_run0_eq

private def box27654_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram60_run0 0 0 1 7 (-70895121175414) false).map Grid.toRows)
private def box27654_11_gram60_left : Option (Grid 12) := box27654_11_gram60_leftRows.map Grid.ofRows
private theorem box27654_11_gram60_left_eq : splitChild? row27654Orientation.signs box27654_11_gram60_run0 0 0 1 7 (-70895121175414) false = box27654_11_gram60_left := by decide +kernel

private def box27654_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram60_run0 0 0 1 7 (-70895121175414) true).map Grid.toRows)
private def box27654_11_gram60_right : Option (Grid 12) := box27654_11_gram60_rightRows.map Grid.ofRows
private theorem box27654_11_gram60_right_eq : splitChild? row27654Orientation.signs box27654_11_gram60_run0 0 0 1 7 (-70895121175414) true = box27654_11_gram60_right := by decide +kernel

private def box27654_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram60_left.bind (run row27654Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27654_11_gram61_run0 : Option (Grid 12) := box27654_11_gram61_run0Rows.map Grid.ofRows
private theorem box27654_11_gram61_run0_eq : (box27654_11_gram60_left.bind (run row27654Orientation.signs 1 0x5471)) = box27654_11_gram61_run0 := by decide +kernel

private theorem box27654_11_gram61_run : box27654_11_gram60_left.bind (run row27654Orientation.signs 1 0x5471) = box27654_11_gram61_run0 :=
  box27654_11_gram61_run0_eq

private def box27654_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram61_run0 0 0 0 7 (112561406730957) false).map Grid.toRows)
private def box27654_11_gram61_left : Option (Grid 12) := box27654_11_gram61_leftRows.map Grid.ofRows
private theorem box27654_11_gram61_left_eq : splitChild? row27654Orientation.signs box27654_11_gram61_run0 0 0 0 7 (112561406730957) false = box27654_11_gram61_left := by decide +kernel

private def box27654_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram61_run0 0 0 0 7 (112561406730957) true).map Grid.toRows)
private def box27654_11_gram61_right : Option (Grid 12) := box27654_11_gram61_rightRows.map Grid.ofRows
private theorem box27654_11_gram61_right_eq : splitChild? row27654Orientation.signs box27654_11_gram61_run0 0 0 0 7 (112561406730957) true = box27654_11_gram61_right := by decide +kernel

private theorem box27654_11_gram62_run : box27654_11_gram61_left.bind (run row27654Orientation.signs 0 0x0) = box27654_11_gram61_left :=
  run_from_zero row27654Orientation.signs 0 box27654_11_gram61_left

private def box27654_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram61_left 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27654_11_gram62_left : Option (Grid 12) := box27654_11_gram62_leftRows.map Grid.ofRows
private theorem box27654_11_gram62_left_eq : splitChild? row27654Orientation.signs box27654_11_gram61_left 0 0 1 7 (-75435036252446) false = box27654_11_gram62_left := by decide +kernel

private def box27654_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram61_left 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27654_11_gram62_right : Option (Grid 12) := box27654_11_gram62_rightRows.map Grid.ofRows
private theorem box27654_11_gram62_right_eq : splitChild? row27654Orientation.signs box27654_11_gram61_left 0 0 1 7 (-75435036252446) true = box27654_11_gram62_right := by decide +kernel

private def box27654_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram62_left.bind (run row27654Orientation.signs 31 0xa095a0b4b08484939053b0729852a0528432b281527142715071327021707350435092502150954053104310a475507485325471507140713270b1707310))).map Grid.toRows)
private def box27654_11_gram63_run0 : Option (Grid 12) := box27654_11_gram63_run0Rows.map Grid.ofRows
private theorem box27654_11_gram63_run0_eq : (box27654_11_gram62_left.bind (run row27654Orientation.signs 31 0xa095a0b4b08484939053b0729852a0528432b281527142715071327021707350435092502150954053104310a475507485325471507140713270b1707310)) = box27654_11_gram63_run0 := by decide +kernel

private theorem box27654_11_gram63_run : box27654_11_gram62_left.bind (run row27654Orientation.signs 31 0xa095a0b4b08484939053b0729852a0528432b281527142715071327021707350435092502150954053104310a475507485325471507140713270b1707310) = box27654_11_gram63_run0 :=
  box27654_11_gram63_run0_eq

def box27654_11_gram63 : Tree 12 := .close 31 0xa095a0b4b08484939053b0729852a0528432b281527142715071327021707350435092502150954053104310a475507485325471507140713270b1707310
private theorem box27654_11_gram63_checked : box27654_11_gram63.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram63_run (by decide +kernel)

private def box27654_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram62_right.bind (run row27654Orientation.signs 22 0xb0848493b07398528532843280324371b37092704270327043509740954097307310b0745074507140717351))).map Grid.toRows)
private def box27654_11_gram64_run0 : Option (Grid 12) := box27654_11_gram64_run0Rows.map Grid.ofRows
private theorem box27654_11_gram64_run0_eq : (box27654_11_gram62_right.bind (run row27654Orientation.signs 22 0xb0848493b07398528532843280324371b37092704270327043509740954097307310b0745074507140717351)) = box27654_11_gram64_run0 := by decide +kernel

private theorem box27654_11_gram64_run : box27654_11_gram62_right.bind (run row27654Orientation.signs 22 0xb0848493b07398528532843280324371b37092704270327043509740954097307310b0745074507140717351) = box27654_11_gram64_run0 :=
  box27654_11_gram64_run0_eq

def box27654_11_gram64 : Tree 12 := .close 22 0xb0848493b07398528532843280324371b37092704270327043509740954097307310b0745074507140717351
private theorem box27654_11_gram64_checked : box27654_11_gram64.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram64_run (by decide +kernel)

def box27654_11_gram62 : Tree 12 := .split 0 0x0 1 7 (-75435036252446) box27654_11_gram63 box27654_11_gram64
private theorem box27654_11_gram62_checked : box27654_11_gram62.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram62_run box27654_11_gram62_left_eq box27654_11_gram62_right_eq box27654_11_gram63_checked box27654_11_gram64_checked

private def box27654_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram61_right.bind (run row27654Orientation.signs 2 0x95405071))).map Grid.toRows)
private def box27654_11_gram65_run0 : Option (Grid 12) := box27654_11_gram65_run0Rows.map Grid.ofRows
private theorem box27654_11_gram65_run0_eq : (box27654_11_gram61_right.bind (run row27654Orientation.signs 2 0x95405071)) = box27654_11_gram65_run0 := by decide +kernel

private theorem box27654_11_gram65_run : box27654_11_gram61_right.bind (run row27654Orientation.signs 2 0x95405071) = box27654_11_gram65_run0 :=
  box27654_11_gram65_run0_eq

private def box27654_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram65_run0 0 0 1 7 (-75435036252446) false).map Grid.toRows)
private def box27654_11_gram65_left : Option (Grid 12) := box27654_11_gram65_leftRows.map Grid.ofRows
private theorem box27654_11_gram65_left_eq : splitChild? row27654Orientation.signs box27654_11_gram65_run0 0 0 1 7 (-75435036252446) false = box27654_11_gram65_left := by decide +kernel

private def box27654_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram65_run0 0 0 1 7 (-75435036252446) true).map Grid.toRows)
private def box27654_11_gram65_right : Option (Grid 12) := box27654_11_gram65_rightRows.map Grid.ofRows
private theorem box27654_11_gram65_right_eq : splitChild? row27654Orientation.signs box27654_11_gram65_run0 0 0 1 7 (-75435036252446) true = box27654_11_gram65_right := by decide +kernel

private def box27654_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram65_left.bind (run row27654Orientation.signs 32 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175a7b4a0b4985287b1a451a490b170a150b540b0a5a09591749053a05297409540a295925390539540a49590538532954090535471b07150718721327021707310))).map Grid.toRows)
private def box27654_11_gram66_run0 : Option (Grid 12) := box27654_11_gram66_run0Rows.map Grid.ofRows
private theorem box27654_11_gram66_run0_eq : (box27654_11_gram65_left.bind (run row27654Orientation.signs 32 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175a7b4a0b4985287b1a451a490b170a150b540b0a5a09591749053a05297409540a295925390539540a49590538532954090535471b07150718721327021707310)) = box27654_11_gram66_run0 := by decide +kernel

private def box27654_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram66_run0.bind (run row27654Orientation.signs 32 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175))).map Grid.toRows)
private def box27654_11_gram66_run32 : Option (Grid 12) := box27654_11_gram66_run32Rows.map Grid.ofRows
private theorem box27654_11_gram66_run32_eq : (box27654_11_gram66_run0.bind (run row27654Orientation.signs 32 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175)) = box27654_11_gram66_run32 := by decide +kernel

private def box27654_11_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram66_run32.bind (run row27654Orientation.signs 20 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a490))).map Grid.toRows)
private def box27654_11_gram66_run64 : Option (Grid 12) := box27654_11_gram66_run64Rows.map Grid.ofRows
private theorem box27654_11_gram66_run64_eq : (box27654_11_gram66_run32.bind (run row27654Orientation.signs 20 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a490)) = box27654_11_gram66_run64 := by decide +kernel

private theorem box27654_11_gram66_run : box27654_11_gram65_left.bind (run row27654Orientation.signs 84 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175a7b4a0b4985287b1a451a490b170a150b540b0a5a09591749053a05297409540a295925390539540a49590538532954090535471b07150718721327021707310) = box27654_11_gram66_run64 :=
  run_from_eq row27654Orientation.signs 32 52 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175a7b4a0b4985287b1a451a490b170a150b540b0a5a09591749053a05297409540a295925390539540a49590538532954090535471b07150718721327021707310 box27654_11_gram66_run0_eq (run_from_eq row27654Orientation.signs 32 20 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175 box27654_11_gram66_run32_eq (box27654_11_gram66_run64_eq))

def box27654_11_gram66 : Tree 12 := .close 84 0x40a940b8a4b7a0b7b0a7a795a095a7b497a48094849384714371b071a751a4519841974184b0a4904350a1509740954050b791a5b0a5a0958475b175a175a7b4a0b48493905387b1b5718571b071a4517341a490b1704350a150b540954084b750b7b0a5b175a175a7b4a0b4985287b1a451a490b170a150b540b0a5a09591749053a05297409540a295925390539540a49590538532954090535471b07150718721327021707310
private theorem box27654_11_gram66_checked : box27654_11_gram66.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram66_run (by decide +kernel)

private def box27654_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram65_right.bind (run row27654Orientation.signs 2 0x95405471))).map Grid.toRows)
private def box27654_11_gram67_run0 : Option (Grid 12) := box27654_11_gram67_run0Rows.map Grid.ofRows
private theorem box27654_11_gram67_run0_eq : (box27654_11_gram65_right.bind (run row27654Orientation.signs 2 0x95405471)) = box27654_11_gram67_run0 := by decide +kernel

private theorem box27654_11_gram67_run : box27654_11_gram65_right.bind (run row27654Orientation.signs 2 0x95405471) = box27654_11_gram67_run0 :=
  box27654_11_gram67_run0_eq

private def box27654_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram67_run0 0 0 0 7 (115184666408871) false).map Grid.toRows)
private def box27654_11_gram67_left : Option (Grid 12) := box27654_11_gram67_leftRows.map Grid.ofRows
private theorem box27654_11_gram67_left_eq : splitChild? row27654Orientation.signs box27654_11_gram67_run0 0 0 0 7 (115184666408871) false = box27654_11_gram67_left := by decide +kernel

private def box27654_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_11_gram67_run0 0 0 0 7 (115184666408871) true).map Grid.toRows)
private def box27654_11_gram67_right : Option (Grid 12) := box27654_11_gram67_rightRows.map Grid.ofRows
private theorem box27654_11_gram67_right_eq : splitChild? row27654Orientation.signs box27654_11_gram67_run0 0 0 0 7 (115184666408871) true = box27654_11_gram67_right := by decide +kernel

private def box27654_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram67_left.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053b07298524371b27152715071852184217321a02180214270327021707350435092502150954050744071))).map Grid.toRows)
private def box27654_11_gram68_run0 : Option (Grid 12) := box27654_11_gram68_run0Rows.map Grid.ofRows
private theorem box27654_11_gram68_run0_eq : (box27654_11_gram67_left.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053b07298524371b27152715071852184217321a02180214270327021707350435092502150954050744071)) = box27654_11_gram68_run0 := by decide +kernel

private theorem box27654_11_gram68_run : box27654_11_gram67_left.bind (run row27654Orientation.signs 26 0xa095a0b4b08484939053b07298524371b27152715071852184217321a02180214270327021707350435092502150954050744071) = box27654_11_gram68_run0 :=
  box27654_11_gram68_run0_eq

def box27654_11_gram68 : Tree 12 := .close 26 0xa095a0b4b08484939053b07298524371b27152715071852184217321a02180214270327021707350435092502150954050744071
private theorem box27654_11_gram68_checked : box27654_11_gram68.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box27654_11_gram68_run (by decide +kernel)

private def box27654_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram67_right.bind (run row27654Orientation.signs 31 0x10baa0959053b0715071954050b7b0a5a095b175b5409540b0a5a0959053a052b5409540a29592539053b0729540b2879053b07150718721327021707310))).map Grid.toRows)
private def box27654_11_gram69_run0 : Option (Grid 12) := box27654_11_gram69_run0Rows.map Grid.ofRows
private theorem box27654_11_gram69_run0_eq : (box27654_11_gram67_right.bind (run row27654Orientation.signs 31 0x10baa0959053b0715071954050b7b0a5a095b175b5409540b0a5a0959053a052b5409540a29592539053b0729540b2879053b07150718721327021707310)) = box27654_11_gram69_run0 := by decide +kernel

private theorem box27654_11_gram69_run : box27654_11_gram67_right.bind (run row27654Orientation.signs 31 0x10baa0959053b0715071954050b7b0a5a095b175b5409540b0a5a0959053a052b5409540a29592539053b0729540b2879053b07150718721327021707310) = box27654_11_gram69_run0 :=
  box27654_11_gram69_run0_eq

def box27654_11_gram69 : Tree 12 := .close 31 0x10baa0959053b0715071954050b7b0a5a095b175b5409540b0a5a0959053a052b5409540a29592539053b0729540b2879053b07150718721327021707310
private theorem box27654_11_gram69_checked : box27654_11_gram69.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram69_run (by decide +kernel)

def box27654_11_gram67 : Tree 12 := .split 2 0x95405471 0 7 (115184666408871) box27654_11_gram68 box27654_11_gram69
private theorem box27654_11_gram67_checked : box27654_11_gram67.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram67_run box27654_11_gram67_left_eq box27654_11_gram67_right_eq box27654_11_gram68_checked box27654_11_gram69_checked

def box27654_11_gram65 : Tree 12 := .split 2 0x95405071 1 7 (-75435036252446) box27654_11_gram66 box27654_11_gram67
private theorem box27654_11_gram65_checked : box27654_11_gram65.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram65_run box27654_11_gram65_left_eq box27654_11_gram65_right_eq box27654_11_gram66_checked box27654_11_gram67_checked

def box27654_11_gram61 : Tree 12 := .split 1 0x5471 0 7 (112561406730957) box27654_11_gram62 box27654_11_gram65
private theorem box27654_11_gram61_checked : box27654_11_gram61.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27654_11_gram61_run box27654_11_gram61_left_eq box27654_11_gram61_right_eq box27654_11_gram62_checked box27654_11_gram65_checked

private def box27654_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_11_gram60_right.bind (run row27654Orientation.signs 25 0x84b08490983080b4b0848493b0739863905363528432803253714371b07150714071b3703270954073107154547150717351))).map Grid.toRows)
private def box27654_11_gram70_run0 : Option (Grid 12) := box27654_11_gram70_run0Rows.map Grid.ofRows
private theorem box27654_11_gram70_run0_eq : (box27654_11_gram60_right.bind (run row27654Orientation.signs 25 0x84b08490983080b4b0848493b0739863905363528432803253714371b07150714071b3703270954073107154547150717351)) = box27654_11_gram70_run0 := by decide +kernel

private theorem box27654_11_gram70_run : box27654_11_gram60_right.bind (run row27654Orientation.signs 25 0x84b08490983080b4b0848493b0739863905363528432803253714371b07150714071b3703270954073107154547150717351) = box27654_11_gram70_run0 :=
  box27654_11_gram70_run0_eq

def box27654_11_gram70 : Tree 12 := .close 25 0x84b08490983080b4b0848493b0739863905363528432803253714371b07150714071b3703270954073107154547150717351
private theorem box27654_11_gram70_checked : box27654_11_gram70.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box27654_11_gram70_run (by decide +kernel)

def box27654_11_gram60 : Tree 12 := .split 3 0xb07242b7b287 1 7 (-70895121175414) box27654_11_gram61 box27654_11_gram70
private theorem box27654_11_gram60_checked : box27654_11_gram60.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram56_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram60_run box27654_11_gram60_left_eq box27654_11_gram60_right_eq box27654_11_gram61_checked box27654_11_gram70_checked

def box27654_11_gram56 : Tree 12 := .split 4 0x4350b17450717351 0 7 (107314887375130) box27654_11_gram57 box27654_11_gram60
private theorem box27654_11_gram56_checked : box27654_11_gram56.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram56_run box27654_11_gram56_left_eq box27654_11_gram56_right_eq box27654_11_gram57_checked box27654_11_gram60_checked

def box27654_11_gram34 : Tree 12 := .split 0 0x0 1 7 (-79974951329477) box27654_11_gram35 box27654_11_gram56
theorem box27654_11_gram34_checked : box27654_11_gram34.checkToFrom row27654Orientation.signs (fun _ => false) box27654_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box27654_11_gram34_run box27654_11_gram34_left_eq box27654_11_gram34_right_eq box27654_11_gram35_checked box27654_11_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_6_gram69_run : box27658_6_gram51_right.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram51_right :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram51_right

private def box27658_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram51_right 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27658_6_gram69_left : Option (Grid 12) := box27658_6_gram69_leftRows.map Grid.ofRows
private theorem box27658_6_gram69_left_eq : splitChild? row27658Orientation.signs box27658_6_gram51_right 0 0 1 7 (-101574657136445) false = box27658_6_gram69_left := by decide +kernel

private def box27658_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram51_right 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27658_6_gram69_right : Option (Grid 12) := box27658_6_gram69_rightRows.map Grid.ofRows
private theorem box27658_6_gram69_right_eq : splitChild? row27658Orientation.signs box27658_6_gram51_right 0 0 1 7 (-101574657136445) true = box27658_6_gram69_right := by decide +kernel

private def box27658_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram69_left.bind (run row27658Orientation.signs 15 0xb38490535341403143509540905353415041403143509540547143715071))).map Grid.toRows)
private def box27658_6_gram70_run0 : Option (Grid 12) := box27658_6_gram70_run0Rows.map Grid.ofRows
private theorem box27658_6_gram70_run0_eq : (box27658_6_gram69_left.bind (run row27658Orientation.signs 15 0xb38490535341403143509540905353415041403143509540547143715071)) = box27658_6_gram70_run0 := by decide +kernel

private theorem box27658_6_gram70_run : box27658_6_gram69_left.bind (run row27658Orientation.signs 15 0xb38490535341403143509540905353415041403143509540547143715071) = box27658_6_gram70_run0 :=
  box27658_6_gram70_run0_eq

private def box27658_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram70_run0 0 0 0 7 (101440701172968) false).map Grid.toRows)
private def box27658_6_gram70_left : Option (Grid 12) := box27658_6_gram70_leftRows.map Grid.ofRows
private theorem box27658_6_gram70_left_eq : splitChild? row27658Orientation.signs box27658_6_gram70_run0 0 0 0 7 (101440701172968) false = box27658_6_gram70_left := by decide +kernel

private def box27658_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram70_run0 0 0 0 7 (101440701172968) true).map Grid.toRows)
private def box27658_6_gram70_right : Option (Grid 12) := box27658_6_gram70_rightRows.map Grid.ofRows
private theorem box27658_6_gram70_right_eq : splitChild? row27658Orientation.signs box27658_6_gram70_run0 0 0 0 7 (101440701172968) true = box27658_6_gram70_right := by decide +kernel

private def box27658_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram70_left.bind (run row27658Orientation.signs 11 0x97409140905353414031954021735073437132707310))).map Grid.toRows)
private def box27658_6_gram71_run0 : Option (Grid 12) := box27658_6_gram71_run0Rows.map Grid.ofRows
private theorem box27658_6_gram71_run0_eq : (box27658_6_gram70_left.bind (run row27658Orientation.signs 11 0x97409140905353414031954021735073437132707310)) = box27658_6_gram71_run0 := by decide +kernel

private theorem box27658_6_gram71_run : box27658_6_gram70_left.bind (run row27658Orientation.signs 11 0x97409140905353414031954021735073437132707310) = box27658_6_gram71_run0 :=
  box27658_6_gram71_run0_eq

private def box27658_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram71_run0 0 0 1 7 (-107396839211478) false).map Grid.toRows)
private def box27658_6_gram71_left : Option (Grid 12) := box27658_6_gram71_leftRows.map Grid.ofRows
private theorem box27658_6_gram71_left_eq : splitChild? row27658Orientation.signs box27658_6_gram71_run0 0 0 1 7 (-107396839211478) false = box27658_6_gram71_left := by decide +kernel

private def box27658_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram71_run0 0 0 1 7 (-107396839211478) true).map Grid.toRows)
private def box27658_6_gram71_right : Option (Grid 12) := box27658_6_gram71_rightRows.map Grid.ofRows
private theorem box27658_6_gram71_right_eq : splitChild? row27658Orientation.signs box27658_6_gram71_run0 0 0 1 7 (-107396839211478) true = box27658_6_gram71_right := by decide +kernel

private def box27658_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram71_left.bind (run row27658Orientation.signs 16 0x52a6a253a3b9a9b6b6a5b5936573527353419540b38476325471437132707310))).map Grid.toRows)
private def box27658_6_gram72_run0 : Option (Grid 12) := box27658_6_gram72_run0Rows.map Grid.ofRows
private theorem box27658_6_gram72_run0_eq : (box27658_6_gram71_left.bind (run row27658Orientation.signs 16 0x52a6a253a3b9a9b6b6a5b5936573527353419540b38476325471437132707310)) = box27658_6_gram72_run0 := by decide +kernel

private theorem box27658_6_gram72_run : box27658_6_gram71_left.bind (run row27658Orientation.signs 16 0x52a6a253a3b9a9b6b6a5b5936573527353419540b38476325471437132707310) = box27658_6_gram72_run0 :=
  box27658_6_gram72_run0_eq

def box27658_6_gram72 : Tree 12 := .close 16 0x52a6a253a3b9a9b6b6a5b5936573527353419540b38476325471437132707310
private theorem box27658_6_gram72_checked : box27658_6_gram72.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram71_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram72_run (by decide +kernel)

private def box27658_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram71_right.bind (run row27658Orientation.signs 14 0x65bab593954090535341504140319540b384b1939173547143715071))).map Grid.toRows)
private def box27658_6_gram73_run0 : Option (Grid 12) := box27658_6_gram73_run0Rows.map Grid.ofRows
private theorem box27658_6_gram73_run0_eq : (box27658_6_gram71_right.bind (run row27658Orientation.signs 14 0x65bab593954090535341504140319540b384b1939173547143715071)) = box27658_6_gram73_run0 := by decide +kernel

private theorem box27658_6_gram73_run : box27658_6_gram71_right.bind (run row27658Orientation.signs 14 0x65bab593954090535341504140319540b384b1939173547143715071) = box27658_6_gram73_run0 :=
  box27658_6_gram73_run0_eq

private def box27658_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram73_run0 0 0 0 7 (95628087381040) false).map Grid.toRows)
private def box27658_6_gram73_left : Option (Grid 12) := box27658_6_gram73_leftRows.map Grid.ofRows
private theorem box27658_6_gram73_left_eq : splitChild? row27658Orientation.signs box27658_6_gram73_run0 0 0 0 7 (95628087381040) false = box27658_6_gram73_left := by decide +kernel

private def box27658_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram73_run0 0 0 0 7 (95628087381040) true).map Grid.toRows)
private def box27658_6_gram73_right : Option (Grid 12) := box27658_6_gram73_rightRows.map Grid.ofRows
private theorem box27658_6_gram73_right_eq : splitChild? row27658Orientation.signs box27658_6_gram73_run0 0 0 0 7 (95628087381040) true = box27658_6_gram73_right := by decide +kernel

private def box27658_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram73_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a175b593a763a263a753a952a352827121709540a3b9a9b6a296b6a52174b59390536532a351927042709740954065baa9b6b6a5a165b59352739053653250714251534140319540b3845273617350737632437132707310))).map Grid.toRows)
private def box27658_6_gram74_run0 : Option (Grid 12) := box27658_6_gram74_run0Rows.map Grid.ofRows
private theorem box27658_6_gram74_run0_eq : (box27658_6_gram73_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b287a796b7a5b2a5a175b593a763a263a753a952a352827121709540a3b9a9b6a296b6a52174b59390536532a351927042709740954065baa9b6b6a5a165b59352739053653250714251534140319540b3845273617350737632437132707310)) = box27658_6_gram74_run0 := by decide +kernel

private def box27658_6_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram74_run0.bind (run row27658Orientation.signs 18 0x21b8b1a7b287a796b7a5b2a5a175b593a763a263a753a952a352827121709540a3b9a9b6))).map Grid.toRows)
private def box27658_6_gram74_run32 : Option (Grid 12) := box27658_6_gram74_run32Rows.map Grid.ofRows
private theorem box27658_6_gram74_run32_eq : (box27658_6_gram74_run0.bind (run row27658Orientation.signs 18 0x21b8b1a7b287a796b7a5b2a5a175b593a763a263a753a952a352827121709540a3b9a9b6)) = box27658_6_gram74_run32 := by decide +kernel

private theorem box27658_6_gram74_run : box27658_6_gram73_left.bind (run row27658Orientation.signs 50 0x21b8b1a7b287a796b7a5b2a5a175b593a763a263a753a952a352827121709540a3b9a9b6a296b6a52174b59390536532a351927042709740954065baa9b6b6a5a165b59352739053653250714251534140319540b3845273617350737632437132707310) = box27658_6_gram74_run32 :=
  run_from_eq row27658Orientation.signs 32 18 0x21b8b1a7b287a796b7a5b2a5a175b593a763a263a753a952a352827121709540a3b9a9b6a296b6a52174b59390536532a351927042709740954065baa9b6b6a5a165b59352739053653250714251534140319540b3845273617350737632437132707310 box27658_6_gram74_run0_eq (box27658_6_gram74_run32_eq)

def box27658_6_gram74 : Tree 12 := .close 50 0x21b8b1a7b287a796b7a5b2a5a175b593a763a263a753a952a352827121709540a3b9a9b6a296b6a52174b59390536532a351927042709740954065baa9b6b6a5a165b59352739053653250714251534140319540b3845273617350737632437132707310
private theorem box27658_6_gram74_checked : box27658_6_gram74.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram74_run (by decide +kernel)

private def box27658_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram73_right.bind (run row27658Orientation.signs 20 0x65a3a35265325341a321a3b9a397a9b6b6a5a265a165b38465735273617321737632437132707310))).map Grid.toRows)
private def box27658_6_gram75_run0 : Option (Grid 12) := box27658_6_gram75_run0Rows.map Grid.ofRows
private theorem box27658_6_gram75_run0_eq : (box27658_6_gram73_right.bind (run row27658Orientation.signs 20 0x65a3a35265325341a321a3b9a397a9b6b6a5a265a165b38465735273617321737632437132707310)) = box27658_6_gram75_run0 := by decide +kernel

private theorem box27658_6_gram75_run : box27658_6_gram73_right.bind (run row27658Orientation.signs 20 0x65a3a35265325341a321a3b9a397a9b6b6a5a265a165b38465735273617321737632437132707310) = box27658_6_gram75_run0 :=
  box27658_6_gram75_run0_eq

def box27658_6_gram75 : Tree 12 := .close 20 0x65a3a35265325341a321a3b9a397a9b6b6a5a265a165b38465735273617321737632437132707310
private theorem box27658_6_gram75_checked : box27658_6_gram75.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram73_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram75_run (by decide +kernel)

def box27658_6_gram73 : Tree 12 := .split 14 0x65bab593954090535341504140319540b384b1939173547143715071 0 7 (95628087381040) box27658_6_gram74 box27658_6_gram75
private theorem box27658_6_gram73_checked : box27658_6_gram73.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram73_run box27658_6_gram73_left_eq box27658_6_gram73_right_eq box27658_6_gram74_checked box27658_6_gram75_checked

def box27658_6_gram71 : Tree 12 := .split 11 0x97409140905353414031954021735073437132707310 1 7 (-107396839211478) box27658_6_gram72 box27658_6_gram73
private theorem box27658_6_gram71_checked : box27658_6_gram71.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram71_run box27658_6_gram71_left_eq box27658_6_gram71_right_eq box27658_6_gram72_checked box27658_6_gram73_checked

private def box27658_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram70_right.bind (run row27658Orientation.signs 17 0x52a6a2535341a3b9a9b6b6a5b384b593657352737632437153414370327095407310))).map Grid.toRows)
private def box27658_6_gram76_run0 : Option (Grid 12) := box27658_6_gram76_run0Rows.map Grid.ofRows
private theorem box27658_6_gram76_run0_eq : (box27658_6_gram70_right.bind (run row27658Orientation.signs 17 0x52a6a2535341a3b9a9b6b6a5b384b593657352737632437153414370327095407310)) = box27658_6_gram76_run0 := by decide +kernel

private theorem box27658_6_gram76_run : box27658_6_gram70_right.bind (run row27658Orientation.signs 17 0x52a6a2535341a3b9a9b6b6a5b384b593657352737632437153414370327095407310) = box27658_6_gram76_run0 :=
  box27658_6_gram76_run0_eq

def box27658_6_gram76 : Tree 12 := .close 17 0x52a6a2535341a3b9a9b6b6a5b384b593657352737632437153414370327095407310
private theorem box27658_6_gram76_checked : box27658_6_gram76.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram76_run (by decide +kernel)

def box27658_6_gram70 : Tree 12 := .split 15 0xb38490535341403143509540905353415041403143509540547143715071 0 7 (101440701172968) box27658_6_gram71 box27658_6_gram76
private theorem box27658_6_gram70_checked : box27658_6_gram70.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram70_run box27658_6_gram70_left_eq box27658_6_gram70_right_eq box27658_6_gram71_checked box27658_6_gram76_checked

private def box27658_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram69_right.bind (run row27658Orientation.signs 4 0xb384435054715071))).map Grid.toRows)
private def box27658_6_gram77_run0 : Option (Grid 12) := box27658_6_gram77_run0Rows.map Grid.ofRows
private theorem box27658_6_gram77_run0_eq : (box27658_6_gram69_right.bind (run row27658Orientation.signs 4 0xb384435054715071)) = box27658_6_gram77_run0 := by decide +kernel

private theorem box27658_6_gram77_run : box27658_6_gram69_right.bind (run row27658Orientation.signs 4 0xb384435054715071) = box27658_6_gram77_run0 :=
  box27658_6_gram77_run0_eq

private def box27658_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram77_run0 0 0 0 7 (101440701172968) false).map Grid.toRows)
private def box27658_6_gram77_left : Option (Grid 12) := box27658_6_gram77_leftRows.map Grid.ofRows
private theorem box27658_6_gram77_left_eq : splitChild? row27658Orientation.signs box27658_6_gram77_run0 0 0 0 7 (101440701172968) false = box27658_6_gram77_left := by decide +kernel

private def box27658_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram77_run0 0 0 0 7 (101440701172968) true).map Grid.toRows)
private def box27658_6_gram77_right : Option (Grid 12) := box27658_6_gram77_rightRows.map Grid.ofRows
private theorem box27658_6_gram77_right_eq : splitChild? row27658Orientation.signs box27658_6_gram77_run0 0 0 0 7 (101440701172968) true = box27658_6_gram77_right := by decide +kernel

private theorem box27658_6_gram78_run : box27658_6_gram77_left.bind (run row27658Orientation.signs 0 0x0) = box27658_6_gram77_left :=
  run_from_zero row27658Orientation.signs 0 box27658_6_gram77_left

private def box27658_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram77_left 0 0 1 7 (-95752475061412) false).map Grid.toRows)
private def box27658_6_gram78_left : Option (Grid 12) := box27658_6_gram78_leftRows.map Grid.ofRows
private theorem box27658_6_gram78_left_eq : splitChild? row27658Orientation.signs box27658_6_gram77_left 0 0 1 7 (-95752475061412) false = box27658_6_gram78_left := by decide +kernel

private def box27658_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram77_left 0 0 1 7 (-95752475061412) true).map Grid.toRows)
private def box27658_6_gram78_right : Option (Grid 12) := box27658_6_gram78_rightRows.map Grid.ofRows
private theorem box27658_6_gram78_right_eq : splitChild? row27658Orientation.signs box27658_6_gram77_left 0 0 1 7 (-95752475061412) true = box27658_6_gram78_right := by decide +kernel

private def box27658_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram78_left.bind (run row27658Orientation.signs 28 0xb184b193905391759174954021749053504142709740954090534071534140319540b384b084b08342538471547143718071507132707310))).map Grid.toRows)
private def box27658_6_gram79_run0 : Option (Grid 12) := box27658_6_gram79_run0Rows.map Grid.ofRows
private theorem box27658_6_gram79_run0_eq : (box27658_6_gram78_left.bind (run row27658Orientation.signs 28 0xb184b193905391759174954021749053504142709740954090534071534140319540b384b084b08342538471547143718071507132707310)) = box27658_6_gram79_run0 := by decide +kernel

private theorem box27658_6_gram79_run : box27658_6_gram78_left.bind (run row27658Orientation.signs 28 0xb184b193905391759174954021749053504142709740954090534071534140319540b384b084b08342538471547143718071507132707310) = box27658_6_gram79_run0 :=
  box27658_6_gram79_run0_eq

private def box27658_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram79_run0 0 0 0 7 (95628087381040) false).map Grid.toRows)
private def box27658_6_gram79_left : Option (Grid 12) := box27658_6_gram79_leftRows.map Grid.ofRows
private theorem box27658_6_gram79_left_eq : splitChild? row27658Orientation.signs box27658_6_gram79_run0 0 0 0 7 (95628087381040) false = box27658_6_gram79_left := by decide +kernel

private def box27658_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram79_run0 0 0 0 7 (95628087381040) true).map Grid.toRows)
private def box27658_6_gram79_right : Option (Grid 12) := box27658_6_gram79_rightRows.map Grid.ofRows
private theorem box27658_6_gram79_right_eq : splitChild? row27658Orientation.signs box27658_6_gram79_run0 0 0 0 7 (95628087381040) true = box27658_6_gram79_right := by decide +kernel

private def box27658_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram79_left.bind (run row27658Orientation.signs 30 0x956265bab59392535341b6219540b296b6a5b384b284b5939253905365326132b281437182715271427150714071b290927032702170974095407310))).map Grid.toRows)
private def box27658_6_gram80_run0 : Option (Grid 12) := box27658_6_gram80_run0Rows.map Grid.ofRows
private theorem box27658_6_gram80_run0_eq : (box27658_6_gram79_left.bind (run row27658Orientation.signs 30 0x956265bab59392535341b6219540b296b6a5b384b284b5939253905365326132b281437182715271427150714071b290927032702170974095407310)) = box27658_6_gram80_run0 := by decide +kernel

private theorem box27658_6_gram80_run : box27658_6_gram79_left.bind (run row27658Orientation.signs 30 0x956265bab59392535341b6219540b296b6a5b384b284b5939253905365326132b281437182715271427150714071b290927032702170974095407310) = box27658_6_gram80_run0 :=
  box27658_6_gram80_run0_eq

def box27658_6_gram80 : Tree 12 := .close 30 0x956265bab59392535341b6219540b296b6a5b384b284b5939253905365326132b281437182715271427150714071b290927032702170974095407310
private theorem box27658_6_gram80_checked : box27658_6_gram80.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram80_run (by decide +kernel)

private def box27658_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram79_right.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2a352a3b9a296b2a5b593a263b352a352a321a950a3b9b2a5a152a052a296a062a35192706097a9b6b6a5a165b593905365326132b2818271b29092709740954065ba2174b593527350739053534142709540b384b0846173507390537632437150714071327095407310))).map Grid.toRows)
private def box27658_6_gram81_run0 : Option (Grid 12) := box27658_6_gram81_run0Rows.map Grid.ofRows
private theorem box27658_6_gram81_run0_eq : (box27658_6_gram79_right.bind (run row27658Orientation.signs 32 0xb2a3a263b253b5a2a352a3b9a296b2a5b593a263b352a352a321a950a3b9b2a5a152a052a296a062a35192706097a9b6b6a5a165b593905365326132b2818271b29092709740954065ba2174b593527350739053534142709540b384b0846173507390537632437150714071327095407310)) = box27658_6_gram81_run0 := by decide +kernel

private def box27658_6_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram81_run0.bind (run row27658Orientation.signs 25 0xb2a3a263b253b5a2a352a3b9a296b2a5b593a263b352a352a321a950a3b9b2a5a152a052a296a062a35192706097a9b6b6a5))).map Grid.toRows)
private def box27658_6_gram81_run32 : Option (Grid 12) := box27658_6_gram81_run32Rows.map Grid.ofRows
private theorem box27658_6_gram81_run32_eq : (box27658_6_gram81_run0.bind (run row27658Orientation.signs 25 0xb2a3a263b253b5a2a352a3b9a296b2a5b593a263b352a352a321a950a3b9b2a5a152a052a296a062a35192706097a9b6b6a5)) = box27658_6_gram81_run32 := by decide +kernel

private theorem box27658_6_gram81_run : box27658_6_gram79_right.bind (run row27658Orientation.signs 57 0xb2a3a263b253b5a2a352a3b9a296b2a5b593a263b352a352a321a950a3b9b2a5a152a052a296a062a35192706097a9b6b6a5a165b593905365326132b2818271b29092709740954065ba2174b593527350739053534142709540b384b0846173507390537632437150714071327095407310) = box27658_6_gram81_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0xb2a3a263b253b5a2a352a3b9a296b2a5b593a263b352a352a321a950a3b9b2a5a152a052a296a062a35192706097a9b6b6a5a165b593905365326132b2818271b29092709740954065ba2174b593527350739053534142709540b384b0846173507390537632437150714071327095407310 box27658_6_gram81_run0_eq (box27658_6_gram81_run32_eq)

def box27658_6_gram81 : Tree 12 := .close 57 0xb2a3a263b253b5a2a352a3b9a296b2a5b593a263b352a352a321a950a3b9b2a5a152a052a296a062a35192706097a9b6b6a5a165b593905365326132b2818271b29092709740954065ba2174b593527350739053534142709540b384b0846173507390537632437150714071327095407310
private theorem box27658_6_gram81_checked : box27658_6_gram81.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram81_run (by decide +kernel)

def box27658_6_gram79 : Tree 12 := .split 28 0xb184b193905391759174954021749053504142709740954090534071534140319540b384b084b08342538471547143718071507132707310 0 7 (95628087381040) box27658_6_gram80 box27658_6_gram81
private theorem box27658_6_gram79_checked : box27658_6_gram79.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram79_run box27658_6_gram79_left_eq box27658_6_gram79_right_eq box27658_6_gram80_checked box27658_6_gram81_checked

private def box27658_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram78_right.bind (run row27658Orientation.signs 32 0x9175b384b084905340515341435095409053b281827150715341b2909270b1702170974095402130b0845074b083807342538471547143715071407132707310))).map Grid.toRows)
private def box27658_6_gram82_run0 : Option (Grid 12) := box27658_6_gram82_run0Rows.map Grid.ofRows
private theorem box27658_6_gram82_run0_eq : (box27658_6_gram78_right.bind (run row27658Orientation.signs 32 0x9175b384b084905340515341435095409053b281827150715341b2909270b1702170974095402130b0845074b083807342538471547143715071407132707310)) = box27658_6_gram82_run0 := by decide +kernel

private theorem box27658_6_gram82_run : box27658_6_gram78_right.bind (run row27658Orientation.signs 32 0x9175b384b084905340515341435095409053b281827150715341b2909270b1702170974095402130b0845074b083807342538471547143715071407132707310) = box27658_6_gram82_run0 :=
  box27658_6_gram82_run0_eq

private def box27658_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram82_run0 0 0 0 7 (95628087381040) false).map Grid.toRows)
private def box27658_6_gram82_left : Option (Grid 12) := box27658_6_gram82_leftRows.map Grid.ofRows
private theorem box27658_6_gram82_left_eq : splitChild? row27658Orientation.signs box27658_6_gram82_run0 0 0 0 7 (95628087381040) false = box27658_6_gram82_left := by decide +kernel

private def box27658_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram82_run0 0 0 0 7 (95628087381040) true).map Grid.toRows)
private def box27658_6_gram82_right : Option (Grid 12) := box27658_6_gram82_rightRows.map Grid.ofRows
private theorem box27658_6_gram82_right_eq : splitChild? row27658Orientation.signs box27658_6_gram82_run0 0 0 0 7 (95628087381040) true = box27658_6_gram82_right := by decide +kernel

private def box27658_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram82_left.bind (run row27658Orientation.signs 32 0x21b8b296b6a5b1848193925365325341b6219870847082709840b540b296b284b184b084b193b673657382738173807392539053763261324371527142718071327091702170b740974095407310))).map Grid.toRows)
private def box27658_6_gram83_run0 : Option (Grid 12) := box27658_6_gram83_run0Rows.map Grid.ofRows
private theorem box27658_6_gram83_run0_eq : (box27658_6_gram82_left.bind (run row27658Orientation.signs 32 0x21b8b296b6a5b1848193925365325341b6219870847082709840b540b296b284b184b084b193b673657382738173807392539053763261324371527142718071327091702170b740974095407310)) = box27658_6_gram83_run0 := by decide +kernel

private def box27658_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram83_run0.bind (run row27658Orientation.signs 7 0x21b8b296b6a5b184819392536532))).map Grid.toRows)
private def box27658_6_gram83_run32 : Option (Grid 12) := box27658_6_gram83_run32Rows.map Grid.ofRows
private theorem box27658_6_gram83_run32_eq : (box27658_6_gram83_run0.bind (run row27658Orientation.signs 7 0x21b8b296b6a5b184819392536532)) = box27658_6_gram83_run32 := by decide +kernel

private theorem box27658_6_gram83_run : box27658_6_gram82_left.bind (run row27658Orientation.signs 39 0x21b8b296b6a5b1848193925365325341b6219870847082709840b540b296b284b184b084b193b673657382738173807392539053763261324371527142718071327091702170b740974095407310) = box27658_6_gram83_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x21b8b296b6a5b1848193925365325341b6219870847082709840b540b296b284b184b084b193b673657382738173807392539053763261324371527142718071327091702170b740974095407310 box27658_6_gram83_run0_eq (box27658_6_gram83_run32_eq)

def box27658_6_gram83 : Tree 12 := .close 39 0x21b8b296b6a5b1848193925365325341b6219870847082709840b540b296b284b184b084b193b673657382738173807392539053763261324371527142718071327091702170b740974095407310
private theorem box27658_6_gram83_checked : box27658_6_gram83.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram83_run (by decide +kernel)

private def box27658_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram82_right.bind (run row27658Orientation.signs 32 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b67391738073925376326132437182715271427180715071407153414370327091702170b74095407310))).map Grid.toRows)
private def box27658_6_gram84_run0 : Option (Grid 12) := box27658_6_gram84_run0Rows.map Grid.ofRows
private theorem box27658_6_gram84_run0_eq : (box27658_6_gram82_right.bind (run row27658Orientation.signs 32 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b67391738073925376326132437182715271427180715071407153414370327091702170b74095407310)) = box27658_6_gram84_run0 := by decide +kernel

private def box27658_6_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram84_run0.bind (run row27658Orientation.signs 1 0x65ba))).map Grid.toRows)
private def box27658_6_gram84_run32 : Option (Grid 12) := box27658_6_gram84_run32Rows.map Grid.ofRows
private theorem box27658_6_gram84_run32_eq : (box27658_6_gram84_run0.bind (run row27658Orientation.signs 1 0x65ba)) = box27658_6_gram84_run32 := by decide +kernel

private theorem box27658_6_gram84_run : box27658_6_gram82_right.bind (run row27658Orientation.signs 33 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b67391738073925376326132437182715271427180715071407153414370327091702170b74095407310) = box27658_6_gram84_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b67391738073925376326132437182715271427180715071407153414370327091702170b74095407310 box27658_6_gram84_run0_eq (box27658_6_gram84_run32_eq)

def box27658_6_gram84 : Tree 12 := .close 33 0x65bab5a6b6a565325341b621b540b296b284b184b084b193b67391738073925376326132437182715271427180715071407153414370327091702170b74095407310
private theorem box27658_6_gram84_checked : box27658_6_gram84.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram84_run (by decide +kernel)

def box27658_6_gram82 : Tree 12 := .split 32 0x9175b384b084905340515341435095409053b281827150715341b2909270b1702170974095402130b0845074b083807342538471547143715071407132707310 0 7 (95628087381040) box27658_6_gram83 box27658_6_gram84
private theorem box27658_6_gram82_checked : box27658_6_gram82.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram82_run box27658_6_gram82_left_eq box27658_6_gram82_right_eq box27658_6_gram83_checked box27658_6_gram84_checked

def box27658_6_gram78 : Tree 12 := .split 0 0x0 1 7 (-95752475061412) box27658_6_gram79 box27658_6_gram82
private theorem box27658_6_gram78_checked : box27658_6_gram78.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram77_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram78_run box27658_6_gram78_left_eq box27658_6_gram78_right_eq box27658_6_gram79_checked box27658_6_gram82_checked

private def box27658_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram77_right.bind (run row27658Orientation.signs 12 0x95409053534140319540b083437180715071327021707310))).map Grid.toRows)
private def box27658_6_gram85_run0 : Option (Grid 12) := box27658_6_gram85_run0Rows.map Grid.ofRows
private theorem box27658_6_gram85_run0_eq : (box27658_6_gram77_right.bind (run row27658Orientation.signs 12 0x95409053534140319540b083437180715071327021707310)) = box27658_6_gram85_run0 := by decide +kernel

private theorem box27658_6_gram85_run : box27658_6_gram77_right.bind (run row27658Orientation.signs 12 0x95409053534140319540b083437180715071327021707310) = box27658_6_gram85_run0 :=
  box27658_6_gram85_run0_eq

private def box27658_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram85_run0 0 0 1 7 (-95752475061412) false).map Grid.toRows)
private def box27658_6_gram85_left : Option (Grid 12) := box27658_6_gram85_leftRows.map Grid.ofRows
private theorem box27658_6_gram85_left_eq : splitChild? row27658Orientation.signs box27658_6_gram85_run0 0 0 1 7 (-95752475061412) false = box27658_6_gram85_left := by decide +kernel

private def box27658_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram85_run0 0 0 1 7 (-95752475061412) true).map Grid.toRows)
private def box27658_6_gram85_right : Option (Grid 12) := box27658_6_gram85_rightRows.map Grid.ofRows
private theorem box27658_6_gram85_right_eq : splitChild? row27658Orientation.signs box27658_6_gram85_run0 0 0 1 7 (-95752475061412) true = box27658_6_gram85_right := by decide +kernel

private def box27658_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram85_left.bind (run row27658Orientation.signs 21 0x52a6a253a3b9a9b6b6a5b5936532954065bab59352739053534140319540b38454714371507132707310))).map Grid.toRows)
private def box27658_6_gram86_run0 : Option (Grid 12) := box27658_6_gram86_run0Rows.map Grid.ofRows
private theorem box27658_6_gram86_run0_eq : (box27658_6_gram85_left.bind (run row27658Orientation.signs 21 0x52a6a253a3b9a9b6b6a5b5936532954065bab59352739053534140319540b38454714371507132707310)) = box27658_6_gram86_run0 := by decide +kernel

private theorem box27658_6_gram86_run : box27658_6_gram85_left.bind (run row27658Orientation.signs 21 0x52a6a253a3b9a9b6b6a5b5936532954065bab59352739053534140319540b38454714371507132707310) = box27658_6_gram86_run0 :=
  box27658_6_gram86_run0_eq

def box27658_6_gram86 : Tree 12 := .close 21 0x52a6a253a3b9a9b6b6a5b5936532954065bab59352739053534140319540b38454714371507132707310
private theorem box27658_6_gram86_checked : box27658_6_gram86.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram85_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram86_run (by decide +kernel)

private def box27658_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram85_right.bind (run row27658Orientation.signs 17 0xb184b193954091409175905353414231403197409540b38490538471547143715071))).map Grid.toRows)
private def box27658_6_gram87_run0 : Option (Grid 12) := box27658_6_gram87_run0Rows.map Grid.ofRows
private theorem box27658_6_gram87_run0_eq : (box27658_6_gram85_right.bind (run row27658Orientation.signs 17 0xb184b193954091409175905353414231403197409540b38490538471547143715071)) = box27658_6_gram87_run0 := by decide +kernel

private theorem box27658_6_gram87_run : box27658_6_gram85_right.bind (run row27658Orientation.signs 17 0xb184b193954091409175905353414231403197409540b38490538471547143715071) = box27658_6_gram87_run0 :=
  box27658_6_gram87_run0_eq

private def box27658_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram87_run0 0 0 0 7 (107253314964896) false).map Grid.toRows)
private def box27658_6_gram87_left : Option (Grid 12) := box27658_6_gram87_leftRows.map Grid.ofRows
private theorem box27658_6_gram87_left_eq : splitChild? row27658Orientation.signs box27658_6_gram87_run0 0 0 0 7 (107253314964896) false = box27658_6_gram87_left := by decide +kernel

private def box27658_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram87_run0 0 0 0 7 (107253314964896) true).map Grid.toRows)
private def box27658_6_gram87_right : Option (Grid 12) := box27658_6_gram87_rightRows.map Grid.ofRows
private theorem box27658_6_gram87_right_eq : splitChild? row27658Orientation.signs box27658_6_gram87_run0 0 0 0 7 (107253314964896) true = box27658_6_gram87_right := by decide +kernel

private def box27658_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram87_left.bind (run row27658Orientation.signs 20 0x65bab5939740954090539540905353415041b29092704270b384b084217443714071427097407310))).map Grid.toRows)
private def box27658_6_gram88_run0 : Option (Grid 12) := box27658_6_gram88_run0Rows.map Grid.ofRows
private theorem box27658_6_gram88_run0_eq : (box27658_6_gram87_left.bind (run row27658Orientation.signs 20 0x65bab5939740954090539540905353415041b29092704270b384b084217443714071427097407310)) = box27658_6_gram88_run0 := by decide +kernel

private theorem box27658_6_gram88_run : box27658_6_gram87_left.bind (run row27658Orientation.signs 20 0x65bab5939740954090539540905353415041b29092704270b384b084217443714071427097407310) = box27658_6_gram88_run0 :=
  box27658_6_gram88_run0_eq

private def box27658_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram88_run0 0 0 1 7 (-92841384023895) false).map Grid.toRows)
private def box27658_6_gram88_left : Option (Grid 12) := box27658_6_gram88_leftRows.map Grid.ofRows
private theorem box27658_6_gram88_left_eq : splitChild? row27658Orientation.signs box27658_6_gram88_run0 0 0 1 7 (-92841384023895) false = box27658_6_gram88_left := by decide +kernel

private def box27658_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram88_run0 0 0 1 7 (-92841384023895) true).map Grid.toRows)
private def box27658_6_gram88_right : Option (Grid 12) := box27658_6_gram88_rightRows.map Grid.ofRows
private theorem box27658_6_gram88_right_eq : splitChild? row27658Orientation.signs box27658_6_gram88_run0 0 0 1 7 (-92841384023895) true = box27658_6_gram88_right := by decide +kernel

private def box27658_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram88_left.bind (run row27658Orientation.signs 24 0x65bab5a6b6a5b695b5936532527153412170954065bab695b38421745074657390537632547143715071407132707310))).map Grid.toRows)
private def box27658_6_gram89_run0 : Option (Grid 12) := box27658_6_gram89_run0Rows.map Grid.ofRows
private theorem box27658_6_gram89_run0_eq : (box27658_6_gram88_left.bind (run row27658Orientation.signs 24 0x65bab5a6b6a5b695b5936532527153412170954065bab695b38421745074657390537632547143715071407132707310)) = box27658_6_gram89_run0 := by decide +kernel

private theorem box27658_6_gram89_run : box27658_6_gram88_left.bind (run row27658Orientation.signs 24 0x65bab5a6b6a5b695b5936532527153412170954065bab695b38421745074657390537632547143715071407132707310) = box27658_6_gram89_run0 :=
  box27658_6_gram89_run0_eq

def box27658_6_gram89 : Tree 12 := .close 24 0x65bab5a6b6a5b695b5936532527153412170954065bab695b38421745074657390537632547143715071407132707310
private theorem box27658_6_gram89_checked : box27658_6_gram89.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram88_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram89_run (by decide +kernel)

private def box27658_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram88_right.bind (run row27658Orientation.signs 22 0xb182b1628271b261b62161b9b296b6a5b284b1849174817365326132b2818471827152714271327021707310))).map Grid.toRows)
private def box27658_6_gram90_run0 : Option (Grid 12) := box27658_6_gram90_run0Rows.map Grid.ofRows
private theorem box27658_6_gram90_run0_eq : (box27658_6_gram88_right.bind (run row27658Orientation.signs 22 0xb182b1628271b261b62161b9b296b6a5b284b1849174817365326132b2818471827152714271327021707310)) = box27658_6_gram90_run0 := by decide +kernel

private theorem box27658_6_gram90_run : box27658_6_gram88_right.bind (run row27658Orientation.signs 22 0xb182b1628271b261b62161b9b296b6a5b284b1849174817365326132b2818471827152714271327021707310) = box27658_6_gram90_run0 :=
  box27658_6_gram90_run0_eq

def box27658_6_gram90 : Tree 12 := .close 22 0xb182b1628271b261b62161b9b296b6a5b284b1849174817365326132b2818471827152714271327021707310
private theorem box27658_6_gram90_checked : box27658_6_gram90.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram88_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram90_run (by decide +kernel)

def box27658_6_gram88 : Tree 12 := .split 20 0x65bab5939740954090539540905353415041b29092704270b384b084217443714071427097407310 1 7 (-92841384023895) box27658_6_gram89 box27658_6_gram90
private theorem box27658_6_gram88_checked : box27658_6_gram88.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram87_left = true :=
  Tree.checkToFrom_split_eq box27658_6_gram88_run box27658_6_gram88_left_eq box27658_6_gram88_right_eq box27658_6_gram89_checked box27658_6_gram90_checked

private def box27658_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram87_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a2652174b5934270b740954065bab695b084b593527390536532534150414031b2909270827097409540b384b084527361739053763243718271807150714071327021707310))).map Grid.toRows)
private def box27658_6_gram91_run0 : Option (Grid 12) := box27658_6_gram91_run0Rows.map Grid.ofRows
private theorem box27658_6_gram91_run0_eq : (box27658_6_gram87_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a56175a2652174b5934270b740954065bab695b084b593527390536532534150414031b2909270827097409540b384b084527361739053763243718271807150714071327021707310)) = box27658_6_gram91_run0 := by decide +kernel

private def box27658_6_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram91_run0.bind (run row27658Orientation.signs 8 0x21b8b176b6a5b2a56175a2652174b593))).map Grid.toRows)
private def box27658_6_gram91_run32 : Option (Grid 12) := box27658_6_gram91_run32Rows.map Grid.ofRows
private theorem box27658_6_gram91_run32_eq : (box27658_6_gram91_run0.bind (run row27658Orientation.signs 8 0x21b8b176b6a5b2a56175a2652174b593)) = box27658_6_gram91_run32 := by decide +kernel

private theorem box27658_6_gram91_run : box27658_6_gram87_right.bind (run row27658Orientation.signs 40 0x21b8b176b6a5b2a56175a2652174b5934270b740954065bab695b084b593527390536532534150414031b2909270827097409540b384b084527361739053763243718271807150714071327021707310) = box27658_6_gram91_run32 :=
  run_from_eq row27658Orientation.signs 32 8 0x21b8b176b6a5b2a56175a2652174b5934270b740954065bab695b084b593527390536532534150414031b2909270827097409540b384b084527361739053763243718271807150714071327021707310 box27658_6_gram91_run0_eq (box27658_6_gram91_run32_eq)

def box27658_6_gram91 : Tree 12 := .close 40 0x21b8b176b6a5b2a56175a2652174b5934270b740954065bab695b084b593527390536532534150414031b2909270827097409540b384b084527361739053763243718271807150714071327021707310
private theorem box27658_6_gram91_checked : box27658_6_gram91.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram87_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram91_run (by decide +kernel)

def box27658_6_gram87 : Tree 12 := .split 17 0xb184b193954091409175905353414231403197409540b38490538471547143715071 0 7 (107253314964896) box27658_6_gram88 box27658_6_gram91
private theorem box27658_6_gram87_checked : box27658_6_gram87.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram85_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram87_run box27658_6_gram87_left_eq box27658_6_gram87_right_eq box27658_6_gram88_checked box27658_6_gram91_checked

def box27658_6_gram85 : Tree 12 := .split 12 0x95409053534140319540b083437180715071327021707310 1 7 (-95752475061412) box27658_6_gram86 box27658_6_gram87
private theorem box27658_6_gram85_checked : box27658_6_gram85.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram77_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram85_run box27658_6_gram85_left_eq box27658_6_gram85_right_eq box27658_6_gram86_checked box27658_6_gram87_checked

def box27658_6_gram77 : Tree 12 := .split 4 0xb384435054715071 0 7 (101440701172968) box27658_6_gram78 box27658_6_gram85
private theorem box27658_6_gram77_checked : box27658_6_gram77.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram69_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram77_run box27658_6_gram77_left_eq box27658_6_gram77_right_eq box27658_6_gram78_checked box27658_6_gram85_checked

def box27658_6_gram69 : Tree 12 := .split 0 0x0 1 7 (-101574657136445) box27658_6_gram70 box27658_6_gram77
theorem box27658_6_gram69_checked : box27658_6_gram69.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram69_run box27658_6_gram69_left_eq box27658_6_gram69_right_eq box27658_6_gram70_checked box27658_6_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

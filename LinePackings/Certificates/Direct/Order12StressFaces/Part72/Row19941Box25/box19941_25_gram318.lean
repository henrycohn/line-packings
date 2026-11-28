module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram272_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051))).map Grid.toRows)
private def box19941_25_gram318_run0 : Option (Grid 12) := box19941_25_gram318_run0Rows.map Grid.ofRows
private theorem box19941_25_gram318_run0_eq : (box19941_25_gram272_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051)) = box19941_25_gram318_run0 := by decide +kernel

private theorem box19941_25_gram318_run : box19941_25_gram272_right.bind (run row19941Orientation.signs 6 0xa3414351a1b454b1b251b051) = box19941_25_gram318_run0 :=
  box19941_25_gram318_run0_eq

private def box19941_25_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram318_run0 0 0 3 11 (-95180821442664) false).map Grid.toRows)
private def box19941_25_gram318_left : Option (Grid 12) := box19941_25_gram318_leftRows.map Grid.ofRows
private theorem box19941_25_gram318_left_eq : splitChild? row19941Orientation.signs box19941_25_gram318_run0 0 0 3 11 (-95180821442664) false = box19941_25_gram318_left := by decide +kernel

private def box19941_25_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram318_run0 0 0 3 11 (-95180821442664) true).map Grid.toRows)
private def box19941_25_gram318_right : Option (Grid 12) := box19941_25_gram318_rightRows.map Grid.ofRows
private theorem box19941_25_gram318_right_eq : splitChild? row19941Orientation.signs box19941_25_gram318_run0 0 0 3 11 (-95180821442664) true = box19941_25_gram318_right := by decide +kernel

private def box19941_25_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram318_left.bind (run row19941Orientation.signs 4 0xb073708181b3b731))).map Grid.toRows)
private def box19941_25_gram319_run0 : Option (Grid 12) := box19941_25_gram319_run0Rows.map Grid.ofRows
private theorem box19941_25_gram319_run0_eq : (box19941_25_gram318_left.bind (run row19941Orientation.signs 4 0xb073708181b3b731)) = box19941_25_gram319_run0 := by decide +kernel

private theorem box19941_25_gram319_run : box19941_25_gram318_left.bind (run row19941Orientation.signs 4 0xb073708181b3b731) = box19941_25_gram319_run0 :=
  box19941_25_gram319_run0_eq

private def box19941_25_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram319_run0 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram319_left : Option (Grid 12) := box19941_25_gram319_leftRows.map Grid.ofRows
private theorem box19941_25_gram319_left_eq : splitChild? row19941Orientation.signs box19941_25_gram319_run0 0 0 4 11 (49816930048273) false = box19941_25_gram319_left := by decide +kernel

private def box19941_25_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram319_run0 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram319_right : Option (Grid 12) := box19941_25_gram319_rightRows.map Grid.ofRows
private theorem box19941_25_gram319_right_eq : splitChild? row19941Orientation.signs box19941_25_gram319_run0 0 0 4 11 (49816930048273) true = box19941_25_gram319_right := by decide +kernel

private def box19941_25_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram319_left.bind (run row19941Orientation.signs 32 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7a8b3b7a3215360526532b671a671a3415341b0415041403165206320612043baa0b3b7a3a243a04360524351a341b041a04150414231403143baa1b454b143b1))).map Grid.toRows)
private def box19941_25_gram320_run0 : Option (Grid 12) := box19941_25_gram320_run0Rows.map Grid.ofRows
private theorem box19941_25_gram320_run0_eq : (box19941_25_gram319_left.bind (run row19941Orientation.signs 32 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7a8b3b7a3215360526532b671a671a3415341b0415041403165206320612043baa0b3b7a3a243a04360524351a341b041a04150414231403143baa1b454b143b1)) = box19941_25_gram320_run0 := by decide +kernel

private def box19941_25_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram320_run0.bind (run row19941Orientation.signs 32 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7))).map Grid.toRows)
private def box19941_25_gram320_run32 : Option (Grid 12) := box19941_25_gram320_run32Rows.map Grid.ofRows
private theorem box19941_25_gram320_run32_eq : (box19941_25_gram320_run0.bind (run row19941Orientation.signs 32 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7)) = box19941_25_gram320_run32 := by decide +kernel

private def box19941_25_gram320_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram320_run32.bind (run row19941Orientation.signs 32 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a7))).map Grid.toRows)
private def box19941_25_gram320_run64 : Option (Grid 12) := box19941_25_gram320_run64Rows.map Grid.ofRows
private theorem box19941_25_gram320_run64_eq : (box19941_25_gram320_run32.bind (run row19941Orientation.signs 32 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a7)) = box19941_25_gram320_run64 := by decide +kernel

private def box19941_25_gram320_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram320_run64.bind (run row19941Orientation.signs 14 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b4))).map Grid.toRows)
private def box19941_25_gram320_run96 : Option (Grid 12) := box19941_25_gram320_run96Rows.map Grid.ofRows
private theorem box19941_25_gram320_run96_eq : (box19941_25_gram320_run64.bind (run row19941Orientation.signs 14 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b4)) = box19941_25_gram320_run96 := by decide +kernel

private theorem box19941_25_gram320_run : box19941_25_gram319_left.bind (run row19941Orientation.signs 110 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7a8b3b7a3215360526532b671a671a3415341b0415041403165206320612043baa0b3b7a3a243a04360524351a341b041a04150414231403143baa1b454b143b1) = box19941_25_gram320_run96 :=
  run_from_eq row19941Orientation.signs 32 78 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7a8b3b7a3215360526532b671a671a3415341b0415041403165206320612043baa0b3b7a3a243a04360524351a341b041a04150414231403143baa1b454b143b1 box19941_25_gram320_run0_eq (run_from_eq row19941Orientation.signs 32 46 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7 box19941_25_gram320_run32_eq (run_from_eq row19941Orientation.signs 32 14 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a7 box19941_25_gram320_run64_eq (box19941_25_gram320_run96_eq)))

private def box19941_25_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram320_run96 0 0 1 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram320_left : Option (Grid 12) := box19941_25_gram320_leftRows.map Grid.ofRows
private theorem box19941_25_gram320_left_eq : splitChild? row19941Orientation.signs box19941_25_gram320_run96 0 0 1 11 (106521794291261) false = box19941_25_gram320_left := by decide +kernel

private def box19941_25_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram320_run96 0 0 1 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram320_right : Option (Grid 12) := box19941_25_gram320_rightRows.map Grid.ofRows
private theorem box19941_25_gram320_right_eq : splitChild? row19941Orientation.signs box19941_25_gram320_run96 0 0 1 11 (106521794291261) true = box19941_25_gram320_right := by decide +kernel

private def box19941_25_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram320_left.bind (run row19941Orientation.signs 32 0x1053536250b132a0b0a3a263a063a25360526532a5b163b0b630a13063203210b6a760b4a0b3b7a3b0a3605250b1b051b341a031b680a630a130213065203210))).map Grid.toRows)
private def box19941_25_gram321_run0 : Option (Grid 12) := box19941_25_gram321_run0Rows.map Grid.ofRows
private theorem box19941_25_gram321_run0_eq : (box19941_25_gram320_left.bind (run row19941Orientation.signs 32 0x1053536250b132a0b0a3a263a063a25360526532a5b163b0b630a13063203210b6a760b4a0b3b7a3b0a3605250b1b051b341a031b680a630a130213065203210)) = box19941_25_gram321_run0 := by decide +kernel

private theorem box19941_25_gram321_run : box19941_25_gram320_left.bind (run row19941Orientation.signs 32 0x1053536250b132a0b0a3a263a063a25360526532a5b163b0b630a13063203210b6a760b4a0b3b7a3b0a3605250b1b051b341a031b680a630a130213065203210) = box19941_25_gram321_run0 :=
  box19941_25_gram321_run0_eq

def box19941_25_gram321 : Tree 12 := .close 32 0x1053536250b132a0b0a3a263a063a25360526532a5b163b0b630a13063203210b6a760b4a0b3b7a3b0a3605250b1b051b341a031b680a630a130213065203210
private theorem box19941_25_gram321_checked : box19941_25_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram320_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram321_run (by decide +kernel)

private def box19941_25_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram320_right.bind (run row19941Orientation.signs 1 0xba31))).map Grid.toRows)
private def box19941_25_gram322_run0 : Option (Grid 12) := box19941_25_gram322_run0Rows.map Grid.ofRows
private theorem box19941_25_gram322_run0_eq : (box19941_25_gram320_right.bind (run row19941Orientation.signs 1 0xba31)) = box19941_25_gram322_run0 := by decide +kernel

private theorem box19941_25_gram322_run : box19941_25_gram320_right.bind (run row19941Orientation.signs 1 0xba31) = box19941_25_gram322_run0 :=
  box19941_25_gram322_run0_eq

def box19941_25_gram322 : Tree 12 := .close 1 0xba31
private theorem box19941_25_gram322_checked : box19941_25_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram320_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram322_run (by decide +kernel)

def box19941_25_gram320 : Tree 12 := .split 110 0x60b450b48694a0b3b0a380a3215350626052b05184b064b0b6a760b450b4a0b3b0a380a35062b051a03164b0a630a13021303210b6a760b4a0b3b0a321535062b051a03164b0a630a1302130321060b4a0b35062b05160b45062b6a760b464b0a630b6a760b4b0a3b671a031a630a130213063206120321060b421303210b6a721536052b6715041a031403164b0a630a13063206120321043bab6a7a8b3b7a3215360526532b671a671a3415341b0415041403165206320612043baa0b3b7a3a243a04360524351a341b041a04150414231403143baa1b454b143b1 1 11 (106521794291261) box19941_25_gram321 box19941_25_gram322
private theorem box19941_25_gram320_checked : box19941_25_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram319_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram320_run box19941_25_gram320_left_eq box19941_25_gram320_right_eq box19941_25_gram321_checked box19941_25_gram322_checked

private def box19941_25_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram319_right.bind (run row19941Orientation.signs 6 0x403174ba43baa2b5a5b484b0))).map Grid.toRows)
private def box19941_25_gram323_run0 : Option (Grid 12) := box19941_25_gram323_run0Rows.map Grid.ofRows
private theorem box19941_25_gram323_run0_eq : (box19941_25_gram319_right.bind (run row19941Orientation.signs 6 0x403174ba43baa2b5a5b484b0)) = box19941_25_gram323_run0 := by decide +kernel

private theorem box19941_25_gram323_run : box19941_25_gram319_right.bind (run row19941Orientation.signs 6 0x403174ba43baa2b5a5b484b0) = box19941_25_gram323_run0 :=
  box19941_25_gram323_run0_eq

private def box19941_25_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram323_run0 0 0 1 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram323_left : Option (Grid 12) := box19941_25_gram323_leftRows.map Grid.ofRows
private theorem box19941_25_gram323_left_eq : splitChild? row19941Orientation.signs box19941_25_gram323_run0 0 0 1 11 (106521794291261) false = box19941_25_gram323_left := by decide +kernel

private def box19941_25_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram323_run0 0 0 1 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram323_right : Option (Grid 12) := box19941_25_gram323_rightRows.map Grid.ofRows
private theorem box19941_25_gram323_right_eq : splitChild? row19941Orientation.signs box19941_25_gram323_run0 0 0 1 11 (106521794291261) true = box19941_25_gram323_right := by decide +kernel

private def box19941_25_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram323_left.bind (run row19941Orientation.signs 9 0x65716120605250b1b073615370b4b051b731))).map Grid.toRows)
private def box19941_25_gram324_run0 : Option (Grid 12) := box19941_25_gram324_run0Rows.map Grid.ofRows
private theorem box19941_25_gram324_run0_eq : (box19941_25_gram323_left.bind (run row19941Orientation.signs 9 0x65716120605250b1b073615370b4b051b731)) = box19941_25_gram324_run0 := by decide +kernel

private theorem box19941_25_gram324_run : box19941_25_gram323_left.bind (run row19941Orientation.signs 9 0x65716120605250b1b073615370b4b051b731) = box19941_25_gram324_run0 :=
  box19941_25_gram324_run0_eq

private def box19941_25_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram324_run0 0 0 4 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram324_left : Option (Grid 12) := box19941_25_gram324_leftRows.map Grid.ofRows
private theorem box19941_25_gram324_left_eq : splitChild? row19941Orientation.signs box19941_25_gram324_run0 0 0 4 11 (61157902896870) false = box19941_25_gram324_left := by decide +kernel

private def box19941_25_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram324_run0 0 0 4 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram324_right : Option (Grid 12) := box19941_25_gram324_rightRows.map Grid.ofRows
private theorem box19941_25_gram324_right_eq : splitChild? row19941Orientation.signs box19941_25_gram324_run0 0 0 4 11 (61157902896870) true = box19941_25_gram324_right := by decide +kernel

private def box19941_25_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram324_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031a63021306320321043baa0b42153605265326032a051b341a3415341b0415041403121306320321043ba215360524351b3415341504143baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_25_gram325_run0 : Option (Grid 12) := box19941_25_gram325_run0Rows.map Grid.ofRows
private theorem box19941_25_gram325_run0_eq : (box19941_25_gram324_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031a63021306320321043baa0b42153605265326032a051b341a3415341b0415041403121306320321043ba215360524351b3415341504143baa5b4a1b454b1b341)) = box19941_25_gram325_run0 := by decide +kernel

private def box19941_25_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram325_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031))).map Grid.toRows)
private def box19941_25_gram325_run32 : Option (Grid 12) := box19941_25_gram325_run32Rows.map Grid.ofRows
private theorem box19941_25_gram325_run32_eq : (box19941_25_gram325_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031)) = box19941_25_gram325_run32 := by decide +kernel

private def box19941_25_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram325_run32.bind (run row19941Orientation.signs 4 0xb2a3a263a653b253))).map Grid.toRows)
private def box19941_25_gram325_run64 : Option (Grid 12) := box19941_25_gram325_run64Rows.map Grid.ofRows
private theorem box19941_25_gram325_run64_eq : (box19941_25_gram325_run32.bind (run row19941Orientation.signs 4 0xb2a3a263a653b253)) = box19941_25_gram325_run64 := by decide +kernel

private theorem box19941_25_gram325_run : box19941_25_gram324_left.bind (run row19941Orientation.signs 68 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031a63021306320321043baa0b42153605265326032a051b341a3415341b0415041403121306320321043ba215360524351b3415341504143baa5b4a1b454b1b341) = box19941_25_gram325_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031a63021306320321043baa0b42153605265326032a051b341a3415341b0415041403121306320321043ba215360524351b3415341504143baa5b4a1b454b1b341 box19941_25_gram325_run0_eq (run_from_eq row19941Orientation.signs 32 4 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031 box19941_25_gram325_run32_eq (box19941_25_gram325_run64_eq))

def box19941_25_gram325 : Tree 12 := .close 68 0xb2a3a263a653b253a253536263b032a0a0b4b054b6a3a263a063506263b0b63060b4b654b6a7653264b0a63063203210a0b460b421303210b6a7a253215360526532b04150414031a63021306320321043baa0b42153605265326032a051b341a3415341b0415041403121306320321043ba215360524351b3415341504143baa5b4a1b454b1b341
private theorem box19941_25_gram325_checked : box19941_25_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram324_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram325_run (by decide +kernel)

private def box19941_25_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram324_right.bind (run row19941Orientation.signs 31 0x6152a632653264b0632060525041403143bab6a7a653a2536532b341a341632043ba60524351b3415041403184b043ba71baa5b4a1b470b4b07354b1b341))).map Grid.toRows)
private def box19941_25_gram326_run0 : Option (Grid 12) := box19941_25_gram326_run0Rows.map Grid.ofRows
private theorem box19941_25_gram326_run0_eq : (box19941_25_gram324_right.bind (run row19941Orientation.signs 31 0x6152a632653264b0632060525041403143bab6a7a653a2536532b341a341632043ba60524351b3415041403184b043ba71baa5b4a1b470b4b07354b1b341)) = box19941_25_gram326_run0 := by decide +kernel

private theorem box19941_25_gram326_run : box19941_25_gram324_right.bind (run row19941Orientation.signs 31 0x6152a632653264b0632060525041403143bab6a7a653a2536532b341a341632043ba60524351b3415041403184b043ba71baa5b4a1b470b4b07354b1b341) = box19941_25_gram326_run0 :=
  box19941_25_gram326_run0_eq

private def box19941_25_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram326_run0 0 0 3 11 (-103673908430814) false).map Grid.toRows)
private def box19941_25_gram326_left : Option (Grid 12) := box19941_25_gram326_leftRows.map Grid.ofRows
private theorem box19941_25_gram326_left_eq : splitChild? row19941Orientation.signs box19941_25_gram326_run0 0 0 3 11 (-103673908430814) false = box19941_25_gram326_left := by decide +kernel

private def box19941_25_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram326_run0 0 0 3 11 (-103673908430814) true).map Grid.toRows)
private def box19941_25_gram326_right : Option (Grid 12) := box19941_25_gram326_rightRows.map Grid.ofRows
private theorem box19941_25_gram326_right_eq : splitChild? row19941Orientation.signs box19941_25_gram326_run0 0 0 3 11 (-103673908430814) true = box19941_25_gram326_right := by decide +kernel

private def box19941_25_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram326_left.bind (run row19941Orientation.signs 32 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a761b460b4917487b3b073725321536052a63263b143b150b19781b671b341a3415341403164b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b731))).map Grid.toRows)
private def box19941_25_gram327_run0 : Option (Grid 12) := box19941_25_gram327_run0Rows.map Grid.ofRows
private theorem box19941_25_gram327_run0_eq : (box19941_25_gram326_left.bind (run row19941Orientation.signs 32 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a761b460b4917487b3b073725321536052a63263b143b150b19781b671b341a3415341403164b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b731)) = box19941_25_gram327_run0 := by decide +kernel

private def box19941_25_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram327_run0.bind (run row19941Orientation.signs 32 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a7))).map Grid.toRows)
private def box19941_25_gram327_run32 : Option (Grid 12) := box19941_25_gram327_run32Rows.map Grid.ofRows
private theorem box19941_25_gram327_run32_eq : (box19941_25_gram327_run0.bind (run row19941Orientation.signs 32 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a7)) = box19941_25_gram327_run32 := by decide +kernel

private def box19941_25_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram327_run32.bind (run row19941Orientation.signs 10 0x431043ba4098a36580948073a563a65390626532))).map Grid.toRows)
private def box19941_25_gram327_run64 : Option (Grid 12) := box19941_25_gram327_run64Rows.map Grid.ofRows
private theorem box19941_25_gram327_run64_eq : (box19941_25_gram327_run32.bind (run row19941Orientation.signs 10 0x431043ba4098a36580948073a563a65390626532)) = box19941_25_gram327_run64 := by decide +kernel

private theorem box19941_25_gram327_run : box19941_25_gram326_left.bind (run row19941Orientation.signs 74 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a761b460b4917487b3b073725321536052a63263b143b150b19781b671b341a3415341403164b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b731) = box19941_25_gram327_run64 :=
  run_from_eq row19941Orientation.signs 32 42 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a761b460b4917487b3b073725321536052a63263b143b150b19781b671b341a3415341403164b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b731 box19941_25_gram327_run0_eq (run_from_eq row19941Orientation.signs 32 10 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a7 box19941_25_gram327_run32_eq (box19941_25_gram327_run64_eq))

def box19941_25_gram327 : Tree 12 := .close 74 0x431043ba4098a36580948073a563a6539062653292b1b341403184b063b0b980321043bab26560b49174b65487b38073215390626052653263b150b192719761b34153419041403164b021306120321043bab6a761b460b4917487b3b073725321536052a63263b143b150b19781b671b341a3415341403164b0612074ba43bab6a760b4918487b381b370b3b07343b1b671b731
private theorem box19941_25_gram327_checked : box19941_25_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram326_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram327_run (by decide +kernel)

private def box19941_25_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram326_right.bind (run row19941Orientation.signs 32 0xa36263b0321021b5a2b360b3b2535362b632b251213063203210b6a721b5b2535362a63221306320321021b5a2b3b253a253605250b15341321043ba21b5b073b253))).map Grid.toRows)
private def box19941_25_gram328_run0 : Option (Grid 12) := box19941_25_gram328_run0Rows.map Grid.ofRows
private theorem box19941_25_gram328_run0_eq : (box19941_25_gram326_right.bind (run row19941Orientation.signs 32 0xa36263b0321021b5a2b360b3b2535362b632b251213063203210b6a721b5b2535362a63221306320321021b5a2b3b253a253605250b15341321043ba21b5b073b253)) = box19941_25_gram328_run0 := by decide +kernel

private def box19941_25_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram328_run0.bind (run row19941Orientation.signs 1 0xa362))).map Grid.toRows)
private def box19941_25_gram328_run32 : Option (Grid 12) := box19941_25_gram328_run32Rows.map Grid.ofRows
private theorem box19941_25_gram328_run32_eq : (box19941_25_gram328_run0.bind (run row19941Orientation.signs 1 0xa362)) = box19941_25_gram328_run32 := by decide +kernel

private theorem box19941_25_gram328_run : box19941_25_gram326_right.bind (run row19941Orientation.signs 33 0xa36263b0321021b5a2b360b3b2535362b632b251213063203210b6a721b5b2535362a63221306320321021b5a2b3b253a253605250b15341321043ba21b5b073b253) = box19941_25_gram328_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa36263b0321021b5a2b360b3b2535362b632b251213063203210b6a721b5b2535362a63221306320321021b5a2b3b253a253605250b15341321043ba21b5b073b253 box19941_25_gram328_run0_eq (box19941_25_gram328_run32_eq)

def box19941_25_gram328 : Tree 12 := .close 33 0xa36263b0321021b5a2b360b3b2535362b632b251213063203210b6a721b5b2535362a63221306320321021b5a2b3b253a253605250b15341321043ba21b5b073b253
private theorem box19941_25_gram328_checked : box19941_25_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram326_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram328_run (by decide +kernel)

def box19941_25_gram326 : Tree 12 := .split 31 0x6152a632653264b0632060525041403143bab6a7a653a2536532b341a341632043ba60524351b3415041403184b043ba71baa5b4a1b470b4b07354b1b341 3 11 (-103673908430814) box19941_25_gram327 box19941_25_gram328
private theorem box19941_25_gram326_checked : box19941_25_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram324_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram326_run box19941_25_gram326_left_eq box19941_25_gram326_right_eq box19941_25_gram327_checked box19941_25_gram328_checked

def box19941_25_gram324 : Tree 12 := .split 9 0x65716120605250b1b073615370b4b051b731 4 11 (61157902896870) box19941_25_gram325 box19941_25_gram326
private theorem box19941_25_gram324_checked : box19941_25_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram323_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram324_run box19941_25_gram324_left_eq box19941_25_gram324_right_eq box19941_25_gram325_checked box19941_25_gram326_checked

private def box19941_25_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram323_right.bind (run row19941Orientation.signs 32 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532a5b153b150b197816381b671b341a341b031403184b021306120321043baa1b4918487b3a1b381b370b3615321537043605253b143b150b1b971b341b731b031))).map Grid.toRows)
private def box19941_25_gram329_run0 : Option (Grid 12) := box19941_25_gram329_run0Rows.map Grid.ofRows
private theorem box19941_25_gram329_run0_eq : (box19941_25_gram323_right.bind (run row19941Orientation.signs 32 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532a5b153b150b197816381b671b341a341b031403184b021306120321043baa1b4918487b3a1b381b370b3615321537043605253b143b150b1b971b341b731b031)) = box19941_25_gram329_run0 := by decide +kernel

private def box19941_25_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram329_run0.bind (run row19941Orientation.signs 32 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532))).map Grid.toRows)
private def box19941_25_gram329_run32 : Option (Grid 12) := box19941_25_gram329_run32Rows.map Grid.ofRows
private theorem box19941_25_gram329_run32_eq : (box19941_25_gram329_run0.bind (run row19941Orientation.signs 32 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532)) = box19941_25_gram329_run32 := by decide +kernel

private def box19941_25_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram329_run32.bind (run row19941Orientation.signs 8 0xb142b2414231429621b592a4a974a964))).map Grid.toRows)
private def box19941_25_gram329_run64 : Option (Grid 12) := box19941_25_gram329_run64Rows.map Grid.ofRows
private theorem box19941_25_gram329_run64_eq : (box19941_25_gram329_run32.bind (run row19941Orientation.signs 8 0xb142b2414231429621b592a4a974a964)) = box19941_25_gram329_run64 := by decide +kernel

private theorem box19941_25_gram329_run : box19941_25_gram323_right.bind (run row19941Orientation.signs 72 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532a5b153b150b197816381b671b341a341b031403184b021306120321043baa1b4918487b3a1b381b370b3615321537043605253b143b150b1b971b341b731b031) = box19941_25_gram329_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532a5b153b150b197816381b671b341a341b031403184b021306120321043baa1b4918487b3a1b381b370b3615321537043605253b143b150b1b971b341b731b031 box19941_25_gram329_run0_eq (run_from_eq row19941Orientation.signs 32 8 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532 box19941_25_gram329_run32_eq (box19941_25_gram329_run64_eq))

def box19941_25_gram329 : Tree 12 := .close 72 0xb142b2414231429621b592a4a974a964b2a342a37483a263a653b25363b192b1b341423184b064b0b9806180321043bab6a786a7908790769174a8b387b381b374838073a653b253a253215360526532a5b153b150b197816381b671b341a341b031403184b021306120321043baa1b4918487b3a1b381b370b3615321537043605253b143b150b1b971b341b731b031
private theorem box19941_25_gram329_checked : box19941_25_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram323_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram329_run (by decide +kernel)

def box19941_25_gram323 : Tree 12 := .split 6 0x403174ba43baa2b5a5b484b0 1 11 (106521794291261) box19941_25_gram324 box19941_25_gram329
private theorem box19941_25_gram323_checked : box19941_25_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram319_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram323_run box19941_25_gram323_left_eq box19941_25_gram323_right_eq box19941_25_gram324_checked box19941_25_gram329_checked

def box19941_25_gram319 : Tree 12 := .split 4 0xb073708181b3b731 4 11 (49816930048273) box19941_25_gram320 box19941_25_gram323
private theorem box19941_25_gram319_checked : box19941_25_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram318_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram319_run box19941_25_gram319_left_eq box19941_25_gram319_right_eq box19941_25_gram320_checked box19941_25_gram323_checked

private def box19941_25_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram318_right.bind (run row19941Orientation.signs 13 0xa5b3a53274302130321021b5a2b3b25321303210a2b521b5b253))).map Grid.toRows)
private def box19941_25_gram330_run0 : Option (Grid 12) := box19941_25_gram330_run0Rows.map Grid.ofRows
private theorem box19941_25_gram330_run0_eq : (box19941_25_gram318_right.bind (run row19941Orientation.signs 13 0xa5b3a53274302130321021b5a2b3b25321303210a2b521b5b253)) = box19941_25_gram330_run0 := by decide +kernel

private theorem box19941_25_gram330_run : box19941_25_gram318_right.bind (run row19941Orientation.signs 13 0xa5b3a53274302130321021b5a2b3b25321303210a2b521b5b253) = box19941_25_gram330_run0 :=
  box19941_25_gram330_run0_eq

private def box19941_25_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram330_run0 0 0 4 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram330_left : Option (Grid 12) := box19941_25_gram330_leftRows.map Grid.ofRows
private theorem box19941_25_gram330_left_eq : splitChild? row19941Orientation.signs box19941_25_gram330_run0 0 0 4 11 (49816930048273) false = box19941_25_gram330_left := by decide +kernel

private def box19941_25_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram330_run0 0 0 4 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram330_right : Option (Grid 12) := box19941_25_gram330_rightRows.map Grid.ofRows
private theorem box19941_25_gram330_right_eq : splitChild? row19941Orientation.signs box19941_25_gram330_run0 0 0 4 11 (49816930048273) true = box19941_25_gram330_right := by decide +kernel

private def box19941_25_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram330_left.bind (run row19941Orientation.signs 3 0x534154ba43ba))).map Grid.toRows)
private def box19941_25_gram331_run0 : Option (Grid 12) := box19941_25_gram331_run0Rows.map Grid.ofRows
private theorem box19941_25_gram331_run0_eq : (box19941_25_gram330_left.bind (run row19941Orientation.signs 3 0x534154ba43ba)) = box19941_25_gram331_run0 := by decide +kernel

private theorem box19941_25_gram331_run : box19941_25_gram330_left.bind (run row19941Orientation.signs 3 0x534154ba43ba) = box19941_25_gram331_run0 :=
  box19941_25_gram331_run0_eq

def box19941_25_gram331 : Tree 12 := .close 3 0x534154ba43ba
private theorem box19941_25_gram331_checked : box19941_25_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram330_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram331_run (by decide +kernel)

private def box19941_25_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram330_right.bind (run row19941Orientation.signs 14 0x74a5a65365326320605243515041403175ba43baa5b4a1b4b75454b1))).map Grid.toRows)
private def box19941_25_gram332_run0 : Option (Grid 12) := box19941_25_gram332_run0Rows.map Grid.ofRows
private theorem box19941_25_gram332_run0_eq : (box19941_25_gram330_right.bind (run row19941Orientation.signs 14 0x74a5a65365326320605243515041403175ba43baa5b4a1b4b75454b1)) = box19941_25_gram332_run0 := by decide +kernel

private theorem box19941_25_gram332_run : box19941_25_gram330_right.bind (run row19941Orientation.signs 14 0x74a5a65365326320605243515041403175ba43baa5b4a1b4b75454b1) = box19941_25_gram332_run0 :=
  box19941_25_gram332_run0_eq

private def box19941_25_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram332_run0 0 0 1 11 (106521794291261) false).map Grid.toRows)
private def box19941_25_gram332_left : Option (Grid 12) := box19941_25_gram332_leftRows.map Grid.ofRows
private theorem box19941_25_gram332_left_eq : splitChild? row19941Orientation.signs box19941_25_gram332_run0 0 0 1 11 (106521794291261) false = box19941_25_gram332_left := by decide +kernel

private def box19941_25_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram332_run0 0 0 1 11 (106521794291261) true).map Grid.toRows)
private def box19941_25_gram332_right : Option (Grid 12) := box19941_25_gram332_rightRows.map Grid.ofRows
private theorem box19941_25_gram332_right_eq : splitChild? row19941Orientation.signs box19941_25_gram332_run0 0 0 1 11 (106521794291261) true = box19941_25_gram332_right := by decide +kernel

private def box19941_25_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram332_left.bind (run row19941Orientation.signs 32 0xa063a653605363a2a36253626052a6326532a05153415031502121306320321054baa276a1b521b5a5b3a2b372b3b253725353626052a6326032a5b1a3415041403121306320321043baa1b521b5b253a253a5b154b1b341))).map Grid.toRows)
private def box19941_25_gram333_run0 : Option (Grid 12) := box19941_25_gram333_run0Rows.map Grid.ofRows
private theorem box19941_25_gram333_run0_eq : (box19941_25_gram332_left.bind (run row19941Orientation.signs 32 0xa063a653605363a2a36253626052a6326532a05153415031502121306320321054baa276a1b521b5a5b3a2b372b3b253725353626052a6326032a5b1a3415041403121306320321043baa1b521b5b253a253a5b154b1b341)) = box19941_25_gram333_run0 := by decide +kernel

private def box19941_25_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram333_run0.bind (run row19941Orientation.signs 12 0xa063a653605363a2a36253626052a6326532a05153415031))).map Grid.toRows)
private def box19941_25_gram333_run32 : Option (Grid 12) := box19941_25_gram333_run32Rows.map Grid.ofRows
private theorem box19941_25_gram333_run32_eq : (box19941_25_gram333_run0.bind (run row19941Orientation.signs 12 0xa063a653605363a2a36253626052a6326532a05153415031)) = box19941_25_gram333_run32 := by decide +kernel

private theorem box19941_25_gram333_run : box19941_25_gram332_left.bind (run row19941Orientation.signs 44 0xa063a653605363a2a36253626052a6326532a05153415031502121306320321054baa276a1b521b5a5b3a2b372b3b253725353626052a6326032a5b1a3415041403121306320321043baa1b521b5b253a253a5b154b1b341) = box19941_25_gram333_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xa063a653605363a2a36253626052a6326532a05153415031502121306320321054baa276a1b521b5a5b3a2b372b3b253725353626052a6326032a5b1a3415041403121306320321043baa1b521b5b253a253a5b154b1b341 box19941_25_gram333_run0_eq (box19941_25_gram333_run32_eq)

def box19941_25_gram333 : Tree 12 := .close 44 0xa063a653605363a2a36253626052a6326532a05153415031502121306320321054baa276a1b521b5a5b3a2b372b3b253725353626052a6326032a5b1a3415041403121306320321043baa1b521b5b253a253a5b154b1b341
private theorem box19941_25_gram333_checked : box19941_25_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram332_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram333_run (by decide +kernel)

private def box19941_25_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram332_right.bind (run row19941Orientation.signs 32 0xa362a63263b0b630b6206320321021b560b3b253605265326032b671a341b04150414031b7302130632061203210b6a770b4a653745360524351a3415341b0415041403143b0b7306320a1b470b4b754605254b150b1b051b041))).map Grid.toRows)
private def box19941_25_gram334_run0 : Option (Grid 12) := box19941_25_gram334_run0Rows.map Grid.ofRows
private theorem box19941_25_gram334_run0_eq : (box19941_25_gram332_right.bind (run row19941Orientation.signs 32 0xa362a63263b0b630b6206320321021b560b3b253605265326032b671a341b04150414031b7302130632061203210b6a770b4a653745360524351a3415341b0415041403143b0b7306320a1b470b4b754605254b150b1b051b041)) = box19941_25_gram334_run0 := by decide +kernel

private def box19941_25_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram334_run0.bind (run row19941Orientation.signs 13 0xa362a63263b0b630b6206320321021b560b3b253605265326032))).map Grid.toRows)
private def box19941_25_gram334_run32 : Option (Grid 12) := box19941_25_gram334_run32Rows.map Grid.ofRows
private theorem box19941_25_gram334_run32_eq : (box19941_25_gram334_run0.bind (run row19941Orientation.signs 13 0xa362a63263b0b630b6206320321021b560b3b253605265326032)) = box19941_25_gram334_run32 := by decide +kernel

private theorem box19941_25_gram334_run : box19941_25_gram332_right.bind (run row19941Orientation.signs 45 0xa362a63263b0b630b6206320321021b560b3b253605265326032b671a341b04150414031b7302130632061203210b6a770b4a653745360524351a3415341b0415041403143b0b7306320a1b470b4b754605254b150b1b051b041) = box19941_25_gram334_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xa362a63263b0b630b6206320321021b560b3b253605265326032b671a341b04150414031b7302130632061203210b6a770b4a653745360524351a3415341b0415041403143b0b7306320a1b470b4b754605254b150b1b051b041 box19941_25_gram334_run0_eq (box19941_25_gram334_run32_eq)

def box19941_25_gram334 : Tree 12 := .close 45 0xa362a63263b0b630b6206320321021b560b3b253605265326032b671a341b04150414031b7302130632061203210b6a770b4a653745360524351a3415341b0415041403143b0b7306320a1b470b4b754605254b150b1b051b041
private theorem box19941_25_gram334_checked : box19941_25_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram332_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram334_run (by decide +kernel)

def box19941_25_gram332 : Tree 12 := .split 14 0x74a5a65365326320605243515041403175ba43baa5b4a1b4b75454b1 1 11 (106521794291261) box19941_25_gram333 box19941_25_gram334
private theorem box19941_25_gram332_checked : box19941_25_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram330_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram332_run box19941_25_gram332_left_eq box19941_25_gram332_right_eq box19941_25_gram333_checked box19941_25_gram334_checked

def box19941_25_gram330 : Tree 12 := .split 13 0xa5b3a53274302130321021b5a2b3b25321303210a2b521b5b253 4 11 (49816930048273) box19941_25_gram331 box19941_25_gram332
private theorem box19941_25_gram330_checked : box19941_25_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram318_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram330_run box19941_25_gram330_left_eq box19941_25_gram330_right_eq box19941_25_gram331_checked box19941_25_gram332_checked

def box19941_25_gram318 : Tree 12 := .split 6 0xa3414351a1b454b1b251b051 3 11 (-95180821442664) box19941_25_gram319 box19941_25_gram330
theorem box19941_25_gram318_checked : box19941_25_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram272_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram318_run box19941_25_gram318_left_eq box19941_25_gram318_right_eq box19941_25_gram319_checked box19941_25_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

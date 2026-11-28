module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_24_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram268_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051))).map Grid.toRows)
private def box19941_24_gram312_run0 : Option (Grid 12) := box19941_24_gram312_run0Rows.map Grid.ofRows
private theorem box19941_24_gram312_run0_eq : (box19941_24_gram268_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051)) = box19941_24_gram312_run0 := by decide +kernel

private theorem box19941_24_gram312_run : box19941_24_gram268_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051) = box19941_24_gram312_run0 :=
  box19941_24_gram312_run0_eq

private def box19941_24_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram312_run0 0 0 3 11 (-94769787918477) false).map Grid.toRows)
private def box19941_24_gram312_left : Option (Grid 12) := box19941_24_gram312_leftRows.map Grid.ofRows
private theorem box19941_24_gram312_left_eq : splitChild? row19941Orientation.signs box19941_24_gram312_run0 0 0 3 11 (-94769787918477) false = box19941_24_gram312_left := by decide +kernel

private def box19941_24_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram312_run0 0 0 3 11 (-94769787918477) true).map Grid.toRows)
private def box19941_24_gram312_right : Option (Grid 12) := box19941_24_gram312_rightRows.map Grid.ofRows
private theorem box19941_24_gram312_right_eq : splitChild? row19941Orientation.signs box19941_24_gram312_run0 0 0 3 11 (-94769787918477) true = box19941_24_gram312_right := by decide +kernel

private def box19941_24_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram312_left.bind (run row19941Orientation.signs 2 0x81b3b731))).map Grid.toRows)
private def box19941_24_gram313_run0 : Option (Grid 12) := box19941_24_gram313_run0Rows.map Grid.ofRows
private theorem box19941_24_gram313_run0_eq : (box19941_24_gram312_left.bind (run row19941Orientation.signs 2 0x81b3b731)) = box19941_24_gram313_run0 := by decide +kernel

private theorem box19941_24_gram313_run : box19941_24_gram312_left.bind (run row19941Orientation.signs 2 0x81b3b731) = box19941_24_gram313_run0 :=
  box19941_24_gram313_run0_eq

private def box19941_24_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram313_run0 0 0 4 11 (49315370295797) false).map Grid.toRows)
private def box19941_24_gram313_left : Option (Grid 12) := box19941_24_gram313_leftRows.map Grid.ofRows
private theorem box19941_24_gram313_left_eq : splitChild? row19941Orientation.signs box19941_24_gram313_run0 0 0 4 11 (49315370295797) false = box19941_24_gram313_left := by decide +kernel

private def box19941_24_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram313_run0 0 0 4 11 (49315370295797) true).map Grid.toRows)
private def box19941_24_gram313_right : Option (Grid 12) := box19941_24_gram313_rightRows.map Grid.ofRows
private theorem box19941_24_gram313_right_eq : splitChild? row19941Orientation.signs box19941_24_gram313_run0 0 0 4 11 (49315370295797) true = box19941_24_gram313_right := by decide +kernel

private def box19941_24_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram313_left.bind (run row19941Orientation.signs 32 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a130632043ba9184a8b3b7a387a360526532a3415041a031403184b0a1306520632043baa0b374a3a243a04360524351a341b041a04150414231403143baa1b454b143b1))).map Grid.toRows)
private def box19941_24_gram314_run0 : Option (Grid 12) := box19941_24_gram314_run0Rows.map Grid.ofRows
private theorem box19941_24_gram314_run0_eq : (box19941_24_gram313_left.bind (run row19941Orientation.signs 32 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a130632043ba9184a8b3b7a387a360526532a3415041a031403184b0a1306520632043baa0b374a3a243a04360524351a341b041a04150414231403143baa1b454b143b1)) = box19941_24_gram314_run0 := by decide +kernel

private def box19941_24_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram314_run0.bind (run row19941Orientation.signs 32 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a1306320))).map Grid.toRows)
private def box19941_24_gram314_run32 : Option (Grid 12) := box19941_24_gram314_run32Rows.map Grid.ofRows
private theorem box19941_24_gram314_run32_eq : (box19941_24_gram314_run0.bind (run row19941Orientation.signs 32 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a1306320)) = box19941_24_gram314_run32 := by decide +kernel

private def box19941_24_gram314_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram314_run32.bind (run row19941Orientation.signs 31 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a3))).map Grid.toRows)
private def box19941_24_gram314_run64 : Option (Grid 12) := box19941_24_gram314_run64Rows.map Grid.ofRows
private theorem box19941_24_gram314_run64_eq : (box19941_24_gram314_run32.bind (run row19941Orientation.signs 31 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a3)) = box19941_24_gram314_run64 := by decide +kernel

private theorem box19941_24_gram314_run : box19941_24_gram313_left.bind (run row19941Orientation.signs 95 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a130632043ba9184a8b3b7a387a360526532a3415041a031403184b0a1306520632043baa0b374a3a243a04360524351a341b041a04150414231403143baa1b454b143b1) = box19941_24_gram314_run64 :=
  run_from_eq row19941Orientation.signs 32 63 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a130632043ba9184a8b3b7a387a360526532a3415041a031403184b0a1306520632043baa0b374a3a243a04360524351a341b041a04150414231403143baa1b454b143b1 box19941_24_gram314_run0_eq (run_from_eq row19941Orientation.signs 32 31 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a1306320 box19941_24_gram314_run32_eq (box19941_24_gram314_run64_eq))

private def box19941_24_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram314_run64 0 0 1 11 (106133392324145) false).map Grid.toRows)
private def box19941_24_gram314_left : Option (Grid 12) := box19941_24_gram314_leftRows.map Grid.ofRows
private theorem box19941_24_gram314_left_eq : splitChild? row19941Orientation.signs box19941_24_gram314_run64 0 0 1 11 (106133392324145) false = box19941_24_gram314_left := by decide +kernel

private def box19941_24_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram314_run64 0 0 1 11 (106133392324145) true).map Grid.toRows)
private def box19941_24_gram314_right : Option (Grid 12) := box19941_24_gram314_rightRows.map Grid.ofRows
private theorem box19941_24_gram314_right_eq : splitChild? row19941Orientation.signs box19941_24_gram314_run64 0 0 1 11 (106133392324145) true = box19941_24_gram314_right := by decide +kernel

private def box19941_24_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram314_left.bind (run row19941Orientation.signs 32 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a25360526532a5b150b140b19571b05164b063b0b630a63060b491849574b654a0b3b0a35062605254b150b19781b051a03184b0a1306520))).map Grid.toRows)
private def box19941_24_gram315_run0 : Option (Grid 12) := box19941_24_gram315_run0Rows.map Grid.ofRows
private theorem box19941_24_gram315_run0_eq : (box19941_24_gram314_left.bind (run row19941Orientation.signs 32 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a25360526532a5b150b140b19571b05164b063b0b630a63060b491849574b654a0b3b0a35062605254b150b19781b051a03184b0a1306520)) = box19941_24_gram315_run0 := by decide +kernel

private def box19941_24_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram315_run0.bind (run row19941Orientation.signs 9 0xb42121b0b240429621b5b26592659564b654))).map Grid.toRows)
private def box19941_24_gram315_run32 : Option (Grid 12) := box19941_24_gram315_run32Rows.map Grid.ofRows
private theorem box19941_24_gram315_run32_eq : (box19941_24_gram315_run0.bind (run row19941Orientation.signs 9 0xb42121b0b240429621b5b26592659564b654)) = box19941_24_gram315_run32 := by decide +kernel

private theorem box19941_24_gram315_run : box19941_24_gram314_left.bind (run row19941Orientation.signs 41 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a25360526532a5b150b140b19571b05164b063b0b630a63060b491849574b654a0b3b0a35062605254b150b19781b051a03184b0a1306520) = box19941_24_gram315_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a25360526532a5b150b140b19571b05164b063b0b630a63060b491849574b654a0b3b0a35062605254b150b19781b051a03184b0a1306520 box19941_24_gram315_run0_eq (box19941_24_gram315_run32_eq)

def box19941_24_gram315 : Tree 12 := .close 41 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a25360526532a5b150b140b19571b05164b063b0b630a63060b491849574b654a0b3b0a35062605254b150b19781b051a03184b0a1306520
private theorem box19941_24_gram315_checked : box19941_24_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram314_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram315_run (by decide +kernel)

private def box19941_24_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram314_right.bind (run row19941Orientation.signs 2 0x41a343b1))).map Grid.toRows)
private def box19941_24_gram316_run0 : Option (Grid 12) := box19941_24_gram316_run0Rows.map Grid.ofRows
private theorem box19941_24_gram316_run0_eq : (box19941_24_gram314_right.bind (run row19941Orientation.signs 2 0x41a343b1)) = box19941_24_gram316_run0 := by decide +kernel

private theorem box19941_24_gram316_run : box19941_24_gram314_right.bind (run row19941Orientation.signs 2 0x41a343b1) = box19941_24_gram316_run0 :=
  box19941_24_gram316_run0_eq

def box19941_24_gram316 : Tree 12 := .close 2 0x41a343b1
private theorem box19941_24_gram316_checked : box19941_24_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram314_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram316_run (by decide +kernel)

def box19941_24_gram314 : Tree 12 := .split 95 0x60b4b054b0a350626052a03164b0b680a13060b450b486949184a0b3b0a3b05184b064b0b680869480a35062b051a03184b064b0a13060b4a0b3b0a380a35062b051a03160b45062b6a760b464b0a630a130b6a760b4b671a630612060b4b6719541a03164b06320b6a775b4615260526532b04150414031a630a130632043ba9184a8b3b7a387a360526532a3415041a031403184b0a1306520632043baa0b374a3a243a04360524351a341b041a04150414231403143baa1b454b143b1 1 11 (106133392324145) box19941_24_gram315 box19941_24_gram316
private theorem box19941_24_gram314_checked : box19941_24_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram313_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram314_run box19941_24_gram314_left_eq box19941_24_gram314_right_eq box19941_24_gram315_checked box19941_24_gram316_checked

private def box19941_24_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram313_right.bind (run row19941Orientation.signs 4 0x403174ba43baa2b5))).map Grid.toRows)
private def box19941_24_gram317_run0 : Option (Grid 12) := box19941_24_gram317_run0Rows.map Grid.ofRows
private theorem box19941_24_gram317_run0_eq : (box19941_24_gram313_right.bind (run row19941Orientation.signs 4 0x403174ba43baa2b5)) = box19941_24_gram317_run0 := by decide +kernel

private theorem box19941_24_gram317_run : box19941_24_gram313_right.bind (run row19941Orientation.signs 4 0x403174ba43baa2b5) = box19941_24_gram317_run0 :=
  box19941_24_gram317_run0_eq

private def box19941_24_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram317_run0 0 0 1 11 (106133392324145) false).map Grid.toRows)
private def box19941_24_gram317_left : Option (Grid 12) := box19941_24_gram317_leftRows.map Grid.ofRows
private theorem box19941_24_gram317_left_eq : splitChild? row19941Orientation.signs box19941_24_gram317_run0 0 0 1 11 (106133392324145) false = box19941_24_gram317_left := by decide +kernel

private def box19941_24_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram317_run0 0 0 1 11 (106133392324145) true).map Grid.toRows)
private def box19941_24_gram317_right : Option (Grid 12) := box19941_24_gram317_rightRows.map Grid.ofRows
private theorem box19941_24_gram317_right_eq : splitChild? row19941Orientation.signs box19941_24_gram317_run0 0 0 1 11 (106133392324145) true = box19941_24_gram317_right := by decide +kernel

private def box19941_24_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram317_left.bind (run row19941Orientation.signs 20 0x65326320605250b165716120b073605250b170b4b0734351a05174baa5b4a1b470b454b1b051b731))).map Grid.toRows)
private def box19941_24_gram318_run0 : Option (Grid 12) := box19941_24_gram318_run0Rows.map Grid.ofRows
private theorem box19941_24_gram318_run0_eq : (box19941_24_gram317_left.bind (run row19941Orientation.signs 20 0x65326320605250b165716120b073605250b170b4b0734351a05174baa5b4a1b470b454b1b051b731)) = box19941_24_gram318_run0 := by decide +kernel

private theorem box19941_24_gram318_run : box19941_24_gram317_left.bind (run row19941Orientation.signs 20 0x65326320605250b165716120b073605250b170b4b0734351a05174baa5b4a1b470b454b1b051b731) = box19941_24_gram318_run0 :=
  box19941_24_gram318_run0_eq

private def box19941_24_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram318_run0 0 0 3 11 (-106133392324147) false).map Grid.toRows)
private def box19941_24_gram318_left : Option (Grid 12) := box19941_24_gram318_leftRows.map Grid.ofRows
private theorem box19941_24_gram318_left_eq : splitChild? row19941Orientation.signs box19941_24_gram318_run0 0 0 3 11 (-106133392324147) false = box19941_24_gram318_left := by decide +kernel

private def box19941_24_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram318_run0 0 0 3 11 (-106133392324147) true).map Grid.toRows)
private def box19941_24_gram318_right : Option (Grid 12) := box19941_24_gram318_rightRows.map Grid.ofRows
private theorem box19941_24_gram318_right_eq : splitChild? row19941Orientation.signs box19941_24_gram318_run0 0 0 3 11 (-106133392324147) true = box19941_24_gram318_right := by decide +kernel

private def box19941_24_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram318_left.bind (run row19941Orientation.signs 32 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781b6716180b6a7908791a4b974a974a67471838173b0738073a341403164b074ba43bab6a786a7a8b387b381b370b3a6536052a3b153b143b150b1b671b731b031))).map Grid.toRows)
private def box19941_24_gram319_run0 : Option (Grid 12) := box19941_24_gram319_run0Rows.map Grid.ofRows
private theorem box19941_24_gram319_run0_eq : (box19941_24_gram318_left.bind (run row19941Orientation.signs 32 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781b6716180b6a7908791a4b974a974a67471838173b0738073a341403164b074ba43bab6a786a7a8b387b381b370b3a6536052a3b153b143b150b1b671b731b031)) = box19941_24_gram319_run0 := by decide +kernel

private def box19941_24_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram319_run0.bind (run row19941Orientation.signs 32 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781))).map Grid.toRows)
private def box19941_24_gram319_run32 : Option (Grid 12) := box19941_24_gram319_run32Rows.map Grid.ofRows
private theorem box19941_24_gram319_run32_eq : (box19941_24_gram319_run0.bind (run row19941Orientation.signs 32 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781)) = box19941_24_gram319_run32 := by decide +kernel

private def box19941_24_gram319_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram319_run32.bind (run row19941Orientation.signs 6 0x409880949062605292b150b1))).map Grid.toRows)
private def box19941_24_gram319_run64 : Option (Grid 12) := box19941_24_gram319_run64Rows.map Grid.ofRows
private theorem box19941_24_gram319_run64_eq : (box19941_24_gram319_run32.bind (run row19941Orientation.signs 6 0x409880949062605292b150b1)) = box19941_24_gram319_run64 := by decide +kernel

private theorem box19941_24_gram319_run : box19941_24_gram318_left.bind (run row19941Orientation.signs 70 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781b6716180b6a7908791a4b974a974a67471838173b0738073a341403164b074ba43bab6a786a7a8b387b381b370b3a6536052a3b153b143b150b1b671b731b031) = box19941_24_gram319_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781b6716180b6a7908791a4b974a974a67471838173b0738073a341403164b074ba43bab6a786a7a8b387b381b370b3a6536052a3b153b143b150b1b671b731b031 box19941_24_gram319_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781 box19941_24_gram319_run32_eq (box19941_24_gram319_run64_eq))

def box19941_24_gram319 : Tree 12 := .close 70 0x409880949062605292b150b1b26560b49174b654b2a3a263b063a653a2536532976184b064b063b0b9806180b63021303210b6a7907661b460b491748173a65321536052653263b150b19781b6716180b6a7908791a4b974a974a67471838173b0738073a341403164b074ba43bab6a786a7a8b387b381b370b3a6536052a3b153b143b150b1b671b731b031
private theorem box19941_24_gram319_checked : box19941_24_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram318_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram319_run (by decide +kernel)

private def box19941_24_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram318_right.bind (run row19941Orientation.signs 20 0x2130321061526532213063203210605250b1b6a721b5a653b253321021b5a5b3a0b370b3b073b253))).map Grid.toRows)
private def box19941_24_gram320_run0 : Option (Grid 12) := box19941_24_gram320_run0Rows.map Grid.ofRows
private theorem box19941_24_gram320_run0_eq : (box19941_24_gram318_right.bind (run row19941Orientation.signs 20 0x2130321061526532213063203210605250b1b6a721b5a653b253321021b5a5b3a0b370b3b073b253)) = box19941_24_gram320_run0 := by decide +kernel

private theorem box19941_24_gram320_run : box19941_24_gram318_right.bind (run row19941Orientation.signs 20 0x2130321061526532213063203210605250b1b6a721b5a653b253321021b5a5b3a0b370b3b073b253) = box19941_24_gram320_run0 :=
  box19941_24_gram320_run0_eq

private def box19941_24_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram320_run0 0 0 4 11 (60678974701466) false).map Grid.toRows)
private def box19941_24_gram320_left : Option (Grid 12) := box19941_24_gram320_leftRows.map Grid.ofRows
private theorem box19941_24_gram320_left_eq : splitChild? row19941Orientation.signs box19941_24_gram320_run0 0 0 4 11 (60678974701466) false = box19941_24_gram320_left := by decide +kernel

private def box19941_24_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram320_run0 0 0 4 11 (60678974701466) true).map Grid.toRows)
private def box19941_24_gram320_right : Option (Grid 12) := box19941_24_gram320_rightRows.map Grid.ofRows
private theorem box19941_24_gram320_right_eq : splitChild? row19941Orientation.signs box19941_24_gram320_run0 0 0 4 11 (60678974701466) true = box19941_24_gram320_right := by decide +kernel

private def box19941_24_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram320_left.bind (run row19941Orientation.signs 32 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6306320321043bab6a721b560b4b253536260526532b671a341b0415041403164b0b730a630213063206120321043ba21b560b4b25360524351a051a3415341b0415041403143baa5b4a1b454b1b671))).map Grid.toRows)
private def box19941_24_gram321_run0 : Option (Grid 12) := box19941_24_gram321_run0Rows.map Grid.ofRows
private theorem box19941_24_gram321_run0_eq : (box19941_24_gram320_left.bind (run row19941Orientation.signs 32 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6306320321043bab6a721b560b4b253536260526532b671a341b0415041403164b0b730a630213063206120321043ba21b560b4b25360524351a051a3415341b0415041403143baa5b4a1b454b1b671)) = box19941_24_gram321_run0 := by decide +kernel

private def box19941_24_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram321_run0.bind (run row19941Orientation.signs 23 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6306320321043bab6a721b560b4b253))).map Grid.toRows)
private def box19941_24_gram321_run32 : Option (Grid 12) := box19941_24_gram321_run32Rows.map Grid.ofRows
private theorem box19941_24_gram321_run32_eq : (box19941_24_gram321_run0.bind (run row19941Orientation.signs 23 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6306320321043bab6a721b560b4b253)) = box19941_24_gram321_run32 := by decide +kernel

private theorem box19941_24_gram321_run : box19941_24_gram320_left.bind (run row19941Orientation.signs 55 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6306320321043bab6a721b560b4b253536260526532b671a341b0415041403164b0b730a630213063206120321043ba21b560b4b25360524351a051a3415341b0415041403143baa5b4a1b454b1b671) = box19941_24_gram321_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6306320321043bab6a721b560b4b253536260526532b671a341b0415041403164b0b730a630213063206120321043ba21b560b4b25360524351a051a3415341b0415041403143baa5b4a1b454b1b671 box19941_24_gram321_run0_eq (box19941_24_gram321_run32_eq)

def box19941_24_gram321 : Tree 12 := .close 55 0xa16561a4a6b3a5b3b6a365a3a563b653a653536261526532534164b063b0b6306320321043bab6a721b560b4b253536260526532b671a341b0415041403164b0b730a630213063206120321043ba21b560b4b25360524351a051a3415341b0415041403143baa5b4a1b454b1b671
private theorem box19941_24_gram321_checked : box19941_24_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram320_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram321_run (by decide +kernel)

private def box19941_24_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram320_right.bind (run row19941Orientation.signs 5 0xb253a341403143baa5b4))).map Grid.toRows)
private def box19941_24_gram322_run0 : Option (Grid 12) := box19941_24_gram322_run0Rows.map Grid.ofRows
private theorem box19941_24_gram322_run0_eq : (box19941_24_gram320_right.bind (run row19941Orientation.signs 5 0xb253a341403143baa5b4)) = box19941_24_gram322_run0 := by decide +kernel

private theorem box19941_24_gram322_run : box19941_24_gram320_right.bind (run row19941Orientation.signs 5 0xb253a341403143baa5b4) = box19941_24_gram322_run0 :=
  box19941_24_gram322_run0_eq

private def box19941_24_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram322_run0 0 0 1 11 (100451590121310) false).map Grid.toRows)
private def box19941_24_gram322_left : Option (Grid 12) := box19941_24_gram322_leftRows.map Grid.ofRows
private theorem box19941_24_gram322_left_eq : splitChild? row19941Orientation.signs box19941_24_gram322_run0 0 0 1 11 (100451590121310) false = box19941_24_gram322_left := by decide +kernel

private def box19941_24_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram322_run0 0 0 1 11 (100451590121310) true).map Grid.toRows)
private def box19941_24_gram322_right : Option (Grid 12) := box19941_24_gram322_rightRows.map Grid.ofRows
private theorem box19941_24_gram322_right_eq : splitChild? row19941Orientation.signs box19941_24_gram322_run0 0 0 1 11 (100451590121310) true = box19941_24_gram322_right := by decide +kernel

private def box19941_24_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram322_left.bind (run row19941Orientation.signs 32 0xa043a362435163b03210b6a721b560b4b754a2b3b253a2535362b632b671b251534164b0b730a630213063206120321075ba74ba71ba21b5a5b4a1b4605254b150b1))).map Grid.toRows)
private def box19941_24_gram323_run0 : Option (Grid 12) := box19941_24_gram323_run0Rows.map Grid.ofRows
private theorem box19941_24_gram323_run0_eq : (box19941_24_gram322_left.bind (run row19941Orientation.signs 32 0xa043a362435163b03210b6a721b560b4b754a2b3b253a2535362b632b671b251534164b0b730a630213063206120321075ba74ba71ba21b5a5b4a1b4605254b150b1)) = box19941_24_gram323_run0 := by decide +kernel

private def box19941_24_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram323_run0.bind (run row19941Orientation.signs 1 0xa043))).map Grid.toRows)
private def box19941_24_gram323_run32 : Option (Grid 12) := box19941_24_gram323_run32Rows.map Grid.ofRows
private theorem box19941_24_gram323_run32_eq : (box19941_24_gram323_run0.bind (run row19941Orientation.signs 1 0xa043)) = box19941_24_gram323_run32 := by decide +kernel

private theorem box19941_24_gram323_run : box19941_24_gram322_left.bind (run row19941Orientation.signs 33 0xa043a362435163b03210b6a721b560b4b754a2b3b253a2535362b632b671b251534164b0b730a630213063206120321075ba74ba71ba21b5a5b4a1b4605254b150b1) = box19941_24_gram323_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa043a362435163b03210b6a721b560b4b754a2b3b253a2535362b632b671b251534164b0b730a630213063206120321075ba74ba71ba21b5a5b4a1b4605254b150b1 box19941_24_gram323_run0_eq (box19941_24_gram323_run32_eq)

def box19941_24_gram323 : Tree 12 := .close 33 0xa043a362435163b03210b6a721b560b4b754a2b3b253a2535362b632b671b251534164b0b730a630213063206120321075ba74ba71ba21b5a5b4a1b4605254b150b1
private theorem box19941_24_gram323_checked : box19941_24_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram322_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram323_run (by decide +kernel)

private def box19941_24_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram322_right.bind (run row19941Orientation.signs 32 0xb054b0a3a073a3625062a051a341403163b0321021b560b4b253a2536052b632b6714351a3415341504164b0632071bab6a7a5b4a1b4a653605254b150b1b251b051b041b731))).map Grid.toRows)
private def box19941_24_gram324_run0 : Option (Grid 12) := box19941_24_gram324_run0Rows.map Grid.ofRows
private theorem box19941_24_gram324_run0_eq : (box19941_24_gram322_right.bind (run row19941Orientation.signs 32 0xb054b0a3a073a3625062a051a341403163b0321021b560b4b253a2536052b632b6714351a3415341504164b0632071bab6a7a5b4a1b4a653605254b150b1b251b051b041b731)) = box19941_24_gram324_run0 := by decide +kernel

private def box19941_24_gram324_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram324_run0.bind (run row19941Orientation.signs 3 0xb054b0a3a073))).map Grid.toRows)
private def box19941_24_gram324_run32 : Option (Grid 12) := box19941_24_gram324_run32Rows.map Grid.ofRows
private theorem box19941_24_gram324_run32_eq : (box19941_24_gram324_run0.bind (run row19941Orientation.signs 3 0xb054b0a3a073)) = box19941_24_gram324_run32 := by decide +kernel

private theorem box19941_24_gram324_run : box19941_24_gram322_right.bind (run row19941Orientation.signs 35 0xb054b0a3a073a3625062a051a341403163b0321021b560b4b253a2536052b632b6714351a3415341504164b0632071bab6a7a5b4a1b4a653605254b150b1b251b051b041b731) = box19941_24_gram324_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb054b0a3a073a3625062a051a341403163b0321021b560b4b253a2536052b632b6714351a3415341504164b0632071bab6a7a5b4a1b4a653605254b150b1b251b051b041b731 box19941_24_gram324_run0_eq (box19941_24_gram324_run32_eq)

def box19941_24_gram324 : Tree 12 := .close 35 0xb054b0a3a073a3625062a051a341403163b0321021b560b4b253a2536052b632b6714351a3415341504164b0632071bab6a7a5b4a1b4a653605254b150b1b251b051b041b731
private theorem box19941_24_gram324_checked : box19941_24_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram322_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram324_run (by decide +kernel)

def box19941_24_gram322 : Tree 12 := .split 5 0xb253a341403143baa5b4 1 11 (100451590121310) box19941_24_gram323 box19941_24_gram324
private theorem box19941_24_gram322_checked : box19941_24_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram320_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram322_run box19941_24_gram322_left_eq box19941_24_gram322_right_eq box19941_24_gram323_checked box19941_24_gram324_checked

def box19941_24_gram320 : Tree 12 := .split 20 0x2130321061526532213063203210605250b1b6a721b5a653b253321021b5a5b3a0b370b3b073b253 4 11 (60678974701466) box19941_24_gram321 box19941_24_gram322
private theorem box19941_24_gram320_checked : box19941_24_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram318_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram320_run box19941_24_gram320_left_eq box19941_24_gram320_right_eq box19941_24_gram321_checked box19941_24_gram322_checked

def box19941_24_gram318 : Tree 12 := .split 20 0x65326320605250b165716120b073605250b170b4b0734351a05174baa5b4a1b470b454b1b051b731 3 11 (-106133392324147) box19941_24_gram319 box19941_24_gram320
private theorem box19941_24_gram318_checked : box19941_24_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram317_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram318_run box19941_24_gram318_left_eq box19941_24_gram318_right_eq box19941_24_gram319_checked box19941_24_gram320_checked

private def box19941_24_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram317_right.bind (run row19941Orientation.signs 32 0x429664b542b592659574b6a3b2a3a263a65365329781957163b0b630b6a760b49174a653b632653297816381b67161203210b6a7647575b4918487b3a5b381b3a653b2536153215360526532603253b150b19541b341a341b031403184b02130321074ba43ba63b8a5b4a1b4215354b153b143b1b671b051b341b731b031))).map Grid.toRows)
private def box19941_24_gram325_run0 : Option (Grid 12) := box19941_24_gram325_run0Rows.map Grid.ofRows
private theorem box19941_24_gram325_run0_eq : (box19941_24_gram317_right.bind (run row19941Orientation.signs 32 0x429664b542b592659574b6a3b2a3a263a65365329781957163b0b630b6a760b49174a653b632653297816381b67161203210b6a7647575b4918487b3a5b381b3a653b2536153215360526532603253b150b19541b341a341b031403184b02130321074ba43ba63b8a5b4a1b4215354b153b143b1b671b051b341b731b031)) = box19941_24_gram325_run0 := by decide +kernel

private def box19941_24_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram325_run0.bind (run row19941Orientation.signs 31 0x429664b542b592659574b6a3b2a3a263a65365329781957163b0b630b6a760b49174a653b632653297816381b67161203210b6a7647575b4918487b3a5b3))).map Grid.toRows)
private def box19941_24_gram325_run32 : Option (Grid 12) := box19941_24_gram325_run32Rows.map Grid.ofRows
private theorem box19941_24_gram325_run32_eq : (box19941_24_gram325_run0.bind (run row19941Orientation.signs 31 0x429664b542b592659574b6a3b2a3a263a65365329781957163b0b630b6a760b49174a653b632653297816381b67161203210b6a7647575b4918487b3a5b3)) = box19941_24_gram325_run32 := by decide +kernel

private theorem box19941_24_gram325_run : box19941_24_gram317_right.bind (run row19941Orientation.signs 63 0x429664b542b592659574b6a3b2a3a263a65365329781957163b0b630b6a760b49174a653b632653297816381b67161203210b6a7647575b4918487b3a5b381b3a653b2536153215360526532603253b150b19541b341a341b031403184b02130321074ba43ba63b8a5b4a1b4215354b153b143b1b671b051b341b731b031) = box19941_24_gram325_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x429664b542b592659574b6a3b2a3a263a65365329781957163b0b630b6a760b49174a653b632653297816381b67161203210b6a7647575b4918487b3a5b381b3a653b2536153215360526532603253b150b19541b341a341b031403184b02130321074ba43ba63b8a5b4a1b4215354b153b143b1b671b051b341b731b031 box19941_24_gram325_run0_eq (box19941_24_gram325_run32_eq)

def box19941_24_gram325 : Tree 12 := .close 63 0x429664b542b592659574b6a3b2a3a263a65365329781957163b0b630b6a760b49174a653b632653297816381b67161203210b6a7647575b4918487b3a5b381b3a653b2536153215360526532603253b150b19541b341a341b031403184b02130321074ba43ba63b8a5b4a1b4215354b153b143b1b671b051b341b731b031
private theorem box19941_24_gram325_checked : box19941_24_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram317_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram325_run (by decide +kernel)

def box19941_24_gram317 : Tree 12 := .split 4 0x403174ba43baa2b5 1 11 (106133392324145) box19941_24_gram318 box19941_24_gram325
private theorem box19941_24_gram317_checked : box19941_24_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram313_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram317_run box19941_24_gram317_left_eq box19941_24_gram317_right_eq box19941_24_gram318_checked box19941_24_gram325_checked

def box19941_24_gram313 : Tree 12 := .split 2 0x81b3b731 4 11 (49315370295797) box19941_24_gram314 box19941_24_gram317
private theorem box19941_24_gram313_checked : box19941_24_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram312_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram313_run box19941_24_gram313_left_eq box19941_24_gram313_right_eq box19941_24_gram314_checked box19941_24_gram317_checked

private def box19941_24_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram312_right.bind (run row19941Orientation.signs 32 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba21b574a5b754a5b3b25353622130321075ba21b5b25353622130321021b5b754a5b3b253a5326532743021306320321021b5a2b3b25321303210a2b521b5b253))).map Grid.toRows)
private def box19941_24_gram326_run0 : Option (Grid 12) := box19941_24_gram326_run0Rows.map Grid.ofRows
private theorem box19941_24_gram326_run0_eq : (box19941_24_gram312_right.bind (run row19941Orientation.signs 32 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba21b574a5b754a5b3b25353622130321075ba21b5b25353622130321021b5b754a5b3b253a5326532743021306320321021b5a2b3b25321303210a2b521b5b253)) = box19941_24_gram326_run0 := by decide +kernel

private def box19941_24_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram326_run0.bind (run row19941Orientation.signs 32 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba))).map Grid.toRows)
private def box19941_24_gram326_run32 : Option (Grid 12) := box19941_24_gram326_run32Rows.map Grid.ofRows
private theorem box19941_24_gram326_run32_eq : (box19941_24_gram326_run0.bind (run row19941Orientation.signs 32 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba)) = box19941_24_gram326_run32 := by decide +kernel

private def box19941_24_gram326_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram326_run32.bind (run row19941Orientation.signs 32 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b253725321535362))).map Grid.toRows)
private def box19941_24_gram326_run64 : Option (Grid 12) := box19941_24_gram326_run64Rows.map Grid.ofRows
private theorem box19941_24_gram326_run64_eq : (box19941_24_gram326_run32.bind (run row19941Orientation.signs 32 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b253725321535362)) = box19941_24_gram326_run64 := by decide +kernel

private def box19941_24_gram326_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram326_run64.bind (run row19941Orientation.signs 1 0xa063))).map Grid.toRows)
private def box19941_24_gram326_run96 : Option (Grid 12) := box19941_24_gram326_run96Rows.map Grid.ofRows
private theorem box19941_24_gram326_run96_eq : (box19941_24_gram326_run64.bind (run row19941Orientation.signs 1 0xa063)) = box19941_24_gram326_run96 := by decide +kernel

private theorem box19941_24_gram326_run : box19941_24_gram312_right.bind (run row19941Orientation.signs 97 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba21b574a5b754a5b3b25353622130321075ba21b5b25353622130321021b5b754a5b3b253a5326532743021306320321021b5a2b3b25321303210a2b521b5b253) = box19941_24_gram326_run96 :=
  run_from_eq row19941Orientation.signs 32 65 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba21b574a5b754a5b3b25353622130321075ba21b5b25353622130321021b5b754a5b3b253a5326532743021306320321021b5a2b3b25321303210a2b521b5b253 box19941_24_gram326_run0_eq (run_from_eq row19941Orientation.signs 32 33 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba box19941_24_gram326_run32_eq (run_from_eq row19941Orientation.signs 32 1 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b253725321535362 box19941_24_gram326_run64_eq (box19941_24_gram326_run96_eq)))

def box19941_24_gram326 : Tree 12 := .close 97 0xa063a653605363b263a260a2a3625362a0626052b63265326032b251a051a53150315021213063203210b6a7a276a1b5b754a5b3a2b372b3a653b25372532153536260526532a3517531502121306320321075ba54ba21b574a5b754a5b3b25353626052753150212130321075ba21b574a5b754a5b3b253536275312130321075ba21b574a5b754a5b3b25353622130321075ba21b5b25353622130321021b5b754a5b3b253a5326532743021306320321021b5a2b3b25321303210a2b521b5b253
private theorem box19941_24_gram326_checked : box19941_24_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram312_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram326_run (by decide +kernel)

def box19941_24_gram312 : Tree 12 := .split 7 0xa3414351a5b4a1b454b1b251b051 3 11 (-94769787918477) box19941_24_gram313 box19941_24_gram326
theorem box19941_24_gram312_checked : box19941_24_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram268_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram312_run box19941_24_gram312_left_eq box19941_24_gram312_right_eq box19941_24_gram313_checked box19941_24_gram326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

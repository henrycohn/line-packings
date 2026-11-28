module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram270_right.bind (run row19941Orientation.signs 7 0xa34143517541a1b454b1b251b051))).map Grid.toRows)
private def box19941_26_gram320_run0 : Option (Grid 12) := box19941_26_gram320_run0Rows.map Grid.ofRows
private theorem box19941_26_gram320_run0_eq : (box19941_26_gram270_right.bind (run row19941Orientation.signs 7 0xa34143517541a1b454b1b251b051)) = box19941_26_gram320_run0 := by decide +kernel

private theorem box19941_26_gram320_run : box19941_26_gram270_right.bind (run row19941Orientation.signs 7 0xa34143517541a1b454b1b251b051) = box19941_26_gram320_run0 :=
  box19941_26_gram320_run0_eq

private def box19941_26_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram320_run0 0 0 3 11 (-95592158019745) false).map Grid.toRows)
private def box19941_26_gram320_left : Option (Grid 12) := box19941_26_gram320_leftRows.map Grid.ofRows
private theorem box19941_26_gram320_left_eq : splitChild? row19941Orientation.signs box19941_26_gram320_run0 0 0 3 11 (-95592158019745) false = box19941_26_gram320_left := by decide +kernel

private def box19941_26_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram320_run0 0 0 3 11 (-95592158019745) true).map Grid.toRows)
private def box19941_26_gram320_right : Option (Grid 12) := box19941_26_gram320_rightRows.map Grid.ofRows
private theorem box19941_26_gram320_right_eq : splitChild? row19941Orientation.signs box19941_26_gram320_run0 0 0 3 11 (-95592158019745) true = box19941_26_gram320_right := by decide +kernel

private def box19941_26_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram320_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_26_gram321_run0 : Option (Grid 12) := box19941_26_gram321_run0Rows.map Grid.ofRows
private theorem box19941_26_gram321_run0_eq : (box19941_26_gram320_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_26_gram321_run0 := by decide +kernel

private theorem box19941_26_gram321_run : box19941_26_gram320_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_26_gram321_run0 :=
  box19941_26_gram321_run0_eq

private def box19941_26_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram321_run0 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram321_left : Option (Grid 12) := box19941_26_gram321_leftRows.map Grid.ofRows
private theorem box19941_26_gram321_left_eq : splitChild? row19941Orientation.signs box19941_26_gram321_run0 0 0 4 11 (50318914074800) false = box19941_26_gram321_left := by decide +kernel

private def box19941_26_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram321_run0 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram321_right : Option (Grid 12) := box19941_26_gram321_rightRows.map Grid.ofRows
private theorem box19941_26_gram321_right_eq : splitChild? row19941Orientation.signs box19941_26_gram321_run0 0 0 4 11 (50318914074800) true = box19941_26_gram321_right := by decide +kernel

private def box19941_26_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram321_left.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b4918460526532a5b1b341a341b0415041a031403184b0a1306520632043ba81b3a0b3a243a04360524351a051b341a341b0415041a53174314231403143baa1b454b143b1))).map Grid.toRows)
private def box19941_26_gram322_run0 : Option (Grid 12) := box19941_26_gram322_run0Rows.map Grid.ofRows
private theorem box19941_26_gram322_run0_eq : (box19941_26_gram321_left.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b4918460526532a5b1b341a341b0415041a031403184b0a1306520632043ba81b3a0b3a243a04360524351a051b341a341b0415041a53174314231403143baa1b454b143b1)) = box19941_26_gram322_run0 := by decide +kernel

private def box19941_26_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram322_run0.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b491846052))).map Grid.toRows)
private def box19941_26_gram322_run32 : Option (Grid 12) := box19941_26_gram322_run32Rows.map Grid.ofRows
private theorem box19941_26_gram322_run32_eq : (box19941_26_gram322_run0.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b491846052)) = box19941_26_gram322_run32 := by decide +kernel

private def box19941_26_gram322_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram322_run32.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a130))).map Grid.toRows)
private def box19941_26_gram322_run64 : Option (Grid 12) := box19941_26_gram322_run64Rows.map Grid.ofRows
private theorem box19941_26_gram322_run64_eq : (box19941_26_gram322_run32.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a130)) = box19941_26_gram322_run64 := by decide +kernel

private def box19941_26_gram322_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram322_run64.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b341))).map Grid.toRows)
private def box19941_26_gram322_run96 : Option (Grid 12) := box19941_26_gram322_run96Rows.map Grid.ofRows
private theorem box19941_26_gram322_run96_eq : (box19941_26_gram322_run64.bind (run row19941Orientation.signs 32 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b341)) = box19941_26_gram322_run96 := by decide +kernel

private def box19941_26_gram322_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram322_run96.bind (run row19941Orientation.signs 30 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3))).map Grid.toRows)
private def box19941_26_gram322_run128 : Option (Grid 12) := box19941_26_gram322_run128Rows.map Grid.ofRows
private theorem box19941_26_gram322_run128_eq : (box19941_26_gram322_run96.bind (run row19941Orientation.signs 30 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3)) = box19941_26_gram322_run128 := by decide +kernel

private theorem box19941_26_gram322_run : box19941_26_gram321_left.bind (run row19941Orientation.signs 158 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b4918460526532a5b1b341a341b0415041a031403184b0a1306520632043ba81b3a0b3a243a04360524351a051b341a341b0415041a53174314231403143baa1b454b143b1) = box19941_26_gram322_run128 :=
  run_from_eq row19941Orientation.signs 32 126 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b4918460526532a5b1b341a341b0415041a031403184b0a1306520632043ba81b3a0b3a243a04360524351a051b341a341b0415041a53174314231403143baa1b454b143b1 box19941_26_gram322_run0_eq (run_from_eq row19941Orientation.signs 32 94 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b491846052 box19941_26_gram322_run32_eq (run_from_eq row19941Orientation.signs 32 62 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a130 box19941_26_gram322_run64_eq (run_from_eq row19941Orientation.signs 32 30 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b341 box19941_26_gram322_run96_eq (box19941_26_gram322_run128_eq))))

def box19941_26_gram322 : Tree 12 := .close 158 0x809480a3a0639062a8b084b063b092a09076926560b49084a9649564a0b3b6a3a263a06360526532b05184b064b063b0b630b6a760b450b4b0a380a3506260526351b051b3419041a031403164b0b6806180a630a13043ba60b450b486949184957481b3a0b3b7a374a381a3b0a380a3a253506260529781b051b3415431403184b064b043ba60b450b4b054a8b3b0a380a35062b34153415431a031403164b0a13060b4a8b387b343bab6a7b34153415431a031403164b0a630a1306320321075ba43ba60b4a0b3b7a321536052b6719571b341534150415431a031403164b043bab6a7b7a39541b341a630a1306320612043ba63a770b4918460526532a5b1b341a341b0415041a031403184b0a1306520632043ba81b3a0b3a243a04360524351a051b341a341b0415041a53174314231403143baa1b454b143b1
private theorem box19941_26_gram322_checked : box19941_26_gram322.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram321_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram322_run (by decide +kernel)

private def box19941_26_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram321_right.bind (run row19941Orientation.signs 4 0x403174ba43baa1b4))).map Grid.toRows)
private def box19941_26_gram323_run0 : Option (Grid 12) := box19941_26_gram323_run0Rows.map Grid.ofRows
private theorem box19941_26_gram323_run0_eq : (box19941_26_gram321_right.bind (run row19941Orientation.signs 4 0x403174ba43baa1b4)) = box19941_26_gram323_run0 := by decide +kernel

private theorem box19941_26_gram323_run : box19941_26_gram321_right.bind (run row19941Orientation.signs 4 0x403174ba43baa1b4) = box19941_26_gram323_run0 :=
  box19941_26_gram323_run0_eq

private def box19941_26_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram323_run0 0 0 1 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram323_left : Option (Grid 12) := box19941_26_gram323_leftRows.map Grid.ofRows
private theorem box19941_26_gram323_left_eq : splitChild? row19941Orientation.signs box19941_26_gram323_run0 0 0 1 11 (106910469005980) false = box19941_26_gram323_left := by decide +kernel

private def box19941_26_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram323_run0 0 0 1 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram323_right : Option (Grid 12) := box19941_26_gram323_rightRows.map Grid.ofRows
private theorem box19941_26_gram323_right_eq : splitChild? row19941Orientation.signs box19941_26_gram323_run0 0 0 1 11 (106910469005980) true = box19941_26_gram323_right := by decide +kernel

private def box19941_26_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram323_left.bind (run row19941Orientation.signs 21 0x65326320605250b16571612043bab073605250b170b4b0734351b34174ba43ba70b454b1b051b341b731))).map Grid.toRows)
private def box19941_26_gram324_run0 : Option (Grid 12) := box19941_26_gram324_run0Rows.map Grid.ofRows
private theorem box19941_26_gram324_run0_eq : (box19941_26_gram323_left.bind (run row19941Orientation.signs 21 0x65326320605250b16571612043bab073605250b170b4b0734351b34174ba43ba70b454b1b051b341b731)) = box19941_26_gram324_run0 := by decide +kernel

private theorem box19941_26_gram324_run : box19941_26_gram323_left.bind (run row19941Orientation.signs 21 0x65326320605250b16571612043bab073605250b170b4b0734351b34174ba43ba70b454b1b051b341b731) = box19941_26_gram324_run0 :=
  box19941_26_gram324_run0_eq

private def box19941_26_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram324_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram324_left : Option (Grid 12) := box19941_26_gram324_leftRows.map Grid.ofRows
private theorem box19941_26_gram324_left_eq : splitChild? row19941Orientation.signs box19941_26_gram324_run0 0 0 4 11 (61637225061036) false = box19941_26_gram324_left := by decide +kernel

private def box19941_26_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram324_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram324_right : Option (Grid 12) := box19941_26_gram324_rightRows.map Grid.ofRows
private theorem box19941_26_gram324_right_eq : splitChild? row19941Orientation.signs box19941_26_gram324_run0 0 0 4 11 (61637225061036) true = box19941_26_gram324_right := by decide +kernel

private def box19941_26_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram324_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b460b4215360526532b671a051b341a3415341b04150414031213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_26_gram325_run0 : Option (Grid 12) := box19941_26_gram325_run0Rows.map Grid.ofRows
private theorem box19941_26_gram325_run0_eq : (box19941_26_gram324_left.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b460b4215360526532b671a051b341a3415341b04150414031213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1b341)) = box19941_26_gram325_run0 := by decide +kernel

private def box19941_26_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram325_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b4))).map Grid.toRows)
private def box19941_26_gram325_run32 : Option (Grid 12) := box19941_26_gram325_run32Rows.map Grid.ofRows
private theorem box19941_26_gram325_run32_eq : (box19941_26_gram325_run0.bind (run row19941Orientation.signs 32 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b4)) = box19941_26_gram325_run32 := by decide +kernel

private def box19941_26_gram325_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram325_run32.bind (run row19941Orientation.signs 5 0xb2a3a263a653b2535362))).map Grid.toRows)
private def box19941_26_gram325_run64 : Option (Grid 12) := box19941_26_gram325_run64Rows.map Grid.ofRows
private theorem box19941_26_gram325_run64_eq : (box19941_26_gram325_run32.bind (run row19941Orientation.signs 5 0xb2a3a263a653b2535362)) = box19941_26_gram325_run64 := by decide +kernel

private theorem box19941_26_gram325_run : box19941_26_gram324_left.bind (run row19941Orientation.signs 69 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b460b4215360526532b671a051b341a3415341b04150414031213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1b341) = box19941_26_gram325_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b460b4215360526532b671a051b341a3415341b04150414031213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1b341 box19941_26_gram325_run0_eq (run_from_eq row19941Orientation.signs 32 5 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b4 box19941_26_gram325_run32_eq (box19941_26_gram325_run64_eq))

def box19941_26_gram325 : Tree 12 := .close 69 0xb2a3a263a653b2535362653232a0a0b4b054b0a3a263a063a253506263b060b4b654a263653264b063203210b6a7215360526532b3415341b04150414031a63021306320321043baa0b460b4215360526532b671a051b341a3415341b04150414031213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1b341
private theorem box19941_26_gram325_checked : box19941_26_gram325.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram324_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram325_run (by decide +kernel)

private def box19941_26_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram324_right.bind (run row19941Orientation.signs 21 0xb6a7a6536532b341403184b06320612043ba6052a051b341a3415041403143ba71baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_26_gram326_run0 : Option (Grid 12) := box19941_26_gram326_run0Rows.map Grid.ofRows
private theorem box19941_26_gram326_run0_eq : (box19941_26_gram324_right.bind (run row19941Orientation.signs 21 0xb6a7a6536532b341403184b06320612043ba6052a051b341a3415041403143ba71baa5b4a1b454b1b341)) = box19941_26_gram326_run0 := by decide +kernel

private theorem box19941_26_gram326_run : box19941_26_gram324_right.bind (run row19941Orientation.signs 21 0xb6a7a6536532b341403184b06320612043ba6052a051b341a3415041403143ba71baa5b4a1b454b1b341) = box19941_26_gram326_run0 :=
  box19941_26_gram326_run0_eq

private def box19941_26_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram326_run0 0 0 3 11 (-103406798009511) false).map Grid.toRows)
private def box19941_26_gram326_left : Option (Grid 12) := box19941_26_gram326_leftRows.map Grid.ofRows
private theorem box19941_26_gram326_left_eq : splitChild? row19941Orientation.signs box19941_26_gram326_run0 0 0 3 11 (-103406798009511) false = box19941_26_gram326_left := by decide +kernel

private def box19941_26_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram326_run0 0 0 3 11 (-103406798009511) true).map Grid.toRows)
private def box19941_26_gram326_right : Option (Grid 12) := box19941_26_gram326_rightRows.map Grid.ofRows
private theorem box19941_26_gram326_right_eq : splitChild? row19941Orientation.signs box19941_26_gram326_run0 0 0 3 11 (-103406798009511) true = box19941_26_gram326_right := by decide +kernel

private def box19941_26_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram326_left.bind (run row19941Orientation.signs 32 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b381b38173b073807372532153605265329781b671b341a34153415041403164b0a630612074ba43ba63b8b6a760b4918487b381b370b3b07343b1b671b73164b0))).map Grid.toRows)
private def box19941_26_gram327_run0 : Option (Grid 12) := box19941_26_gram327_run0Rows.map Grid.ofRows
private theorem box19941_26_gram327_run0_eq : (box19941_26_gram326_left.bind (run row19941Orientation.signs 32 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b381b38173b073807372532153605265329781b671b341a34153415041403164b0a630612074ba43ba63b8b6a760b4918487b381b370b3b07343b1b671b73164b0)) = box19941_26_gram327_run0 := by decide +kernel

private def box19941_26_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram327_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b3))).map Grid.toRows)
private def box19941_26_gram327_run32 : Option (Grid 12) := box19941_26_gram327_run32Rows.map Grid.ofRows
private theorem box19941_26_gram327_run32_eq : (box19941_26_gram327_run0.bind (run row19941Orientation.signs 32 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b3)) = box19941_26_gram327_run32 := by decide +kernel

private def box19941_26_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram327_run32.bind (run row19941Orientation.signs 8 0x9130931093b891b49084906292b18490))).map Grid.toRows)
private def box19941_26_gram327_run64 : Option (Grid 12) := box19941_26_gram327_run64Rows.map Grid.ofRows
private theorem box19941_26_gram327_run64_eq : (box19941_26_gram327_run32.bind (run row19941Orientation.signs 8 0x9130931093b891b49084906292b18490)) = box19941_26_gram327_run64 := by decide +kernel

private theorem box19941_26_gram327_run : box19941_26_gram326_left.bind (run row19941Orientation.signs 72 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b381b38173b073807372532153605265329781b671b341a34153415041403164b0a630612074ba43ba63b8b6a760b4918487b381b370b3b07343b1b671b73164b0) = box19941_26_gram327_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b381b38173b073807372532153605265329781b671b341a34153415041403164b0a630612074ba43ba63b8b6a760b4918487b381b370b3b07343b1b671b73164b0 box19941_26_gram327_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b3 box19941_26_gram327_run32_eq (box19941_26_gram327_run64_eq))

def box19941_26_gram327 : Tree 12 := .close 72 0x9130931093b891b49084906292b18490b980b94060b49174b654b0738073b25390626052653263b150b192719761b3419041403184b064b061802130321043bab6a786a7b26561b460b49174a8b387b381b38173b073807372532153605265329781b671b341a34153415041403164b0a630612074ba43ba63b8b6a760b4918487b381b370b3b07343b1b671b73164b0
private theorem box19941_26_gram327_checked : box19941_26_gram327.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram326_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram327_run (by decide +kernel)

private def box19941_26_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram326_right.bind (run row19941Orientation.signs 32 0xa36263b0a2b360b3b2535362b632b251213063203210a27621b572b3b2535362b671a630213063206120321021b5a0b4b253605260325341504140312130321043ba21b5b073b253))).map Grid.toRows)
private def box19941_26_gram328_run0 : Option (Grid 12) := box19941_26_gram328_run0Rows.map Grid.ofRows
private theorem box19941_26_gram328_run0_eq : (box19941_26_gram326_right.bind (run row19941Orientation.signs 32 0xa36263b0a2b360b3b2535362b632b251213063203210a27621b572b3b2535362b671a630213063206120321021b5a0b4b253605260325341504140312130321043ba21b5b073b253)) = box19941_26_gram328_run0 := by decide +kernel

private def box19941_26_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram328_run0.bind (run row19941Orientation.signs 4 0xa36263b0a2b360b3))).map Grid.toRows)
private def box19941_26_gram328_run32 : Option (Grid 12) := box19941_26_gram328_run32Rows.map Grid.ofRows
private theorem box19941_26_gram328_run32_eq : (box19941_26_gram328_run0.bind (run row19941Orientation.signs 4 0xa36263b0a2b360b3)) = box19941_26_gram328_run32 := by decide +kernel

private theorem box19941_26_gram328_run : box19941_26_gram326_right.bind (run row19941Orientation.signs 36 0xa36263b0a2b360b3b2535362b632b251213063203210a27621b572b3b2535362b671a630213063206120321021b5a0b4b253605260325341504140312130321043ba21b5b073b253) = box19941_26_gram328_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xa36263b0a2b360b3b2535362b632b251213063203210a27621b572b3b2535362b671a630213063206120321021b5a0b4b253605260325341504140312130321043ba21b5b073b253 box19941_26_gram328_run0_eq (box19941_26_gram328_run32_eq)

def box19941_26_gram328 : Tree 12 := .close 36 0xa36263b0a2b360b3b2535362b632b251213063203210a27621b572b3b2535362b671a630213063206120321021b5a0b4b253605260325341504140312130321043ba21b5b073b253
private theorem box19941_26_gram328_checked : box19941_26_gram328.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram326_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram328_run (by decide +kernel)

def box19941_26_gram326 : Tree 12 := .split 21 0xb6a7a6536532b341403184b06320612043ba6052a051b341a3415041403143ba71baa5b4a1b454b1b341 3 11 (-103406798009511) box19941_26_gram327 box19941_26_gram328
private theorem box19941_26_gram326_checked : box19941_26_gram326.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram324_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram326_run box19941_26_gram326_left_eq box19941_26_gram326_right_eq box19941_26_gram327_checked box19941_26_gram328_checked

def box19941_26_gram324 : Tree 12 := .split 21 0x65326320605250b16571612043bab073605250b170b4b0734351b34174ba43ba70b454b1b051b341b731 4 11 (61637225061036) box19941_26_gram325 box19941_26_gram326
private theorem box19941_26_gram324_checked : box19941_26_gram324.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram323_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram324_run box19941_26_gram324_left_eq box19941_26_gram324_right_eq box19941_26_gram325_checked box19941_26_gram326_checked

private def box19941_26_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram323_right.bind (run row19941Orientation.signs 32 0x307663a5a675637575b47094a5b365a360a37483a653a04353629062605265326032a5b153b192b150b1b981978163819081b341a34190417531b031a031403184b061802130321043ba86a7a1b491a4b974a974a354a8b387b3a1b381b380b37453b25361532153605254b1a3b153b143b150b1b341b731b031))).map Grid.toRows)
private def box19941_26_gram329_run0 : Option (Grid 12) := box19941_26_gram329_run0Rows.map Grid.ofRows
private theorem box19941_26_gram329_run0_eq : (box19941_26_gram323_right.bind (run row19941Orientation.signs 32 0x307663a5a675637575b47094a5b365a360a37483a653a04353629062605265326032a5b153b192b150b1b981978163819081b341a34190417531b031a031403184b061802130321043ba86a7a1b491a4b974a974a354a8b387b3a1b381b380b37453b25361532153605254b1a3b153b143b150b1b341b731b031)) = box19941_26_gram329_run0 := by decide +kernel

private def box19941_26_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram329_run0.bind (run row19941Orientation.signs 29 0x307663a5a675637575b47094a5b365a360a37483a653a04353629062605265326032a5b153b192b150b1b981978163819081b341a34190417531))).map Grid.toRows)
private def box19941_26_gram329_run32 : Option (Grid 12) := box19941_26_gram329_run32Rows.map Grid.ofRows
private theorem box19941_26_gram329_run32_eq : (box19941_26_gram329_run0.bind (run row19941Orientation.signs 29 0x307663a5a675637575b47094a5b365a360a37483a653a04353629062605265326032a5b153b192b150b1b981978163819081b341a34190417531)) = box19941_26_gram329_run32 := by decide +kernel

private theorem box19941_26_gram329_run : box19941_26_gram323_right.bind (run row19941Orientation.signs 61 0x307663a5a675637575b47094a5b365a360a37483a653a04353629062605265326032a5b153b192b150b1b981978163819081b341a34190417531b031a031403184b061802130321043ba86a7a1b491a4b974a974a354a8b387b3a1b381b380b37453b25361532153605254b1a3b153b143b150b1b341b731b031) = box19941_26_gram329_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x307663a5a675637575b47094a5b365a360a37483a653a04353629062605265326032a5b153b192b150b1b981978163819081b341a34190417531b031a031403184b061802130321043ba86a7a1b491a4b974a974a354a8b387b3a1b381b380b37453b25361532153605254b1a3b153b143b150b1b341b731b031 box19941_26_gram329_run0_eq (box19941_26_gram329_run32_eq)

def box19941_26_gram329 : Tree 12 := .close 61 0x307663a5a675637575b47094a5b365a360a37483a653a04353629062605265326032a5b153b192b150b1b981978163819081b341a34190417531b031a031403184b061802130321043ba86a7a1b491a4b974a974a354a8b387b3a1b381b380b37453b25361532153605254b1a3b153b143b150b1b341b731b031
private theorem box19941_26_gram329_checked : box19941_26_gram329.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram323_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram329_run (by decide +kernel)

def box19941_26_gram323 : Tree 12 := .split 4 0x403174ba43baa1b4 1 11 (106910469005980) box19941_26_gram324 box19941_26_gram329
private theorem box19941_26_gram323_checked : box19941_26_gram323.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram321_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram323_run box19941_26_gram323_left_eq box19941_26_gram323_right_eq box19941_26_gram324_checked box19941_26_gram329_checked

def box19941_26_gram321 : Tree 12 := .split 1 0xb731 4 11 (50318914074800) box19941_26_gram322 box19941_26_gram323
private theorem box19941_26_gram321_checked : box19941_26_gram321.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram320_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram321_run box19941_26_gram321_left_eq box19941_26_gram321_right_eq box19941_26_gram322_checked box19941_26_gram323_checked

private def box19941_26_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram320_right.bind (run row19941Orientation.signs 13 0x21303210a1b521b5a5b3b253a5322130321021b5a2b3a2b5b253))).map Grid.toRows)
private def box19941_26_gram330_run0 : Option (Grid 12) := box19941_26_gram330_run0Rows.map Grid.ofRows
private theorem box19941_26_gram330_run0_eq : (box19941_26_gram320_right.bind (run row19941Orientation.signs 13 0x21303210a1b521b5a5b3b253a5322130321021b5a2b3a2b5b253)) = box19941_26_gram330_run0 := by decide +kernel

private theorem box19941_26_gram330_run : box19941_26_gram320_right.bind (run row19941Orientation.signs 13 0x21303210a1b521b5a5b3b253a5322130321021b5a2b3a2b5b253) = box19941_26_gram330_run0 :=
  box19941_26_gram330_run0_eq

private def box19941_26_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram330_run0 0 0 4 11 (50318914074800) false).map Grid.toRows)
private def box19941_26_gram330_left : Option (Grid 12) := box19941_26_gram330_leftRows.map Grid.ofRows
private theorem box19941_26_gram330_left_eq : splitChild? row19941Orientation.signs box19941_26_gram330_run0 0 0 4 11 (50318914074800) false = box19941_26_gram330_left := by decide +kernel

private def box19941_26_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram330_run0 0 0 4 11 (50318914074800) true).map Grid.toRows)
private def box19941_26_gram330_right : Option (Grid 12) := box19941_26_gram330_rightRows.map Grid.ofRows
private theorem box19941_26_gram330_right_eq : splitChild? row19941Orientation.signs box19941_26_gram330_run0 0 0 4 11 (50318914074800) true = box19941_26_gram330_right := by decide +kernel

private def box19941_26_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram330_left.bind (run row19941Orientation.signs 10 0xa0434351a0515041a531403154ba43ba43b5a1b4))).map Grid.toRows)
private def box19941_26_gram331_run0 : Option (Grid 12) := box19941_26_gram331_run0Rows.map Grid.ofRows
private theorem box19941_26_gram331_run0_eq : (box19941_26_gram330_left.bind (run row19941Orientation.signs 10 0xa0434351a0515041a531403154ba43ba43b5a1b4)) = box19941_26_gram331_run0 := by decide +kernel

private theorem box19941_26_gram331_run : box19941_26_gram330_left.bind (run row19941Orientation.signs 10 0xa0434351a0515041a531403154ba43ba43b5a1b4) = box19941_26_gram331_run0 :=
  box19941_26_gram331_run0_eq

def box19941_26_gram331 : Tree 12 := .close 10 0xa0434351a0515041a531403154ba43ba43b5a1b4
private theorem box19941_26_gram331_checked : box19941_26_gram331.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram330_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram331_run (by decide +kernel)

private def box19941_26_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram330_right.bind (run row19941Orientation.signs 4 0x4351403143ba54b1))).map Grid.toRows)
private def box19941_26_gram332_run0 : Option (Grid 12) := box19941_26_gram332_run0Rows.map Grid.ofRows
private theorem box19941_26_gram332_run0_eq : (box19941_26_gram330_right.bind (run row19941Orientation.signs 4 0x4351403143ba54b1)) = box19941_26_gram332_run0 := by decide +kernel

private theorem box19941_26_gram332_run : box19941_26_gram330_right.bind (run row19941Orientation.signs 4 0x4351403143ba54b1) = box19941_26_gram332_run0 :=
  box19941_26_gram332_run0_eq

private def box19941_26_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram332_run0 0 0 1 11 (106910469005980) false).map Grid.toRows)
private def box19941_26_gram332_left : Option (Grid 12) := box19941_26_gram332_leftRows.map Grid.ofRows
private theorem box19941_26_gram332_left_eq : splitChild? row19941Orientation.signs box19941_26_gram332_run0 0 0 1 11 (106910469005980) false = box19941_26_gram332_left := by decide +kernel

private def box19941_26_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram332_run0 0 0 1 11 (106910469005980) true).map Grid.toRows)
private def box19941_26_gram332_right : Option (Grid 12) := box19941_26_gram332_rightRows.map Grid.ofRows
private theorem box19941_26_gram332_right_eq : splitChild? row19941Orientation.signs box19941_26_gram332_run0 0 0 1 11 (106910469005980) true = box19941_26_gram332_right := by decide +kernel

private def box19941_26_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram332_left.bind (run row19941Orientation.signs 32 0xb2a3a263b253a253a3625362a632b341a3416320321043b521b5a5b3a2b3b253a253536260526532a3415041403121306320321043ba21b5a5b4a1b4b25354b1b341))).map Grid.toRows)
private def box19941_26_gram333_run0 : Option (Grid 12) := box19941_26_gram333_run0Rows.map Grid.ofRows
private theorem box19941_26_gram333_run0_eq : (box19941_26_gram332_left.bind (run row19941Orientation.signs 32 0xb2a3a263b253a253a3625362a632b341a3416320321043b521b5a5b3a2b3b253a253536260526532a3415041403121306320321043ba21b5a5b4a1b4b25354b1b341)) = box19941_26_gram333_run0 := by decide +kernel

private def box19941_26_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram333_run0.bind (run row19941Orientation.signs 1 0xb2a3))).map Grid.toRows)
private def box19941_26_gram333_run32 : Option (Grid 12) := box19941_26_gram333_run32Rows.map Grid.ofRows
private theorem box19941_26_gram333_run32_eq : (box19941_26_gram333_run0.bind (run row19941Orientation.signs 1 0xb2a3)) = box19941_26_gram333_run32 := by decide +kernel

private theorem box19941_26_gram333_run : box19941_26_gram332_left.bind (run row19941Orientation.signs 33 0xb2a3a263b253a253a3625362a632b341a3416320321043b521b5a5b3a2b3b253a253536260526532a3415041403121306320321043ba21b5a5b4a1b4b25354b1b341) = box19941_26_gram333_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb2a3a263b253a253a3625362a632b341a3416320321043b521b5a5b3a2b3b253a253536260526532a3415041403121306320321043ba21b5a5b4a1b4b25354b1b341 box19941_26_gram333_run0_eq (box19941_26_gram333_run32_eq)

def box19941_26_gram333 : Tree 12 := .close 33 0xb2a3a263b253a253a3625362a632b341a3416320321043b521b5a5b3a2b3b253a253536260526532a3415041403121306320321043ba21b5a5b4a1b4b25354b1b341
private theorem box19941_26_gram333_checked : box19941_26_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram332_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram333_run (by decide +kernel)

private def box19941_26_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram332_right.bind (run row19941Orientation.signs 31 0xa36263b063b8a253b6326320b6a7a65360526532a34150414031b730632070b4b75474536052653243515341504140316320a1b4605254b150b1b051b041))).map Grid.toRows)
private def box19941_26_gram334_run0 : Option (Grid 12) := box19941_26_gram334_run0Rows.map Grid.ofRows
private theorem box19941_26_gram334_run0_eq : (box19941_26_gram332_right.bind (run row19941Orientation.signs 31 0xa36263b063b8a253b6326320b6a7a65360526532a34150414031b730632070b4b75474536052653243515341504140316320a1b4605254b150b1b051b041)) = box19941_26_gram334_run0 := by decide +kernel

private theorem box19941_26_gram334_run : box19941_26_gram332_right.bind (run row19941Orientation.signs 31 0xa36263b063b8a253b6326320b6a7a65360526532a34150414031b730632070b4b75474536052653243515341504140316320a1b4605254b150b1b051b041) = box19941_26_gram334_run0 :=
  box19941_26_gram334_run0_eq

def box19941_26_gram334 : Tree 12 := .close 31 0xa36263b063b8a253b6326320b6a7a65360526532a34150414031b730632070b4b75474536052653243515341504140316320a1b4605254b150b1b051b041
private theorem box19941_26_gram334_checked : box19941_26_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram332_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram334_run (by decide +kernel)

def box19941_26_gram332 : Tree 12 := .split 4 0x4351403143ba54b1 1 11 (106910469005980) box19941_26_gram333 box19941_26_gram334
private theorem box19941_26_gram332_checked : box19941_26_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram330_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram332_run box19941_26_gram332_left_eq box19941_26_gram332_right_eq box19941_26_gram333_checked box19941_26_gram334_checked

def box19941_26_gram330 : Tree 12 := .split 13 0x21303210a1b521b5a5b3b253a5322130321021b5a2b3a2b5b253 4 11 (50318914074800) box19941_26_gram331 box19941_26_gram332
private theorem box19941_26_gram330_checked : box19941_26_gram330.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram320_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram330_run box19941_26_gram330_left_eq box19941_26_gram330_right_eq box19941_26_gram331_checked box19941_26_gram332_checked

def box19941_26_gram320 : Tree 12 := .split 7 0xa34143517541a1b454b1b251b051 3 11 (-95592158019745) box19941_26_gram321 box19941_26_gram330
theorem box19941_26_gram320_checked : box19941_26_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram270_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram320_run box19941_26_gram320_left_eq box19941_26_gram320_right_eq box19941_26_gram321_checked box19941_26_gram330_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

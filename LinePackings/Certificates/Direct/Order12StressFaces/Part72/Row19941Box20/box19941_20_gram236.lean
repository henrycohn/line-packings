module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_20_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram216_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051))).map Grid.toRows)
private def box19941_20_gram236_run0 : Option (Grid 12) := box19941_20_gram236_run0Rows.map Grid.ofRows
private theorem box19941_20_gram236_run0_eq : (box19941_20_gram216_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051)) = box19941_20_gram236_run0 := by decide +kernel

private theorem box19941_20_gram236_run : box19941_20_gram216_right.bind (run row19941Orientation.signs 7 0xa3414351a5b4a1b454b1b251b051) = box19941_20_gram236_run0 :=
  box19941_20_gram236_run0_eq

private def box19941_20_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram236_run0 0 0 3 11 (-93128684350647) false).map Grid.toRows)
private def box19941_20_gram236_left : Option (Grid 12) := box19941_20_gram236_leftRows.map Grid.ofRows
private theorem box19941_20_gram236_left_eq : splitChild? row19941Orientation.signs box19941_20_gram236_run0 0 0 3 11 (-93128684350647) false = box19941_20_gram236_left := by decide +kernel

private def box19941_20_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram236_run0 0 0 3 11 (-93128684350647) true).map Grid.toRows)
private def box19941_20_gram236_right : Option (Grid 12) := box19941_20_gram236_rightRows.map Grid.ofRows
private theorem box19941_20_gram236_right_eq : splitChild? row19941Orientation.signs box19941_20_gram236_run0 0 0 3 11 (-93128684350647) true = box19941_20_gram236_right := by decide +kernel

private def box19941_20_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram236_left.bind (run row19941Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box19941_20_gram237_run0 : Option (Grid 12) := box19941_20_gram237_run0Rows.map Grid.ofRows
private theorem box19941_20_gram237_run0_eq : (box19941_20_gram236_left.bind (run row19941Orientation.signs 1 0x81b3)) = box19941_20_gram237_run0 := by decide +kernel

private theorem box19941_20_gram237_run : box19941_20_gram236_left.bind (run row19941Orientation.signs 1 0x81b3) = box19941_20_gram237_run0 :=
  box19941_20_gram237_run0_eq

private def box19941_20_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram237_run0 0 0 4 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram237_left : Option (Grid 12) := box19941_20_gram237_leftRows.map Grid.ofRows
private theorem box19941_20_gram237_left_eq : splitChild? row19941Orientation.signs box19941_20_gram237_run0 0 0 4 11 (47313374026382) false = box19941_20_gram237_left := by decide +kernel

private def box19941_20_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram237_run0 0 0 4 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram237_right : Option (Grid 12) := box19941_20_gram237_rightRows.map Grid.ofRows
private theorem box19941_20_gram237_right_eq : splitChild? row19941Orientation.signs box19941_20_gram237_run0 0 0 4 11 (47313374026382) true = box19941_20_gram237_right := by decide +kernel

private def box19941_20_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram237_left.bind (run row19941Orientation.signs 32 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1b671b041a031403184b0a630a1306320612043baa8b3a0b3b7a387a3a04360526532a341b041a041504140316320a2436052435150414231403143baa1b454b1))).map Grid.toRows)
private def box19941_20_gram238_run0 : Option (Grid 12) := box19941_20_gram238_run0Rows.map Grid.ofRows
private theorem box19941_20_gram238_run0_eq : (box19941_20_gram237_left.bind (run row19941Orientation.signs 32 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1b671b041a031403184b0a630a1306320612043baa8b3a0b3b7a387a3a04360526532a341b041a041504140316320a2436052435150414231403143baa1b454b1)) = box19941_20_gram238_run0 := by decide +kernel

private def box19941_20_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram238_run0.bind (run row19941Orientation.signs 32 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1))).map Grid.toRows)
private def box19941_20_gram238_run32 : Option (Grid 12) := box19941_20_gram238_run32Rows.map Grid.ofRows
private theorem box19941_20_gram238_run32_eq : (box19941_20_gram238_run0.bind (run row19941Orientation.signs 32 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1)) = box19941_20_gram238_run32 := by decide +kernel

private def box19941_20_gram238_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram238_run32.bind (run row19941Orientation.signs 32 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b680))).map Grid.toRows)
private def box19941_20_gram238_run64 : Option (Grid 12) := box19941_20_gram238_run64Rows.map Grid.ofRows
private theorem box19941_20_gram238_run64_eq : (box19941_20_gram238_run32.bind (run row19941Orientation.signs 32 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b680)) = box19941_20_gram238_run64 := by decide +kernel

private def box19941_20_gram238_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram238_run64.bind (run row19941Orientation.signs 7 0x506260529781b051b68060b450b4))).map Grid.toRows)
private def box19941_20_gram238_run96 : Option (Grid 12) := box19941_20_gram238_run96Rows.map Grid.ofRows
private theorem box19941_20_gram238_run96_eq : (box19941_20_gram238_run64.bind (run row19941Orientation.signs 7 0x506260529781b051b68060b450b4)) = box19941_20_gram238_run96 := by decide +kernel

private theorem box19941_20_gram238_run : box19941_20_gram237_left.bind (run row19941Orientation.signs 103 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1b671b041a031403184b0a630a1306320612043baa8b3a0b3b7a387a3a04360526532a341b041a041504140316320a2436052435150414231403143baa1b454b1) = box19941_20_gram238_run96 :=
  run_from_eq row19941Orientation.signs 32 71 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1b671b041a031403184b0a630a1306320612043baa8b3a0b3b7a387a3a04360526532a341b041a041504140316320a2436052435150414231403143baa1b454b1 box19941_20_gram238_run0_eq (run_from_eq row19941Orientation.signs 32 39 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1 box19941_20_gram238_run32_eq (run_from_eq row19941Orientation.signs 32 7 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b680 box19941_20_gram238_run64_eq (box19941_20_gram238_run96_eq)))

private def box19941_20_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram238_run96 0 0 1 11 (104582511931712) false).map Grid.toRows)
private def box19941_20_gram238_left : Option (Grid 12) := box19941_20_gram238_leftRows.map Grid.ofRows
private theorem box19941_20_gram238_left_eq : splitChild? row19941Orientation.signs box19941_20_gram238_run96 0 0 1 11 (104582511931712) false = box19941_20_gram238_left := by decide +kernel

private def box19941_20_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram238_run96 0 0 1 11 (104582511931712) true).map Grid.toRows)
private def box19941_20_gram238_right : Option (Grid 12) := box19941_20_gram238_rightRows.map Grid.ofRows
private theorem box19941_20_gram238_right_eq : splitChild? row19941Orientation.signs box19941_20_gram238_run96 0 0 1 11 (104582511931712) true = box19941_20_gram238_right := by decide +kernel

private def box19941_20_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram238_left.bind (run row19941Orientation.signs 25 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a65395436052653254b150b140b19571b05164b063b0b630))).map Grid.toRows)
private def box19941_20_gram239_run0 : Option (Grid 12) := box19941_20_gram239_run0Rows.map Grid.ofRows
private theorem box19941_20_gram239_run0_eq : (box19941_20_gram238_left.bind (run row19941Orientation.signs 25 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a65395436052653254b150b140b19571b05164b063b0b630)) = box19941_20_gram239_run0 := by decide +kernel

private theorem box19941_20_gram239_run : box19941_20_gram238_left.bind (run row19941Orientation.signs 25 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a65395436052653254b150b140b19571b05164b063b0b630) = box19941_20_gram239_run0 :=
  box19941_20_gram239_run0_eq

def box19941_20_gram239 : Tree 12 := .close 25 0xb42121b0b240429621b5b26592659564b654b2a3b0a3a263a063a65395436052653254b150b140b19571b05164b063b0b630
private theorem box19941_20_gram239_checked : box19941_20_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram239_run (by decide +kernel)

private def box19941_20_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram238_right.bind (run row19941Orientation.signs 16 0x429664b542b592659564b6a3b2a3a2639543653254b19571b34164b063b0b630))).map Grid.toRows)
private def box19941_20_gram240_run0 : Option (Grid 12) := box19941_20_gram240_run0Rows.map Grid.ofRows
private theorem box19941_20_gram240_run0_eq : (box19941_20_gram238_right.bind (run row19941Orientation.signs 16 0x429664b542b592659564b6a3b2a3a2639543653254b19571b34164b063b0b630)) = box19941_20_gram240_run0 := by decide +kernel

private theorem box19941_20_gram240_run : box19941_20_gram238_right.bind (run row19941Orientation.signs 16 0x429664b542b592659564b6a3b2a3a2639543653254b19571b34164b063b0b630) = box19941_20_gram240_run0 :=
  box19941_20_gram240_run0_eq

def box19941_20_gram240 : Tree 12 := .close 16 0x429664b542b592659564b6a3b2a3a2639543653254b19571b34164b063b0b630
private theorem box19941_20_gram240_checked : box19941_20_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram240_run (by decide +kernel)

def box19941_20_gram238 : Tree 12 := .split 103 0x506260529781b051b68060b450b48694b054b0a35062a03184b064b0b680a13060b4a0b3b0a380a3b051a031b680a1308694a0b350626052b05184b064b0b68060b450b48694b054506264b0b68060b4869464b0b680b6a7869480a3a03184b064b0b680a630a130b6a760b4869480a3a653a25360529541a03184b064b0a130b6a750b49184a5b380a36532a5b1b671b041a031403184b0a630a1306320612043baa8b3a0b3b7a387a3a04360526532a341b041a041504140316320a2436052435150414231403143baa1b454b1 1 11 (104582511931712) box19941_20_gram239 box19941_20_gram240
private theorem box19941_20_gram238_checked : box19941_20_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram237_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram238_run box19941_20_gram238_left_eq box19941_20_gram238_right_eq box19941_20_gram239_checked box19941_20_gram240_checked

private def box19941_20_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram237_right.bind (run row19941Orientation.signs 4 0xa251403143baa5b4))).map Grid.toRows)
private def box19941_20_gram241_run0 : Option (Grid 12) := box19941_20_gram241_run0Rows.map Grid.ofRows
private theorem box19941_20_gram241_run0_eq : (box19941_20_gram237_right.bind (run row19941Orientation.signs 4 0xa251403143baa5b4)) = box19941_20_gram241_run0 := by decide +kernel

private theorem box19941_20_gram241_run : box19941_20_gram237_right.bind (run row19941Orientation.signs 4 0xa251403143baa5b4) = box19941_20_gram241_run0 :=
  box19941_20_gram241_run0_eq

private def box19941_20_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram241_run0 0 0 1 11 (104582511931712) false).map Grid.toRows)
private def box19941_20_gram241_left : Option (Grid 12) := box19941_20_gram241_leftRows.map Grid.ofRows
private theorem box19941_20_gram241_left_eq : splitChild? row19941Orientation.signs box19941_20_gram241_run0 0 0 1 11 (104582511931712) false = box19941_20_gram241_left := by decide +kernel

private def box19941_20_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram241_run0 0 0 1 11 (104582511931712) true).map Grid.toRows)
private def box19941_20_gram241_right : Option (Grid 12) := box19941_20_gram241_rightRows.map Grid.ofRows
private theorem box19941_20_gram241_right_eq : splitChild? row19941Orientation.signs box19941_20_gram241_run0 0 0 1 11 (104582511931712) true = box19941_20_gram241_right := by decide +kernel

private def box19941_20_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram241_left.bind (run row19941Orientation.signs 11 0x70b4b07370b44351a05174baa1b454b1b251b051b731))).map Grid.toRows)
private def box19941_20_gram242_run0 : Option (Grid 12) := box19941_20_gram242_run0Rows.map Grid.ofRows
private theorem box19941_20_gram242_run0_eq : (box19941_20_gram241_left.bind (run row19941Orientation.signs 11 0x70b4b07370b44351a05174baa1b454b1b251b051b731)) = box19941_20_gram242_run0 := by decide +kernel

private theorem box19941_20_gram242_run : box19941_20_gram241_left.bind (run row19941Orientation.signs 11 0x70b4b07370b44351a05174baa1b454b1b251b051b731) = box19941_20_gram242_run0 :=
  box19941_20_gram242_run0_eq

private def box19941_20_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram242_run0 0 0 3 11 (-104582511931713) false).map Grid.toRows)
private def box19941_20_gram242_left : Option (Grid 12) := box19941_20_gram242_leftRows.map Grid.ofRows
private theorem box19941_20_gram242_left_eq : splitChild? row19941Orientation.signs box19941_20_gram242_run0 0 0 3 11 (-104582511931713) false = box19941_20_gram242_left := by decide +kernel

private def box19941_20_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram242_run0 0 0 3 11 (-104582511931713) true).map Grid.toRows)
private def box19941_20_gram242_right : Option (Grid 12) := box19941_20_gram242_rightRows.map Grid.ofRows
private theorem box19941_20_gram242_right_eq : splitChild? row19941Orientation.signs box19941_20_gram242_run0 0 0 3 11 (-104582511931713) true = box19941_20_gram242_right := by decide +kernel

private def box19941_20_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram242_left.bind (run row19941Orientation.signs 32 0xb6a78694b67164b06180a630b6a760b48694b67164b06180a630b6a760b4869464b0a630b6a760b4b671904164b0a63063206120b6a790769184a6536052653250b1978184b0632091848173b0738073605250b1403184b074ba43ba87b381b3a0b370b3b253b731))).map Grid.toRows)
private def box19941_20_gram243_run0 : Option (Grid 12) := box19941_20_gram243_run0Rows.map Grid.ofRows
private theorem box19941_20_gram243_run0_eq : (box19941_20_gram242_left.bind (run row19941Orientation.signs 32 0xb6a78694b67164b06180a630b6a760b48694b67164b06180a630b6a760b4869464b0a630b6a760b4b671904164b0a63063206120b6a790769184a6536052653250b1978184b0632091848173b0738073605250b1403184b074ba43ba87b381b3a0b370b3b253b731)) = box19941_20_gram243_run0 := by decide +kernel

private def box19941_20_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram243_run0.bind (run row19941Orientation.signs 20 0xb6a78694b67164b06180a630b6a760b48694b67164b06180a630b6a760b4869464b0a630b6a760b4))).map Grid.toRows)
private def box19941_20_gram243_run32 : Option (Grid 12) := box19941_20_gram243_run32Rows.map Grid.ofRows
private theorem box19941_20_gram243_run32_eq : (box19941_20_gram243_run0.bind (run row19941Orientation.signs 20 0xb6a78694b67164b06180a630b6a760b48694b67164b06180a630b6a760b4869464b0a630b6a760b4)) = box19941_20_gram243_run32 := by decide +kernel

private theorem box19941_20_gram243_run : box19941_20_gram242_left.bind (run row19941Orientation.signs 52 0xb6a78694b67164b06180a630b6a760b48694b67164b06180a630b6a760b4869464b0a630b6a760b4b671904164b0a63063206120b6a790769184a6536052653250b1978184b0632091848173b0738073605250b1403184b074ba43ba87b381b3a0b370b3b253b731) = box19941_20_gram243_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0xb6a78694b67164b06180a630b6a760b48694b67164b06180a630b6a760b4869464b0a630b6a760b4b671904164b0a63063206120b6a790769184a6536052653250b1978184b0632091848173b0738073605250b1403184b074ba43ba87b381b3a0b370b3b253b731 box19941_20_gram243_run0_eq (box19941_20_gram243_run32_eq)

private def box19941_20_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram243_run32 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram243_left : Option (Grid 12) := box19941_20_gram243_leftRows.map Grid.ofRows
private theorem box19941_20_gram243_left_eq : splitChild? row19941Orientation.signs box19941_20_gram243_run32 0 0 4 11 (58767201607448) false = box19941_20_gram243_left := by decide +kernel

private def box19941_20_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram243_run32 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram243_right : Option (Grid 12) := box19941_20_gram243_rightRows.map Grid.ofRows
private theorem box19941_20_gram243_right_eq : splitChild? row19941Orientation.signs box19941_20_gram243_run32 0 0 4 11 (58767201607448) true = box19941_20_gram243_right := by decide +kernel

private def box19941_20_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram243_left.bind (run row19941Orientation.signs 32 0x908480a3a063a653906260526532a3415041403184b063b092b08490b98043bab6a76375a0b460b49084a8b3a653b25390626052b6326532927197614351a341534190415041403164b0618043ba6375a5b475b4a1b461b460b486949184b654653254b143b1b67184b064b06180))).map Grid.toRows)
private def box19941_20_gram244_run0 : Option (Grid 12) := box19941_20_gram244_run0Rows.map Grid.ofRows
private theorem box19941_20_gram244_run0_eq : (box19941_20_gram243_left.bind (run row19941Orientation.signs 32 0x908480a3a063a653906260526532a3415041403184b063b092b08490b98043bab6a76375a0b460b49084a8b3a653b25390626052b6326532927197614351a341534190415041403164b0618043ba6375a5b475b4a1b461b460b486949184b654653254b143b1b67184b064b06180)) = box19941_20_gram244_run0 := by decide +kernel

private def box19941_20_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram244_run0.bind (run row19941Orientation.signs 23 0x908480a3a063a653906260526532a3415041403184b063b092b08490b98043bab6a76375a0b460b49084a8b3a653))).map Grid.toRows)
private def box19941_20_gram244_run32 : Option (Grid 12) := box19941_20_gram244_run32Rows.map Grid.ofRows
private theorem box19941_20_gram244_run32_eq : (box19941_20_gram244_run0.bind (run row19941Orientation.signs 23 0x908480a3a063a653906260526532a3415041403184b063b092b08490b98043bab6a76375a0b460b49084a8b3a653)) = box19941_20_gram244_run32 := by decide +kernel

private theorem box19941_20_gram244_run : box19941_20_gram243_left.bind (run row19941Orientation.signs 55 0x908480a3a063a653906260526532a3415041403184b063b092b08490b98043bab6a76375a0b460b49084a8b3a653b25390626052b6326532927197614351a341534190415041403164b0618043ba6375a5b475b4a1b461b460b486949184b654653254b143b1b67184b064b06180) = box19941_20_gram244_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x908480a3a063a653906260526532a3415041403184b063b092b08490b98043bab6a76375a0b460b49084a8b3a653b25390626052b6326532927197614351a341534190415041403164b0618043ba6375a5b475b4a1b461b460b486949184b654653254b143b1b67184b064b06180 box19941_20_gram244_run0_eq (box19941_20_gram244_run32_eq)

def box19941_20_gram244 : Tree 12 := .close 55 0x908480a3a063a653906260526532a3415041403184b063b092b08490b98043bab6a76375a0b460b49084a8b3a653b25390626052b6326532927197614351a341534190415041403164b0618043ba6375a5b475b4a1b461b460b486949184b654653254b143b1b67184b064b06180
private theorem box19941_20_gram244_checked : box19941_20_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram243_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram244_run (by decide +kernel)

private def box19941_20_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram243_right.bind (run row19941Orientation.signs 32 0x8094906292b184b0b98060b49174b6549062653292b190b1b67190414031b980618074ba43ba71ba637575b4a1b460b4869491849062653254b192b184b0b980b940))).map Grid.toRows)
private def box19941_20_gram245_run0 : Option (Grid 12) := box19941_20_gram245_run0Rows.map Grid.ofRows
private theorem box19941_20_gram245_run0_eq : (box19941_20_gram243_right.bind (run row19941Orientation.signs 32 0x8094906292b184b0b98060b49174b6549062653292b190b1b67190414031b980618074ba43ba71ba637575b4a1b460b4869491849062653254b192b184b0b980b940)) = box19941_20_gram245_run0 := by decide +kernel

private def box19941_20_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram245_run0.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_20_gram245_run32 : Option (Grid 12) := box19941_20_gram245_run32Rows.map Grid.ofRows
private theorem box19941_20_gram245_run32_eq : (box19941_20_gram245_run0.bind (run row19941Orientation.signs 1 0x8094)) = box19941_20_gram245_run32 := by decide +kernel

private theorem box19941_20_gram245_run : box19941_20_gram243_right.bind (run row19941Orientation.signs 33 0x8094906292b184b0b98060b49174b6549062653292b190b1b67190414031b980618074ba43ba71ba637575b4a1b460b4869491849062653254b192b184b0b980b940) = box19941_20_gram245_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x8094906292b184b0b98060b49174b6549062653292b190b1b67190414031b980618074ba43ba71ba637575b4a1b460b4869491849062653254b192b184b0b980b940 box19941_20_gram245_run0_eq (box19941_20_gram245_run32_eq)

def box19941_20_gram245 : Tree 12 := .close 33 0x8094906292b184b0b98060b49174b6549062653292b190b1b67190414031b980618074ba43ba71ba637575b4a1b460b4869491849062653254b192b184b0b980b940
private theorem box19941_20_gram245_checked : box19941_20_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram245_run (by decide +kernel)

def box19941_20_gram243 : Tree 12 := .split 52 0xb6a78694b67164b06180a630b6a760b48694b67164b06180a630b6a760b4869464b0a630b6a760b4b671904164b0a63063206120b6a790769184a6536052653250b1978184b0632091848173b0738073605250b1403184b074ba43ba87b381b3a0b370b3b253b731 4 11 (58767201607448) box19941_20_gram244 box19941_20_gram245
private theorem box19941_20_gram243_checked : box19941_20_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram243_run box19941_20_gram243_left_eq box19941_20_gram243_right_eq box19941_20_gram244_checked box19941_20_gram245_checked

private def box19941_20_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram242_right.bind (run row19941Orientation.signs 32 0xa362a632a35163b03210b6a7a5b3a2b35362b632b671b0515031b730a630213063206120321021b5b253536260526532603250b121306320321021b5a0b370b3b073b253b730))).map Grid.toRows)
private def box19941_20_gram246_run0 : Option (Grid 12) := box19941_20_gram246_run0Rows.map Grid.ofRows
private theorem box19941_20_gram246_run0_eq : (box19941_20_gram242_right.bind (run row19941Orientation.signs 32 0xa362a632a35163b03210b6a7a5b3a2b35362b632b671b0515031b730a630213063206120321021b5b253536260526532603250b121306320321021b5a0b370b3b073b253b730)) = box19941_20_gram246_run0 := by decide +kernel

private def box19941_20_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram246_run0.bind (run row19941Orientation.signs 3 0xa362a632a351))).map Grid.toRows)
private def box19941_20_gram246_run32 : Option (Grid 12) := box19941_20_gram246_run32Rows.map Grid.ofRows
private theorem box19941_20_gram246_run32_eq : (box19941_20_gram246_run0.bind (run row19941Orientation.signs 3 0xa362a632a351)) = box19941_20_gram246_run32 := by decide +kernel

private theorem box19941_20_gram246_run : box19941_20_gram242_right.bind (run row19941Orientation.signs 35 0xa362a632a35163b03210b6a7a5b3a2b35362b632b671b0515031b730a630213063206120321021b5b253536260526532603250b121306320321021b5a0b370b3b073b253b730) = box19941_20_gram246_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xa362a632a35163b03210b6a7a5b3a2b35362b632b671b0515031b730a630213063206120321021b5b253536260526532603250b121306320321021b5a0b370b3b073b253b730 box19941_20_gram246_run0_eq (box19941_20_gram246_run32_eq)

def box19941_20_gram246 : Tree 12 := .close 35 0xa362a632a35163b03210b6a7a5b3a2b35362b632b671b0515031b730a630213063206120321021b5b253536260526532603250b121306320321021b5a0b370b3b073b253b730
private theorem box19941_20_gram246_checked : box19941_20_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram242_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram246_run (by decide +kernel)

def box19941_20_gram242 : Tree 12 := .split 11 0x70b4b07370b44351a05174baa1b454b1b251b051b731 3 11 (-104582511931713) box19941_20_gram243 box19941_20_gram246
private theorem box19941_20_gram242_checked : box19941_20_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram241_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram242_run box19941_20_gram242_left_eq box19941_20_gram242_right_eq box19941_20_gram243_checked box19941_20_gram246_checked

private def box19941_20_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram241_right.bind (run row19941Orientation.signs 17 0xb6a7a653605265326571a341504163206120a5b4605254b143b150b1b051b041b731))).map Grid.toRows)
private def box19941_20_gram247_run0 : Option (Grid 12) := box19941_20_gram247_run0Rows.map Grid.ofRows
private theorem box19941_20_gram247_run0_eq : (box19941_20_gram241_right.bind (run row19941Orientation.signs 17 0xb6a7a653605265326571a341504163206120a5b4605254b143b150b1b051b041b731)) = box19941_20_gram247_run0 := by decide +kernel

private theorem box19941_20_gram247_run : box19941_20_gram241_right.bind (run row19941Orientation.signs 17 0xb6a7a653605265326571a341504163206120a5b4605254b143b150b1b051b041b731) = box19941_20_gram247_run0 :=
  box19941_20_gram247_run0_eq

private def box19941_20_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram247_run0 0 0 4 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram247_left : Option (Grid 12) := box19941_20_gram247_leftRows.map Grid.ofRows
private theorem box19941_20_gram247_left_eq : splitChild? row19941Orientation.signs box19941_20_gram247_run0 0 0 4 11 (58767201607448) false = box19941_20_gram247_left := by decide +kernel

private def box19941_20_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram247_run0 0 0 4 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram247_right : Option (Grid 12) := box19941_20_gram247_rightRows.map Grid.ofRows
private theorem box19941_20_gram247_right_eq : splitChild? row19941Orientation.signs box19941_20_gram247_run0 0 0 4 11 (58767201607448) true = box19941_20_gram247_right := by decide +kernel

private def box19941_20_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram247_left.bind (run row19941Orientation.signs 32 0xa362a34163b0b630b62063203210b6a760b4a653b253a253215360526532b6714351b341a3415341b0415041a531403164b0632043baa5b4a1b454b143b1b341))).map Grid.toRows)
private def box19941_20_gram248_run0 : Option (Grid 12) := box19941_20_gram248_run0Rows.map Grid.ofRows
private theorem box19941_20_gram248_run0_eq : (box19941_20_gram247_left.bind (run row19941Orientation.signs 32 0xa362a34163b0b630b62063203210b6a760b4a653b253a253215360526532b6714351b341a3415341b0415041a531403164b0632043baa5b4a1b454b143b1b341)) = box19941_20_gram248_run0 := by decide +kernel

private theorem box19941_20_gram248_run : box19941_20_gram247_left.bind (run row19941Orientation.signs 32 0xa362a34163b0b630b62063203210b6a760b4a653b253a253215360526532b6714351b341a3415341b0415041a531403164b0632043baa5b4a1b454b143b1b341) = box19941_20_gram248_run0 :=
  box19941_20_gram248_run0_eq

def box19941_20_gram248 : Tree 12 := .close 32 0xa362a34163b0b630b62063203210b6a760b4a653b253a253215360526532b6714351b341a3415341b0415041a531403164b0632043baa5b4a1b454b143b1b341
private theorem box19941_20_gram248_checked : box19941_20_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram247_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram248_run (by decide +kernel)

private def box19941_20_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram247_right.bind (run row19941Orientation.signs 32 0xa36263b0b6303210b6a7a675637560b4a2536532b671b341a341534164b0a630213063206120321043ba75b4a0b460b421536052b6714351a051b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_20_gram249_run0 : Option (Grid 12) := box19941_20_gram249_run0Rows.map Grid.ofRows
private theorem box19941_20_gram249_run0_eq : (box19941_20_gram247_right.bind (run row19941Orientation.signs 32 0xa36263b0b6303210b6a7a675637560b4a2536532b671b341a341534164b0a630213063206120321043ba75b4a0b460b421536052b6714351a051b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341)) = box19941_20_gram249_run0 := by decide +kernel

private def box19941_20_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram249_run0.bind (run row19941Orientation.signs 11 0xa36263b0b6303210b6a7a675637560b4a2536532b671))).map Grid.toRows)
private def box19941_20_gram249_run32 : Option (Grid 12) := box19941_20_gram249_run32Rows.map Grid.ofRows
private theorem box19941_20_gram249_run32_eq : (box19941_20_gram249_run0.bind (run row19941Orientation.signs 11 0xa36263b0b6303210b6a7a675637560b4a2536532b671)) = box19941_20_gram249_run32 := by decide +kernel

private theorem box19941_20_gram249_run : box19941_20_gram247_right.bind (run row19941Orientation.signs 43 0xa36263b0b6303210b6a7a675637560b4a2536532b671b341a341534164b0a630213063206120321043ba75b4a0b460b421536052b6714351a051b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341) = box19941_20_gram249_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0xa36263b0b6303210b6a7a675637560b4a2536532b671b341a341534164b0a630213063206120321043ba75b4a0b460b421536052b6714351a051b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341 box19941_20_gram249_run0_eq (box19941_20_gram249_run32_eq)

def box19941_20_gram249 : Tree 12 := .close 43 0xa36263b0b6303210b6a7a675637560b4a2536532b671b341a341534164b0a630213063206120321043ba75b4a0b460b421536052b6714351a051b341a3415341b0415041403164b0612074ba43baa5b4a1b454b1b341
private theorem box19941_20_gram249_checked : box19941_20_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram247_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram249_run (by decide +kernel)

def box19941_20_gram247 : Tree 12 := .split 17 0xb6a7a653605265326571a341504163206120a5b4605254b143b150b1b051b041b731 4 11 (58767201607448) box19941_20_gram248 box19941_20_gram249
private theorem box19941_20_gram247_checked : box19941_20_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram241_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram247_run box19941_20_gram247_left_eq box19941_20_gram247_right_eq box19941_20_gram248_checked box19941_20_gram249_checked

def box19941_20_gram241 : Tree 12 := .split 4 0xa251403143baa5b4 1 11 (104582511931712) box19941_20_gram242 box19941_20_gram247
private theorem box19941_20_gram241_checked : box19941_20_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram237_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram241_run box19941_20_gram241_left_eq box19941_20_gram241_right_eq box19941_20_gram242_checked box19941_20_gram247_checked

def box19941_20_gram237 : Tree 12 := .split 1 0x81b3 4 11 (47313374026382) box19941_20_gram238 box19941_20_gram241
private theorem box19941_20_gram237_checked : box19941_20_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram236_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram237_run box19941_20_gram237_left_eq box19941_20_gram237_right_eq box19941_20_gram238_checked box19941_20_gram241_checked

private def box19941_20_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram236_right.bind (run row19941Orientation.signs 32 0x60a3a073a063706363a260a2a362a0626052a6326032a05150315021213063203210a276a1b521b5a5b3a2b372b3a653b253725353626052a53265327531502121306320321021b5a2b3b2535362605265325021213063203210a2b521b5b253))).map Grid.toRows)
private def box19941_20_gram250_run0 : Option (Grid 12) := box19941_20_gram250_run0Rows.map Grid.ofRows
private theorem box19941_20_gram250_run0_eq : (box19941_20_gram236_right.bind (run row19941Orientation.signs 32 0x60a3a073a063706363a260a2a362a0626052a6326032a05150315021213063203210a276a1b521b5a5b3a2b372b3a653b253725353626052a53265327531502121306320321021b5a2b3b2535362605265325021213063203210a2b521b5b253)) = box19941_20_gram250_run0 := by decide +kernel

private def box19941_20_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram250_run0.bind (run row19941Orientation.signs 16 0x60a3a073a063706363a260a2a362a0626052a6326032a0515031502121306320))).map Grid.toRows)
private def box19941_20_gram250_run32 : Option (Grid 12) := box19941_20_gram250_run32Rows.map Grid.ofRows
private theorem box19941_20_gram250_run32_eq : (box19941_20_gram250_run0.bind (run row19941Orientation.signs 16 0x60a3a073a063706363a260a2a362a0626052a6326032a0515031502121306320)) = box19941_20_gram250_run32 := by decide +kernel

private theorem box19941_20_gram250_run : box19941_20_gram236_right.bind (run row19941Orientation.signs 48 0x60a3a073a063706363a260a2a362a0626052a6326032a05150315021213063203210a276a1b521b5a5b3a2b372b3a653b253725353626052a53265327531502121306320321021b5a2b3b2535362605265325021213063203210a2b521b5b253) = box19941_20_gram250_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x60a3a073a063706363a260a2a362a0626052a6326032a05150315021213063203210a276a1b521b5a5b3a2b372b3a653b253725353626052a53265327531502121306320321021b5a2b3b2535362605265325021213063203210a2b521b5b253 box19941_20_gram250_run0_eq (box19941_20_gram250_run32_eq)

def box19941_20_gram250 : Tree 12 := .close 48 0x60a3a073a063706363a260a2a362a0626052a6326032a05150315021213063203210a276a1b521b5a5b3a2b372b3a653b253725353626052a53265327531502121306320321021b5a2b3b2535362605265325021213063203210a2b521b5b253
private theorem box19941_20_gram250_checked : box19941_20_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram236_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram250_run (by decide +kernel)

def box19941_20_gram236 : Tree 12 := .split 7 0xa3414351a5b4a1b454b1b251b051 3 11 (-93128684350647) box19941_20_gram237 box19941_20_gram250
theorem box19941_20_gram236_checked : box19941_20_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram236_run box19941_20_gram236_left_eq box19941_20_gram236_right_eq box19941_20_gram237_checked box19941_20_gram250_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

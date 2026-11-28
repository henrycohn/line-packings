module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram248_right.bind (run row19941Orientation.signs 7 0xa3414351a2b5a1b454b1b251b051))).map Grid.toRows)
private def box19941_27_gram306_run0 : Option (Grid 12) := box19941_27_gram306_run0Rows.map Grid.ofRows
private theorem box19941_27_gram306_run0_eq : (box19941_27_gram248_right.bind (run row19941Orientation.signs 7 0xa3414351a2b5a1b454b1b251b051)) = box19941_27_gram306_run0 := by decide +kernel

private theorem box19941_27_gram306_run : box19941_27_gram248_right.bind (run row19941Orientation.signs 7 0xa3414351a2b5a1b454b1b251b051) = box19941_27_gram306_run0 :=
  box19941_27_gram306_run0_eq

private def box19941_27_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram306_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram306_left : Option (Grid 12) := box19941_27_gram306_leftRows.map Grid.ofRows
private theorem box19941_27_gram306_left_eq : splitChild? row19941Orientation.signs box19941_27_gram306_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram306_left := by decide +kernel

private def box19941_27_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram306_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram306_right : Option (Grid 12) := box19941_27_gram306_rightRows.map Grid.ofRows
private theorem box19941_27_gram306_right_eq : splitChild? row19941Orientation.signs box19941_27_gram306_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram306_right := by decide +kernel

private theorem box19941_27_gram307_run : box19941_27_gram306_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram306_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram306_left

private def box19941_27_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram306_left 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram307_left : Option (Grid 12) := box19941_27_gram307_leftRows.map Grid.ofRows
private theorem box19941_27_gram307_left_eq : splitChild? row19941Orientation.signs box19941_27_gram306_left 0 0 4 11 (50821322375375) false = box19941_27_gram307_left := by decide +kernel

private def box19941_27_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram306_left 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram307_right : Option (Grid 12) := box19941_27_gram307_rightRows.map Grid.ofRows
private theorem box19941_27_gram307_right_eq : splitChild? row19941Orientation.signs box19941_27_gram306_left 0 0 4 11 (50821322375375) true = box19941_27_gram307_right := by decide +kernel

private def box19941_27_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram307_left.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b341534150415431a031403184b0a130213065206320321043ba63a770b4a8b3a0b387a374a32153a0436052a051b341a3415341b0415041a5315431403143baa1b454b143b1))).map Grid.toRows)
private def box19941_27_gram308_run0 : Option (Grid 12) := box19941_27_gram308_run0Rows.map Grid.ofRows
private theorem box19941_27_gram308_run0_eq : (box19941_27_gram307_left.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b341534150415431a031403184b0a130213065206320321043ba63a770b4a8b3a0b387a374a32153a0436052a051b341a3415341b0415041a5315431403143baa1b454b143b1)) = box19941_27_gram308_run0 := by decide +kernel

private def box19941_27_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram308_run0.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b34153415041))).map Grid.toRows)
private def box19941_27_gram308_run32 : Option (Grid 12) := box19941_27_gram308_run32Rows.map Grid.ofRows
private theorem box19941_27_gram308_run32_eq : (box19941_27_gram308_run0.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b34153415041)) = box19941_27_gram308_run32 := by decide +kernel

private def box19941_27_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram308_run32.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b3415341))).map Grid.toRows)
private def box19941_27_gram308_run64 : Option (Grid 12) := box19941_27_gram308_run64Rows.map Grid.ofRows
private theorem box19941_27_gram308_run64_eq : (box19941_27_gram308_run32.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b3415341)) = box19941_27_gram308_run64 := by decide +kernel

private def box19941_27_gram308_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram308_run64.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031))).map Grid.toRows)
private def box19941_27_gram308_run96 : Option (Grid 12) := box19941_27_gram308_run96Rows.map Grid.ofRows
private theorem box19941_27_gram308_run96_eq : (box19941_27_gram308_run64.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031)) = box19941_27_gram308_run96 := by decide +kernel

private def box19941_27_gram308_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram308_run96.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180))).map Grid.toRows)
private def box19941_27_gram308_run128 : Option (Grid 12) := box19941_27_gram308_run128Rows.map Grid.ofRows
private theorem box19941_27_gram308_run128_eq : (box19941_27_gram308_run96.bind (run row19941Orientation.signs 32 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180)) = box19941_27_gram308_run128 := by decide +kernel

private def box19941_27_gram308_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram308_run128.bind (run row19941Orientation.signs 9 0x908480a3a06390626052653284b063b092a0))).map Grid.toRows)
private def box19941_27_gram308_run160 : Option (Grid 12) := box19941_27_gram308_run160Rows.map Grid.ofRows
private theorem box19941_27_gram308_run160_eq : (box19941_27_gram308_run128.bind (run row19941Orientation.signs 9 0x908480a3a06390626052653284b063b092a0)) = box19941_27_gram308_run160 := by decide +kernel

private theorem box19941_27_gram308_run : box19941_27_gram307_left.bind (run row19941Orientation.signs 169 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b341534150415431a031403184b0a130213065206320321043ba63a770b4a8b3a0b387a374a32153a0436052a051b341a3415341b0415041a5315431403143baa1b454b143b1) = box19941_27_gram308_run160 :=
  run_from_eq row19941Orientation.signs 32 137 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b341534150415431a031403184b0a130213065206320321043ba63a770b4a8b3a0b387a374a32153a0436052a051b341a3415341b0415041a5315431403143baa1b454b143b1 box19941_27_gram308_run0_eq (run_from_eq row19941Orientation.signs 32 105 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b34153415041 box19941_27_gram308_run32_eq (run_from_eq row19941Orientation.signs 32 73 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b3415341 box19941_27_gram308_run64_eq (run_from_eq row19941Orientation.signs 32 41 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031 box19941_27_gram308_run96_eq (run_from_eq row19941Orientation.signs 32 9 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180 box19941_27_gram308_run128_eq (box19941_27_gram308_run160_eq)))))

def box19941_27_gram308 : Tree 12 := .close 169 0x908480a3a06390626052653284b063b092a08490a0b3b0a3a25390626052b05160b450b49084b654b054a8b3a5b3a0b392a3b0a380a3a253506265326351b34153415431a0319031403184b064b0b6806180a940a130321053ba43ba93b8b6a79076a9b460b450b486949184a8b3a5b381b3a0b370b3b7a381a3b0a380a32153605265329781b671b341534190415431a031403184b064b06180b940a13021306320321053ba43bab6a786a7907650b49184a8b387b3a5b381b3a0b370b3b7a381a3b0a380a3215360529781b671b341534190415431a031403184b06180a630a13021306320321053ba43ba86a750b49184a8b387b3a5b381b3a0b3b7a381a3b0a380a3215360526532a5b1b341534150415431a031403184b0a130213065206320321043ba63a770b4a8b3a0b387a374a32153a0436052a051b341a3415341b0415041a5315431403143baa1b454b143b1
private theorem box19941_27_gram308_checked : box19941_27_gram308.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram307_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram308_run (by decide +kernel)

private theorem box19941_27_gram309_run : box19941_27_gram307_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram307_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram307_right

private def box19941_27_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram307_right 0 0 1 11 (107299416468302) false).map Grid.toRows)
private def box19941_27_gram309_left : Option (Grid 12) := box19941_27_gram309_leftRows.map Grid.ofRows
private theorem box19941_27_gram309_left_eq : splitChild? row19941Orientation.signs box19941_27_gram307_right 0 0 1 11 (107299416468302) false = box19941_27_gram309_left := by decide +kernel

private def box19941_27_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram307_right 0 0 1 11 (107299416468302) true).map Grid.toRows)
private def box19941_27_gram309_right : Option (Grid 12) := box19941_27_gram309_rightRows.map Grid.ofRows
private theorem box19941_27_gram309_right_eq : splitChild? row19941Orientation.signs box19941_27_gram307_right 0 0 1 11 (107299416468302) true = box19941_27_gram309_right := by decide +kernel

private def box19941_27_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram309_left.bind (run row19941Orientation.signs 15 0x6532657163206120605250b1b0737081b34143ba87b381b3b051b341b731))).map Grid.toRows)
private def box19941_27_gram310_run0 : Option (Grid 12) := box19941_27_gram310_run0Rows.map Grid.ofRows
private theorem box19941_27_gram310_run0_eq : (box19941_27_gram309_left.bind (run row19941Orientation.signs 15 0x6532657163206120605250b1b0737081b34143ba87b381b3b051b341b731)) = box19941_27_gram310_run0 := by decide +kernel

private theorem box19941_27_gram310_run : box19941_27_gram309_left.bind (run row19941Orientation.signs 15 0x6532657163206120605250b1b0737081b34143ba87b381b3b051b341b731) = box19941_27_gram310_run0 :=
  box19941_27_gram310_run0_eq

private def box19941_27_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram310_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram310_left : Option (Grid 12) := box19941_27_gram310_leftRows.map Grid.ofRows
private theorem box19941_27_gram310_left_eq : splitChild? row19941Orientation.signs box19941_27_gram310_run0 0 0 4 11 (62116941193960) false = box19941_27_gram310_left := by decide +kernel

private def box19941_27_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram310_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram310_right : Option (Grid 12) := box19941_27_gram310_rightRows.map Grid.ofRows
private theorem box19941_27_gram310_right_eq : splitChild? row19941Orientation.signs box19941_27_gram310_run0 0 0 4 11 (62116941193960) true = box19941_27_gram310_right := by decide +kernel

private def box19941_27_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram310_left.bind (run row19941Orientation.signs 32 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3215360526532b671b251a051b341a3415341b0415041403164b0213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram311_run0 : Option (Grid 12) := box19941_27_gram311_run0Rows.map Grid.ofRows
private theorem box19941_27_gram311_run0_eq : (box19941_27_gram310_left.bind (run row19941Orientation.signs 32 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3215360526532b671b251a051b341a3415341b0415041403164b0213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1)) = box19941_27_gram311_run0 := by decide +kernel

private def box19941_27_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram311_run0.bind (run row19941Orientation.signs 32 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3))).map Grid.toRows)
private def box19941_27_gram311_run32 : Option (Grid 12) := box19941_27_gram311_run32Rows.map Grid.ofRows
private theorem box19941_27_gram311_run32_eq : (box19941_27_gram311_run0.bind (run row19941Orientation.signs 32 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3)) = box19941_27_gram311_run32 := by decide +kernel

private def box19941_27_gram311_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram311_run32.bind (run row19941Orientation.signs 21 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532))).map Grid.toRows)
private def box19941_27_gram311_run64 : Option (Grid 12) := box19941_27_gram311_run64Rows.map Grid.ofRows
private theorem box19941_27_gram311_run64_eq : (box19941_27_gram311_run32.bind (run row19941Orientation.signs 21 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532)) = box19941_27_gram311_run64 := by decide +kernel

private theorem box19941_27_gram311_run : box19941_27_gram310_left.bind (run row19941Orientation.signs 85 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3215360526532b671b251a051b341a3415341b0415041403164b0213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1) = box19941_27_gram311_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3215360526532b671b251a051b341a3415341b0415041403164b0213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1 box19941_27_gram311_run0_eq (run_from_eq row19941Orientation.signs 32 21 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3 box19941_27_gram311_run32_eq (box19941_27_gram311_run64_eq))

def box19941_27_gram311 : Tree 12 := .close 85 0x6153536261526532534163b032a0531021b5a0b450b4b054b6a3b2a3b0a3a263a063a653506260526532b3415041403163b0321043ba60b421536052b632653264b063203210b6a7b253a253215360526532b3415341b04150414031a63021306320321043ba60b4a0b3215360526532b671b251a051b341a3415341b0415041403164b0213063206120321043bab6a7a653215360524351b341a34153415041403143baa5b4a1b454b1
private theorem box19941_27_gram311_checked : box19941_27_gram311.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram310_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram311_run (by decide +kernel)

private def box19941_27_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram310_right.bind (run row19941Orientation.signs 22 0x21536052b341a34153415041403184b043bab6a7b073a6534351a051b341a341403143baa5b4a1b454b1b341))).map Grid.toRows)
private def box19941_27_gram312_run0 : Option (Grid 12) := box19941_27_gram312_run0Rows.map Grid.ofRows
private theorem box19941_27_gram312_run0_eq : (box19941_27_gram310_right.bind (run row19941Orientation.signs 22 0x21536052b341a34153415041403184b043bab6a7b073a6534351a051b341a341403143baa5b4a1b454b1b341)) = box19941_27_gram312_run0 := by decide +kernel

private theorem box19941_27_gram312_run : box19941_27_gram310_right.bind (run row19941Orientation.signs 22 0x21536052b341a34153415041403184b043bab6a7b073a6534351a051b341a341403143baa5b4a1b454b1b341) = box19941_27_gram312_run0 :=
  box19941_27_gram312_run0_eq

private def box19941_27_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram312_run0 0 0 3 11 (-103140208882484) false).map Grid.toRows)
private def box19941_27_gram312_left : Option (Grid 12) := box19941_27_gram312_leftRows.map Grid.ofRows
private theorem box19941_27_gram312_left_eq : splitChild? row19941Orientation.signs box19941_27_gram312_run0 0 0 3 11 (-103140208882484) false = box19941_27_gram312_left := by decide +kernel

private def box19941_27_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram312_run0 0 0 3 11 (-103140208882484) true).map Grid.toRows)
private def box19941_27_gram312_right : Option (Grid 12) := box19941_27_gram312_rightRows.map Grid.ofRows
private theorem box19941_27_gram312_right_eq : splitChild? row19941Orientation.signs box19941_27_gram312_run0 0 0 3 11 (-103140208882484) true = box19941_27_gram312_right := by decide +kernel

private def box19941_27_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram312_left.bind (run row19941Orientation.signs 32 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b25321536052653297816381b671b251b341a341534190415041403164b021306120321074ba43bab6a760b4918487b381b370b3215343b1b671b731b03164b03210))).map Grid.toRows)
private def box19941_27_gram313_run0 : Option (Grid 12) := box19941_27_gram313_run0Rows.map Grid.ofRows
private theorem box19941_27_gram313_run0_eq : (box19941_27_gram312_left.bind (run row19941Orientation.signs 32 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b25321536052653297816381b671b251b341a341534190415041403164b021306120321074ba43bab6a760b4918487b381b370b3215343b1b671b731b03164b03210)) = box19941_27_gram313_run0 := by decide +kernel

private def box19941_27_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram313_run0.bind (run row19941Orientation.signs 32 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b253))).map Grid.toRows)
private def box19941_27_gram313_run32 : Option (Grid 12) := box19941_27_gram313_run32Rows.map Grid.ofRows
private theorem box19941_27_gram313_run32_eq : (box19941_27_gram313_run0.bind (run row19941Orientation.signs 32 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b253)) = box19941_27_gram313_run32 := by decide +kernel

private def box19941_27_gram313_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram313_run32.bind (run row19941Orientation.signs 4 0xb084b05450628490))).map Grid.toRows)
private def box19941_27_gram313_run64 : Option (Grid 12) := box19941_27_gram313_run64Rows.map Grid.ofRows
private theorem box19941_27_gram313_run64_eq : (box19941_27_gram313_run32.bind (run row19941Orientation.signs 4 0xb084b05450628490)) = box19941_27_gram313_run64 := by decide +kernel

private theorem box19941_27_gram313_run : box19941_27_gram312_left.bind (run row19941Orientation.signs 68 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b25321536052653297816381b671b251b341a341534190415041403164b021306120321074ba43bab6a760b4918487b381b370b3215343b1b671b731b03164b03210) = box19941_27_gram313_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b25321536052653297816381b671b251b341a341534190415041403164b021306120321074ba43bab6a760b4918487b381b370b3215343b1b671b731b03164b03210 box19941_27_gram313_run0_eq (run_from_eq row19941Orientation.signs 32 4 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b253 box19941_27_gram313_run32_eq (box19941_27_gram313_run64_eq))

def box19941_27_gram313 : Tree 12 := .close 68 0xb084b0545062849060b4807390626052b63263b192b190415041403184b064b0b98061802130321043bab6a786a7907660b4b9749174a8b387b381b370b38173b0738073a653b25321536052653297816381b671b251b341a341534190415041403164b021306120321074ba43bab6a760b4918487b381b370b3215343b1b671b731b03164b03210
private theorem box19941_27_gram313_checked : box19941_27_gram313.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram312_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram313_run (by decide +kernel)

private def box19941_27_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram312_right.bind (run row19941Orientation.signs 32 0xa36263b063203210a2b3b25321535362b63263203210b6a7a27621b572b3b2535362a63021306320321021b5b253605260325341504140312130321043ba21b5b253))).map Grid.toRows)
private def box19941_27_gram314_run0 : Option (Grid 12) := box19941_27_gram314_run0Rows.map Grid.ofRows
private theorem box19941_27_gram314_run0_eq : (box19941_27_gram312_right.bind (run row19941Orientation.signs 32 0xa36263b063203210a2b3b25321535362b63263203210b6a7a27621b572b3b2535362a63021306320321021b5b253605260325341504140312130321043ba21b5b253)) = box19941_27_gram314_run0 := by decide +kernel

private def box19941_27_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram314_run0.bind (run row19941Orientation.signs 1 0xa362))).map Grid.toRows)
private def box19941_27_gram314_run32 : Option (Grid 12) := box19941_27_gram314_run32Rows.map Grid.ofRows
private theorem box19941_27_gram314_run32_eq : (box19941_27_gram314_run0.bind (run row19941Orientation.signs 1 0xa362)) = box19941_27_gram314_run32 := by decide +kernel

private theorem box19941_27_gram314_run : box19941_27_gram312_right.bind (run row19941Orientation.signs 33 0xa36263b063203210a2b3b25321535362b63263203210b6a7a27621b572b3b2535362a63021306320321021b5b253605260325341504140312130321043ba21b5b253) = box19941_27_gram314_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xa36263b063203210a2b3b25321535362b63263203210b6a7a27621b572b3b2535362a63021306320321021b5b253605260325341504140312130321043ba21b5b253 box19941_27_gram314_run0_eq (box19941_27_gram314_run32_eq)

def box19941_27_gram314 : Tree 12 := .close 33 0xa36263b063203210a2b3b25321535362b63263203210b6a7a27621b572b3b2535362a63021306320321021b5b253605260325341504140312130321043ba21b5b253
private theorem box19941_27_gram314_checked : box19941_27_gram314.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram312_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram314_run (by decide +kernel)

def box19941_27_gram312 : Tree 12 := .split 22 0x21536052b341a34153415041403184b043bab6a7b073a6534351a051b341a341403143baa5b4a1b454b1b341 3 11 (-103140208882484) box19941_27_gram313 box19941_27_gram314
private theorem box19941_27_gram312_checked : box19941_27_gram312.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram310_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram312_run box19941_27_gram312_left_eq box19941_27_gram312_right_eq box19941_27_gram313_checked box19941_27_gram314_checked

def box19941_27_gram310 : Tree 12 := .split 15 0x6532657163206120605250b1b0737081b34143ba87b381b3b051b341b731 4 11 (62116941193960) box19941_27_gram311 box19941_27_gram312
private theorem box19941_27_gram310_checked : box19941_27_gram310.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram309_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram310_run box19941_27_gram310_left_eq box19941_27_gram310_right_eq box19941_27_gram311_checked box19941_27_gram312_checked

private def box19941_27_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram309_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram315_run0 : Option (Grid 12) := box19941_27_gram315_run0Rows.map Grid.ofRows
private theorem box19941_27_gram315_run0_eq : (box19941_27_gram309_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram315_run0 := by decide +kernel

private theorem box19941_27_gram315_run : box19941_27_gram309_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram315_run0 :=
  box19941_27_gram315_run0_eq

def box19941_27_gram315 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram315_checked : box19941_27_gram315.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram309_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram315_run (by decide +kernel)

def box19941_27_gram309 : Tree 12 := .split 0 0x0 1 11 (107299416468302) box19941_27_gram310 box19941_27_gram315
private theorem box19941_27_gram309_checked : box19941_27_gram309.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram307_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram309_run box19941_27_gram309_left_eq box19941_27_gram309_right_eq box19941_27_gram310_checked box19941_27_gram315_checked

def box19941_27_gram307 : Tree 12 := .split 0 0x0 4 11 (50821322375375) box19941_27_gram308 box19941_27_gram309
private theorem box19941_27_gram307_checked : box19941_27_gram307.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram306_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram307_run box19941_27_gram307_left_eq box19941_27_gram307_right_eq box19941_27_gram308_checked box19941_27_gram309_checked

private def box19941_27_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram306_right.bind (run row19941Orientation.signs 9 0x2130a5b3b253a532321021b5a2b3a2b5b253))).map Grid.toRows)
private def box19941_27_gram316_run0 : Option (Grid 12) := box19941_27_gram316_run0Rows.map Grid.ofRows
private theorem box19941_27_gram316_run0_eq : (box19941_27_gram306_right.bind (run row19941Orientation.signs 9 0x2130a5b3b253a532321021b5a2b3a2b5b253)) = box19941_27_gram316_run0 := by decide +kernel

private theorem box19941_27_gram316_run : box19941_27_gram306_right.bind (run row19941Orientation.signs 9 0x2130a5b3b253a532321021b5a2b3a2b5b253) = box19941_27_gram316_run0 :=
  box19941_27_gram316_run0_eq

private def box19941_27_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram316_run0 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram316_left : Option (Grid 12) := box19941_27_gram316_leftRows.map Grid.ofRows
private theorem box19941_27_gram316_left_eq : splitChild? row19941Orientation.signs box19941_27_gram316_run0 0 0 4 11 (50821322375375) false = box19941_27_gram316_left := by decide +kernel

private def box19941_27_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram316_run0 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram316_right : Option (Grid 12) := box19941_27_gram316_rightRows.map Grid.ofRows
private theorem box19941_27_gram316_right_eq : splitChild? row19941Orientation.signs box19941_27_gram316_run0 0 0 4 11 (50821322375375) true = box19941_27_gram316_right := by decide +kernel

private def box19941_27_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram316_left.bind (run row19941Orientation.signs 6 0xa143a351435154ba43baa1b4))).map Grid.toRows)
private def box19941_27_gram317_run0 : Option (Grid 12) := box19941_27_gram317_run0Rows.map Grid.ofRows
private theorem box19941_27_gram317_run0_eq : (box19941_27_gram316_left.bind (run row19941Orientation.signs 6 0xa143a351435154ba43baa1b4)) = box19941_27_gram317_run0 := by decide +kernel

private theorem box19941_27_gram317_run : box19941_27_gram316_left.bind (run row19941Orientation.signs 6 0xa143a351435154ba43baa1b4) = box19941_27_gram317_run0 :=
  box19941_27_gram317_run0_eq

def box19941_27_gram317 : Tree 12 := .close 6 0xa143a351435154ba43baa1b4
private theorem box19941_27_gram317_checked : box19941_27_gram317.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram316_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram317_run (by decide +kernel)

private def box19941_27_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram316_right.bind (run row19941Orientation.signs 4 0x4031435143ba54b1))).map Grid.toRows)
private def box19941_27_gram318_run0 : Option (Grid 12) := box19941_27_gram318_run0Rows.map Grid.ofRows
private theorem box19941_27_gram318_run0_eq : (box19941_27_gram316_right.bind (run row19941Orientation.signs 4 0x4031435143ba54b1)) = box19941_27_gram318_run0 := by decide +kernel

private theorem box19941_27_gram318_run : box19941_27_gram316_right.bind (run row19941Orientation.signs 4 0x4031435143ba54b1) = box19941_27_gram318_run0 :=
  box19941_27_gram318_run0_eq

private def box19941_27_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram318_run0 0 0 1 11 (107299416468302) false).map Grid.toRows)
private def box19941_27_gram318_left : Option (Grid 12) := box19941_27_gram318_leftRows.map Grid.ofRows
private theorem box19941_27_gram318_left_eq : splitChild? row19941Orientation.signs box19941_27_gram318_run0 0 0 1 11 (107299416468302) false = box19941_27_gram318_left := by decide +kernel

private def box19941_27_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram318_run0 0 0 1 11 (107299416468302) true).map Grid.toRows)
private def box19941_27_gram318_right : Option (Grid 12) := box19941_27_gram318_rightRows.map Grid.ofRows
private theorem box19941_27_gram318_right_eq : splitChild? row19941Orientation.signs box19941_27_gram318_run0 0 0 1 11 (107299416468302) true = box19941_27_gram318_right := by decide +kernel

private def box19941_27_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram318_left.bind (run row19941Orientation.signs 24 0xa365a5b365a3a65353626532a5b1a3516320321021b5a5b3b2535362605265325341504121306320321021b5a1b454b1))).map Grid.toRows)
private def box19941_27_gram319_run0 : Option (Grid 12) := box19941_27_gram319_run0Rows.map Grid.ofRows
private theorem box19941_27_gram319_run0_eq : (box19941_27_gram318_left.bind (run row19941Orientation.signs 24 0xa365a5b365a3a65353626532a5b1a3516320321021b5a5b3b2535362605265325341504121306320321021b5a1b454b1)) = box19941_27_gram319_run0 := by decide +kernel

private theorem box19941_27_gram319_run : box19941_27_gram318_left.bind (run row19941Orientation.signs 24 0xa365a5b365a3a65353626532a5b1a3516320321021b5a5b3b2535362605265325341504121306320321021b5a1b454b1) = box19941_27_gram319_run0 :=
  box19941_27_gram319_run0_eq

def box19941_27_gram319 : Tree 12 := .close 24 0xa365a5b365a3a65353626532a5b1a3516320321021b5a5b3b2535362605265325341504121306320321021b5a1b454b1
private theorem box19941_27_gram319_checked : box19941_27_gram319.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram318_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram319_run (by decide +kernel)

private def box19941_27_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram318_right.bind (run row19941Orientation.signs 32 0xa073a043a36263b063b8b63263203210b6a7a653a25360526532a34150414031b73021306320321021b570b4a5b37453b25360526532435153415041403143b0632075baa5b4a1b4605254b150b1b051b041b731))).map Grid.toRows)
private def box19941_27_gram320_run0 : Option (Grid 12) := box19941_27_gram320_run0Rows.map Grid.ofRows
private theorem box19941_27_gram320_run0_eq : (box19941_27_gram318_right.bind (run row19941Orientation.signs 32 0xa073a043a36263b063b8b63263203210b6a7a653a25360526532a34150414031b73021306320321021b570b4a5b37453b25360526532435153415041403143b0632075baa5b4a1b4605254b150b1b051b041b731)) = box19941_27_gram320_run0 := by decide +kernel

private def box19941_27_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram320_run0.bind (run row19941Orientation.signs 10 0xa073a043a36263b063b8b63263203210b6a7a653))).map Grid.toRows)
private def box19941_27_gram320_run32 : Option (Grid 12) := box19941_27_gram320_run32Rows.map Grid.ofRows
private theorem box19941_27_gram320_run32_eq : (box19941_27_gram320_run0.bind (run row19941Orientation.signs 10 0xa073a043a36263b063b8b63263203210b6a7a653)) = box19941_27_gram320_run32 := by decide +kernel

private theorem box19941_27_gram320_run : box19941_27_gram318_right.bind (run row19941Orientation.signs 42 0xa073a043a36263b063b8b63263203210b6a7a653a25360526532a34150414031b73021306320321021b570b4a5b37453b25360526532435153415041403143b0632075baa5b4a1b4605254b150b1b051b041b731) = box19941_27_gram320_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xa073a043a36263b063b8b63263203210b6a7a653a25360526532a34150414031b73021306320321021b570b4a5b37453b25360526532435153415041403143b0632075baa5b4a1b4605254b150b1b051b041b731 box19941_27_gram320_run0_eq (box19941_27_gram320_run32_eq)

def box19941_27_gram320 : Tree 12 := .close 42 0xa073a043a36263b063b8b63263203210b6a7a653a25360526532a34150414031b73021306320321021b570b4a5b37453b25360526532435153415041403143b0632075baa5b4a1b4605254b150b1b051b041b731
private theorem box19941_27_gram320_checked : box19941_27_gram320.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram318_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram320_run (by decide +kernel)

def box19941_27_gram318 : Tree 12 := .split 4 0x4031435143ba54b1 1 11 (107299416468302) box19941_27_gram319 box19941_27_gram320
private theorem box19941_27_gram318_checked : box19941_27_gram318.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram316_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram318_run box19941_27_gram318_left_eq box19941_27_gram318_right_eq box19941_27_gram319_checked box19941_27_gram320_checked

def box19941_27_gram316 : Tree 12 := .split 9 0x2130a5b3b253a532321021b5a2b3a2b5b253 4 11 (50821322375375) box19941_27_gram317 box19941_27_gram318
private theorem box19941_27_gram316_checked : box19941_27_gram316.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram306_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram316_run box19941_27_gram316_left_eq box19941_27_gram316_right_eq box19941_27_gram317_checked box19941_27_gram318_checked

def box19941_27_gram306 : Tree 12 := .split 7 0xa3414351a2b5a1b454b1b251b051 3 11 (-96003797649718) box19941_27_gram307 box19941_27_gram316
theorem box19941_27_gram306_checked : box19941_27_gram306.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram248_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram306_run box19941_27_gram306_left_eq box19941_27_gram306_right_eq box19941_27_gram307_checked box19941_27_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

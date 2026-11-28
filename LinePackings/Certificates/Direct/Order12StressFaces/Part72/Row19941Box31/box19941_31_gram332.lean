module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box31.Bounds

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_31_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram314_right.bind (run row19941Orientation.signs 5 0x6052b073703171baa1b4))).map Grid.toRows)
private def box19941_31_gram332_run0 : Option (Grid 12) := box19941_31_gram332_run0Rows.map Grid.ofRows
private theorem box19941_31_gram332_run0_eq : (box19941_31_gram314_right.bind (run row19941Orientation.signs 5 0x6052b073703171baa1b4)) = box19941_31_gram332_run0 := by decide +kernel

private theorem box19941_31_gram332_run : box19941_31_gram314_right.bind (run row19941Orientation.signs 5 0x6052b073703171baa1b4) = box19941_31_gram332_run0 :=
  box19941_31_gram332_run0_eq

private def box19941_31_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram332_run0 0 0 4 11 (69642018960806) false).map Grid.toRows)
private def box19941_31_gram332_left : Option (Grid 12) := box19941_31_gram332_leftRows.map Grid.ofRows
private theorem box19941_31_gram332_left_eq : splitChild? row19941Orientation.signs box19941_31_gram332_run0 0 0 4 11 (69642018960806) false = box19941_31_gram332_left := by decide +kernel

private def box19941_31_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram332_run0 0 0 4 11 (69642018960806) true).map Grid.toRows)
private def box19941_31_gram332_right : Option (Grid 12) := box19941_31_gram332_rightRows.map Grid.ofRows
private theorem box19941_31_gram332_right_eq : splitChild? row19941Orientation.signs box19941_31_gram332_run0 0 0 4 11 (69642018960806) true = box19941_31_gram332_right := by decide +kernel

private theorem box19941_31_gram333_run : box19941_31_gram332_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram332_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram332_left

private def box19941_31_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram332_left 0 0 1 11 (80846566055897) false).map Grid.toRows)
private def box19941_31_gram333_left : Option (Grid 12) := box19941_31_gram333_leftRows.map Grid.ofRows
private theorem box19941_31_gram333_left_eq : splitChild? row19941Orientation.signs box19941_31_gram332_left 0 0 1 11 (80846566055897) false = box19941_31_gram333_left := by decide +kernel

private def box19941_31_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram332_left 0 0 1 11 (80846566055897) true).map Grid.toRows)
private def box19941_31_gram333_right : Option (Grid 12) := box19941_31_gram333_rightRows.map Grid.ofRows
private theorem box19941_31_gram333_right_eq : splitChild? row19941Orientation.signs box19941_31_gram332_left 0 0 1 11 (80846566055897) true = box19941_31_gram333_right := by decide +kernel

private def box19941_31_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram333_left.bind (run row19941Orientation.signs 32 0xb6a742b561b460b46152653264b1b6716370a63021303210b6a760b4215361526532b671b25163702130321060b461526532b6716370a6302130321060b4215361526532b6716370612060b4b671a3415341612060b443a1b6714351a251a0517031612071baa5b4a1b4b652605254b150b140b1b251b051b731))).map Grid.toRows)
private def box19941_31_gram334_run0 : Option (Grid 12) := box19941_31_gram334_run0Rows.map Grid.ofRows
private theorem box19941_31_gram334_run0_eq : (box19941_31_gram333_left.bind (run row19941Orientation.signs 32 0xb6a742b561b460b46152653264b1b6716370a63021303210b6a760b4215361526532b671b25163702130321060b461526532b6716370a6302130321060b4215361526532b6716370612060b4b671a3415341612060b443a1b6714351a251a0517031612071baa5b4a1b4b652605254b150b140b1b251b051b731)) = box19941_31_gram334_run0 := by decide +kernel

private def box19941_31_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram334_run0.bind (run row19941Orientation.signs 29 0xb6a742b561b460b46152653264b1b6716370a63021303210b6a760b4215361526532b671b25163702130321060b461526532b6716370a6302130))).map Grid.toRows)
private def box19941_31_gram334_run32 : Option (Grid 12) := box19941_31_gram334_run32Rows.map Grid.ofRows
private theorem box19941_31_gram334_run32_eq : (box19941_31_gram334_run0.bind (run row19941Orientation.signs 29 0xb6a742b561b460b46152653264b1b6716370a63021303210b6a760b4215361526532b671b25163702130321060b461526532b6716370a6302130)) = box19941_31_gram334_run32 := by decide +kernel

private theorem box19941_31_gram334_run : box19941_31_gram333_left.bind (run row19941Orientation.signs 61 0xb6a742b561b460b46152653264b1b6716370a63021303210b6a760b4215361526532b671b25163702130321060b461526532b6716370a6302130321060b4215361526532b6716370612060b4b671a3415341612060b443a1b6714351a251a0517031612071baa5b4a1b4b652605254b150b140b1b251b051b731) = box19941_31_gram334_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xb6a742b561b460b46152653264b1b6716370a63021303210b6a760b4215361526532b671b25163702130321060b461526532b6716370a6302130321060b4215361526532b6716370612060b4b671a3415341612060b443a1b6714351a251a0517031612071baa5b4a1b4b652605254b150b140b1b251b051b731 box19941_31_gram334_run0_eq (box19941_31_gram334_run32_eq)

private def box19941_31_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram334_run32 0 0 3 11 (-114460207341170) false).map Grid.toRows)
private def box19941_31_gram334_left : Option (Grid 12) := box19941_31_gram334_leftRows.map Grid.ofRows
private theorem box19941_31_gram334_left_eq : splitChild? row19941Orientation.signs box19941_31_gram334_run32 0 0 3 11 (-114460207341170) false = box19941_31_gram334_left := by decide +kernel

private def box19941_31_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram334_run32 0 0 3 11 (-114460207341170) true).map Grid.toRows)
private def box19941_31_gram334_right : Option (Grid 12) := box19941_31_gram334_rightRows.map Grid.ofRows
private theorem box19941_31_gram334_right_eq : splitChild? row19941Orientation.signs box19941_31_gram334_run32 0 0 3 11 (-114460207341170) true = box19941_31_gram334_right := by decide +kernel

private def box19941_31_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram334_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b6546152653284b064b06370723021303210b6a760b4817380732153605250b140b1b67153417031a63021306120321074ba43ba71ba60b487b381b3b073b671b731))).map Grid.toRows)
private def box19941_31_gram335_run0 : Option (Grid 12) := box19941_31_gram335_run0Rows.map Grid.ofRows
private theorem box19941_31_gram335_run0_eq : (box19941_31_gram334_left.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b6546152653284b064b06370723021303210b6a760b4817380732153605250b140b1b67153417031a63021306120321074ba43ba71ba60b487b381b3b073b671b731)) = box19941_31_gram335_run0 := by decide +kernel

private def box19941_31_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram335_run0.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b654))).map Grid.toRows)
private def box19941_31_gram335_run32 : Option (Grid 12) := box19941_31_gram335_run32Rows.map Grid.ofRows
private theorem box19941_31_gram335_run32_eq : (box19941_31_gram335_run0.bind (run row19941Orientation.signs 32 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b654)) = box19941_31_gram335_run32 := by decide +kernel

private def box19941_31_gram335_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram335_run32.bind (run row19941Orientation.signs 15 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074))).map Grid.toRows)
private def box19941_31_gram335_run64 : Option (Grid 12) := box19941_31_gram335_run64Rows.map Grid.ofRows
private theorem box19941_31_gram335_run64_eq : (box19941_31_gram335_run32.bind (run row19941Orientation.signs 15 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074)) = box19941_31_gram335_run64 := by decide +kernel

private theorem box19941_31_gram335_run : box19941_31_gram334_left.bind (run row19941Orientation.signs 79 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b6546152653284b064b06370723021303210b6a760b4817380732153605250b140b1b67153417031a63021306120321074ba43ba71ba60b487b381b3b073b671b731) = box19941_31_gram335_run64 :=
  run_from_eq row19941Orientation.signs 32 47 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b6546152653284b064b06370723021303210b6a760b4817380732153605250b140b1b67153417031a63021306120321074ba43ba71ba60b487b381b3b073b671b731 box19941_31_gram335_run0_eq (run_from_eq row19941Orientation.signs 32 15 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b654 box19941_31_gram335_run32_eq (box19941_31_gram335_run64_eq))

def box19941_31_gram335 : Tree 12 := .close 79 0x809480b3b063906240b1b6a1b05184b063b09240429661b460b492749074b654b054906250626152653264b142b1b6a192719761726163b061302130321021b5b26561b460b49084b654653264b1b6a19781904163b0b63061b49184b6546152653284b064b06370723021303210b6a760b4817380732153605250b140b1b67153417031a63021306120321074ba43ba71ba60b487b381b3b073b671b731
private theorem box19941_31_gram335_checked : box19941_31_gram335.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram334_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram335_run (by decide +kernel)

private def box19941_31_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram334_right.bind (run row19941Orientation.signs 22 0x653232a063506540a240653063205310a3b4a0b460b4a2536052653264b143b150b140b1b671b03163703210))).map Grid.toRows)
private def box19941_31_gram336_run0 : Option (Grid 12) := box19941_31_gram336_run0Rows.map Grid.ofRows
private theorem box19941_31_gram336_run0_eq : (box19941_31_gram334_right.bind (run row19941Orientation.signs 22 0x653232a063506540a240653063205310a3b4a0b460b4a2536052653264b143b150b140b1b671b03163703210)) = box19941_31_gram336_run0 := by decide +kernel

private theorem box19941_31_gram336_run : box19941_31_gram334_right.bind (run row19941Orientation.signs 22 0x653232a063506540a240653063205310a3b4a0b460b4a2536052653264b143b150b140b1b671b03163703210) = box19941_31_gram336_run0 :=
  box19941_31_gram336_run0_eq

def box19941_31_gram336 : Tree 12 := .close 22 0x653232a063506540a240653063205310a3b4a0b460b4a2536052653264b143b150b140b1b671b03163703210
private theorem box19941_31_gram336_checked : box19941_31_gram336.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram334_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram336_run (by decide +kernel)

def box19941_31_gram334 : Tree 12 := .split 61 0xb6a742b561b460b46152653264b1b6716370a63021303210b6a760b4215361526532b671b25163702130321060b461526532b6716370a6302130321060b4215361526532b6716370612060b4b671a3415341612060b443a1b6714351a251a0517031612071baa5b4a1b4b652605254b150b140b1b251b051b731 3 11 (-114460207341170) box19941_31_gram335 box19941_31_gram336
private theorem box19941_31_gram334_checked : box19941_31_gram334.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram333_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram334_run box19941_31_gram334_left_eq box19941_31_gram334_right_eq box19941_31_gram335_checked box19941_31_gram336_checked

private def box19941_31_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram333_right.bind (run row19941Orientation.signs 32 0x60b421536152b67121303210b6a721536152653253416370a63060b4a3b143a1b671a051703184b064b06320612071baa5b4a1b460b4b652605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_31_gram337_run0 : Option (Grid 12) := box19941_31_gram337_run0Rows.map Grid.ofRows
private theorem box19941_31_gram337_run0_eq : (box19941_31_gram333_right.bind (run row19941Orientation.signs 32 0x60b421536152b67121303210b6a721536152653253416370a63060b4a3b143a1b671a051703184b064b06320612071baa5b4a1b460b4b652605254b150b140b1b671b251b051b731)) = box19941_31_gram337_run0 := by decide +kernel

private def box19941_31_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram337_run0.bind (run row19941Orientation.signs 4 0x60b421536152b671))).map Grid.toRows)
private def box19941_31_gram337_run32 : Option (Grid 12) := box19941_31_gram337_run32Rows.map Grid.ofRows
private theorem box19941_31_gram337_run32_eq : (box19941_31_gram337_run0.bind (run row19941Orientation.signs 4 0x60b421536152b671)) = box19941_31_gram337_run32 := by decide +kernel

private theorem box19941_31_gram337_run : box19941_31_gram333_right.bind (run row19941Orientation.signs 36 0x60b421536152b67121303210b6a721536152653253416370a63060b4a3b143a1b671a051703184b064b06320612071baa5b4a1b460b4b652605254b150b140b1b671b251b051b731) = box19941_31_gram337_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x60b421536152b67121303210b6a721536152653253416370a63060b4a3b143a1b671a051703184b064b06320612071baa5b4a1b460b4b652605254b150b140b1b671b251b051b731 box19941_31_gram337_run0_eq (box19941_31_gram337_run32_eq)

private def box19941_31_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram337_run32 0 0 3 11 (-114460207341170) false).map Grid.toRows)
private def box19941_31_gram337_left : Option (Grid 12) := box19941_31_gram337_leftRows.map Grid.ofRows
private theorem box19941_31_gram337_left_eq : splitChild? row19941Orientation.signs box19941_31_gram337_run32 0 0 3 11 (-114460207341170) false = box19941_31_gram337_left := by decide +kernel

private def box19941_31_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram337_run32 0 0 3 11 (-114460207341170) true).map Grid.toRows)
private def box19941_31_gram337_right : Option (Grid 12) := box19941_31_gram337_rightRows.map Grid.ofRows
private theorem box19941_31_gram337_right_eq : splitChild? row19941Orientation.signs box19941_31_gram337_run32 0 0 3 11 (-114460207341170) true = box19941_31_gram337_right := by decide +kernel

private def box19941_31_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram337_left.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b072306130213061b460b49174b65480736052653264b150b140b1978163b063706120321074ba71bab6a761b460b4918487b381b3b073b671b731b031))).map Grid.toRows)
private def box19941_31_gram338_run0 : Option (Grid 12) := box19941_31_gram338_run0Rows.map Grid.ofRows
private theorem box19941_31_gram338_run0_eq : (box19941_31_gram337_left.bind (run row19941Orientation.signs 32 0x40988094906292719761726184b072306130213061b460b49174b65480736052653264b150b140b1978163b063706120321074ba71bab6a761b460b4918487b381b3b073b671b731b031)) = box19941_31_gram338_run0 := by decide +kernel

private def box19941_31_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram338_run0.bind (run row19941Orientation.signs 5 0x40988094906292719761))).map Grid.toRows)
private def box19941_31_gram338_run32 : Option (Grid 12) := box19941_31_gram338_run32Rows.map Grid.ofRows
private theorem box19941_31_gram338_run32_eq : (box19941_31_gram338_run0.bind (run row19941Orientation.signs 5 0x40988094906292719761)) = box19941_31_gram338_run32 := by decide +kernel

private theorem box19941_31_gram338_run : box19941_31_gram337_left.bind (run row19941Orientation.signs 37 0x40988094906292719761726184b072306130213061b460b49174b65480736052653264b150b140b1978163b063706120321074ba71bab6a761b460b4918487b381b3b073b671b731b031) = box19941_31_gram338_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x40988094906292719761726184b072306130213061b460b49174b65480736052653264b150b140b1978163b063706120321074ba71bab6a761b460b4918487b381b3b073b671b731b031 box19941_31_gram338_run0_eq (box19941_31_gram338_run32_eq)

def box19941_31_gram338 : Tree 12 := .close 37 0x40988094906292719761726184b072306130213061b460b49174b65480736052653264b150b140b1978163b063706120321074ba71bab6a761b460b4918487b381b3b073b671b731b031
private theorem box19941_31_gram338_checked : box19941_31_gram338.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram337_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram338_run (by decide +kernel)

private def box19941_31_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram337_right.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b06370321061b460b481738073215361526052653264b150b140b1b67153416370b9402130321043ba61b460b487b381b3b073215361526532b671637021303210))).map Grid.toRows)
private def box19941_31_gram339_run0 : Option (Grid 12) := box19941_31_gram339_run0Rows.map Grid.ofRows
private theorem box19941_31_gram339_run0_eq : (box19941_31_gram337_right.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b06370321061b460b481738073215361526052653264b150b140b1b67153416370b9402130321043ba61b460b487b381b3b073215361526532b671637021303210)) = box19941_31_gram339_run0 := by decide +kernel

private def box19941_31_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram339_run0.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b0))).map Grid.toRows)
private def box19941_31_gram339_run32 : Option (Grid 12) := box19941_31_gram339_run32Rows.map Grid.ofRows
private theorem box19941_31_gram339_run32_eq : (box19941_31_gram339_run0.bind (run row19941Orientation.signs 32 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b0)) = box19941_31_gram339_run32 := by decide +kernel

private def box19941_31_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram339_run32.bind (run row19941Orientation.signs 13 0x809480b3b06390626052653292b150b140b1b05184b063b0b980))).map Grid.toRows)
private def box19941_31_gram339_run64 : Option (Grid 12) := box19941_31_gram339_run64Rows.map Grid.ofRows
private theorem box19941_31_gram339_run64_eq : (box19941_31_gram339_run32.bind (run row19941Orientation.signs 13 0x809480b3b06390626052653292b150b140b1b05184b063b0b980)) = box19941_31_gram339_run64 := by decide +kernel

private theorem box19941_31_gram339_run : box19941_31_gram337_right.bind (run row19941Orientation.signs 77 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b06370321061b460b481738073215361526052653264b150b140b1b67153416370b9402130321043ba61b460b487b381b3b073215361526532b671637021303210) = box19941_31_gram339_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b06370321061b460b481738073215361526052653264b150b140b1b67153416370b9402130321043ba61b460b487b381b3b073215361526532b671637021303210 box19941_31_gram339_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b0 box19941_31_gram339_run32_eq (box19941_31_gram339_run64_eq))

def box19941_31_gram339 : Tree 12 := .close 77 0x809480b3b06390626052653292b150b140b1b05184b063b0b980b054b263b06390625062b6a1927197617261726061302130321021b5b26561b460b4b654653264b163b0637061b460b49184b6546152653264b19781b67184b06370321061b460b481738073215361526052653264b150b140b1b67153416370b9402130321043ba61b460b487b381b3b073215361526532b671637021303210
private theorem box19941_31_gram339_checked : box19941_31_gram339.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram337_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram339_run (by decide +kernel)

def box19941_31_gram337 : Tree 12 := .split 36 0x60b421536152b67121303210b6a721536152653253416370a63060b4a3b143a1b671a051703184b064b06320612071baa5b4a1b460b4b652605254b150b140b1b671b251b051b731 3 11 (-114460207341170) box19941_31_gram338 box19941_31_gram339
private theorem box19941_31_gram337_checked : box19941_31_gram337.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram333_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram337_run box19941_31_gram337_left_eq box19941_31_gram337_right_eq box19941_31_gram338_checked box19941_31_gram339_checked

def box19941_31_gram333 : Tree 12 := .split 0 0x0 1 11 (80846566055897) box19941_31_gram334 box19941_31_gram337
private theorem box19941_31_gram333_checked : box19941_31_gram333.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram332_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram333_run box19941_31_gram333_left_eq box19941_31_gram333_right_eq box19941_31_gram334_checked box19941_31_gram337_checked

private def box19941_31_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram332_right.bind (run row19941Orientation.signs 11 0xb6a7a671615265326370703175ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_31_gram340_run0 : Option (Grid 12) := box19941_31_gram340_run0Rows.map Grid.ofRows
private theorem box19941_31_gram340_run0_eq : (box19941_31_gram332_right.bind (run row19941Orientation.signs 11 0xb6a7a671615265326370703175ba71baa5b4a1b454b1)) = box19941_31_gram340_run0 := by decide +kernel

private theorem box19941_31_gram340_run : box19941_31_gram332_right.bind (run row19941Orientation.signs 11 0xb6a7a671615265326370703175ba71baa5b4a1b454b1) = box19941_31_gram340_run0 :=
  box19941_31_gram340_run0_eq

private def box19941_31_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram340_run0 0 0 1 11 (80846566055897) false).map Grid.toRows)
private def box19941_31_gram340_left : Option (Grid 12) := box19941_31_gram340_leftRows.map Grid.ofRows
private theorem box19941_31_gram340_left_eq : splitChild? row19941Orientation.signs box19941_31_gram340_run0 0 0 1 11 (80846566055897) false = box19941_31_gram340_left := by decide +kernel

private def box19941_31_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram340_run0 0 0 1 11 (80846566055897) true).map Grid.toRows)
private def box19941_31_gram340_right : Option (Grid 12) := box19941_31_gram340_rightRows.map Grid.ofRows
private theorem box19941_31_gram340_right_eq : splitChild? row19941Orientation.signs box19941_31_gram340_run0 0 0 1 11 (80846566055897) true = box19941_31_gram340_right := by decide +kernel

private def box19941_31_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram340_left.bind (run row19941Orientation.signs 32 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253b67161526532637021307210321061b460b4b67121536152653264b1a34153416370723075b143714351a251703171baa5b4a1b4605254b150b140b1b051b731))).map Grid.toRows)
private def box19941_31_gram341_run0 : Option (Grid 12) := box19941_31_gram341_run0Rows.map Grid.ofRows
private theorem box19941_31_gram341_run0_eq : (box19941_31_gram340_left.bind (run row19941Orientation.signs 32 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253b67161526532637021307210321061b460b4b67121536152653264b1a34153416370723075b143714351a251703171baa5b4a1b4605254b150b140b1b051b731)) = box19941_31_gram341_run0 := by decide +kernel

private def box19941_31_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram341_run0.bind (run row19941Orientation.signs 32 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253))).map Grid.toRows)
private def box19941_31_gram341_run32 : Option (Grid 12) := box19941_31_gram341_run32Rows.map Grid.ofRows
private theorem box19941_31_gram341_run32_eq : (box19941_31_gram341_run0.bind (run row19941Orientation.signs 32 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253)) = box19941_31_gram341_run32 := by decide +kernel

private def box19941_31_gram341_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram341_run32.bind (run row19941Orientation.signs 22 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a16370))).map Grid.toRows)
private def box19941_31_gram341_run64 : Option (Grid 12) := box19941_31_gram341_run64Rows.map Grid.ofRows
private theorem box19941_31_gram341_run64_eq : (box19941_31_gram341_run32.bind (run row19941Orientation.signs 22 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a16370)) = box19941_31_gram341_run64 := by decide +kernel

private theorem box19941_31_gram341_run : box19941_31_gram340_left.bind (run row19941Orientation.signs 86 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253b67161526532637021307210321061b460b4b67121536152653264b1a34153416370723075b143714351a251703171baa5b4a1b4605254b150b140b1b051b731) = box19941_31_gram341_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253b67161526532637021307210321061b460b4b67121536152653264b1a34153416370723075b143714351a251703171baa5b4a1b4605254b150b140b1b051b731 box19941_31_gram341_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253 box19941_31_gram341_run32_eq (box19941_31_gram341_run64_eq))

private def box19941_31_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram341_run64 0 0 3 11 (-114460207341170) false).map Grid.toRows)
private def box19941_31_gram341_left : Option (Grid 12) := box19941_31_gram341_leftRows.map Grid.ofRows
private theorem box19941_31_gram341_left_eq : splitChild? row19941Orientation.signs box19941_31_gram341_run64 0 0 3 11 (-114460207341170) false = box19941_31_gram341_left := by decide +kernel

private def box19941_31_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram341_run64 0 0 3 11 (-114460207341170) true).map Grid.toRows)
private def box19941_31_gram341_right : Option (Grid 12) := box19941_31_gram341_rightRows.map Grid.ofRows
private theorem box19941_31_gram341_right_eq : splitChild? row19941Orientation.signs box19941_31_gram341_run64 0 0 3 11 (-114460207341170) true = box19941_31_gram341_right := by decide +kernel

private def box19941_31_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram341_left.bind (run row19941Orientation.signs 6 0x76b1b7a1b6a1a671b731b630))).map Grid.toRows)
private def box19941_31_gram342_run0 : Option (Grid 12) := box19941_31_gram342_run0Rows.map Grid.ofRows
private theorem box19941_31_gram342_run0_eq : (box19941_31_gram341_left.bind (run row19941Orientation.signs 6 0x76b1b7a1b6a1a671b731b630)) = box19941_31_gram342_run0 := by decide +kernel

private theorem box19941_31_gram342_run : box19941_31_gram341_left.bind (run row19941Orientation.signs 6 0x76b1b7a1b6a1a671b731b630) = box19941_31_gram342_run0 :=
  box19941_31_gram342_run0_eq

def box19941_31_gram342 : Tree 12 := .close 6 0x76b1b7a1b6a1a671b731b630
private theorem box19941_31_gram342_checked : box19941_31_gram342.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram341_left = true :=
  Tree.checkToFrom_close_eq box19941_31_gram342_run (by decide +kernel)

private def box19941_31_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram341_right.bind (run row19941Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19941_31_gram343_run0 : Option (Grid 12) := box19941_31_gram343_run0Rows.map Grid.ofRows
private theorem box19941_31_gram343_run0_eq : (box19941_31_gram341_right.bind (run row19941Orientation.signs 2 0xb051b031)) = box19941_31_gram343_run0 := by decide +kernel

private theorem box19941_31_gram343_run : box19941_31_gram341_right.bind (run row19941Orientation.signs 2 0xb051b031) = box19941_31_gram343_run0 :=
  box19941_31_gram343_run0_eq

def box19941_31_gram343 : Tree 12 := .close 2 0xb051b031
private theorem box19941_31_gram343_checked : box19941_31_gram343.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram341_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram343_run (by decide +kernel)

def box19941_31_gram341 : Tree 12 := .split 86 0x61b4b654b054506261526532b6a1607163702130321061a721b5a675b26561b460b4b654653264b1b6a163706170b630213061b460b4b654b6a7a675a632653264b1b6a163703210a27661b460b4a2532153a63264b1b6a1b6713210a27621536152a6326532637060b4a253b67161526532637021307210321061b460b4b67121536152653264b1a34153416370723075b143714351a251703171baa5b4a1b4605254b150b140b1b051b731 3 11 (-114460207341170) box19941_31_gram342 box19941_31_gram343
private theorem box19941_31_gram341_checked : box19941_31_gram341.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram340_left = true :=
  Tree.checkToFrom_split_eq box19941_31_gram341_run box19941_31_gram341_left_eq box19941_31_gram341_right_eq box19941_31_gram342_checked box19941_31_gram343_checked

private def box19941_31_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram340_right.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1b67153416370b6a7a27661b460b4a6536152653275b164b1a3b143a1b67170316370612071bab6a7a5b4a1b461b460b4605264b154b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_31_gram344_run0 : Option (Grid 12) := box19941_31_gram344_run0Rows.map Grid.ofRows
private theorem box19941_31_gram344_run0_eq : (box19941_31_gram340_right.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1b67153416370b6a7a27661b460b4a6536152653275b164b1a3b143a1b67170316370612071bab6a7a5b4a1b461b460b4605264b154b150b140b1b671b051b731)) = box19941_31_gram344_run0 := by decide +kernel

private def box19941_31_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram344_run0.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1))).map Grid.toRows)
private def box19941_31_gram344_run32 : Option (Grid 12) := box19941_31_gram344_run32Rows.map Grid.ofRows
private theorem box19941_31_gram344_run32_eq : (box19941_31_gram344_run0.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1)) = box19941_31_gram344_run32 := by decide +kernel

private def box19941_31_gram344_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram344_run32.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5))).map Grid.toRows)
private def box19941_31_gram344_run64 : Option (Grid 12) := box19941_31_gram344_run64Rows.map Grid.ofRows
private theorem box19941_31_gram344_run64_eq : (box19941_31_gram344_run32.bind (run row19941Orientation.signs 32 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5)) = box19941_31_gram344_run64 := by decide +kernel

private def box19941_31_gram344_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram344_run64.bind (run row19941Orientation.signs 7 0xb6a1a67161b0b63061b4b654b054))).map Grid.toRows)
private def box19941_31_gram344_run96 : Option (Grid 12) := box19941_31_gram344_run96Rows.map Grid.ofRows
private theorem box19941_31_gram344_run96_eq : (box19941_31_gram344_run64.bind (run row19941Orientation.signs 7 0xb6a1a67161b0b63061b4b654b054)) = box19941_31_gram344_run96 := by decide +kernel

private theorem box19941_31_gram344_run : box19941_31_gram340_right.bind (run row19941Orientation.signs 103 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1b67153416370b6a7a27661b460b4a6536152653275b164b1a3b143a1b67170316370612071bab6a7a5b4a1b461b460b4605264b154b150b140b1b671b051b731) = box19941_31_gram344_run96 :=
  run_from_eq row19941Orientation.signs 32 71 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1b67153416370b6a7a27661b460b4a6536152653275b164b1a3b143a1b67170316370612071bab6a7a5b4a1b461b460b4605264b154b150b140b1b671b051b731 box19941_31_gram344_run0_eq (run_from_eq row19941Orientation.signs 32 39 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1 box19941_31_gram344_run32_eq (run_from_eq row19941Orientation.signs 32 7 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5 box19941_31_gram344_run64_eq (box19941_31_gram344_run96_eq)))

def box19941_31_gram344 : Tree 12 := .close 103 0xb6a1a67161b0b63061b4b654b054b06350626052653264b150b140b1b6a1b05163b0321060a721b5a675b26561b460b4b654b054b06350626152653264b140b1b6a1b051a05163b02130321021b5b26561b460b4b65450626152653264b1b6a163b0b6302130321061b460b4b6546152a632653264b1b6a163702130321061b460b4b654a25321536152653264b1b67153416370b6a7a27661b460b4a6536152653275b164b1a3b143a1b67170316370612071bab6a7a5b4a1b461b460b4605264b154b150b140b1b671b051b731
private theorem box19941_31_gram344_checked : box19941_31_gram344.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram340_right = true :=
  Tree.checkToFrom_close_eq box19941_31_gram344_run (by decide +kernel)

def box19941_31_gram340 : Tree 12 := .split 11 0xb6a7a671615265326370703175ba71baa5b4a1b454b1 1 11 (80846566055897) box19941_31_gram341 box19941_31_gram344
private theorem box19941_31_gram340_checked : box19941_31_gram340.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram332_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram340_run box19941_31_gram340_left_eq box19941_31_gram340_right_eq box19941_31_gram341_checked box19941_31_gram344_checked

def box19941_31_gram332 : Tree 12 := .split 5 0x6052b073703171baa1b4 4 11 (69642018960806) box19941_31_gram333 box19941_31_gram340
theorem box19941_31_gram332_checked : box19941_31_gram332.checkToFrom row19941Orientation.signs (fun _ => false) box19941_31_gram314_right = true :=
  Tree.checkToFrom_split_eq box19941_31_gram332_run box19941_31_gram332_left_eq box19941_31_gram332_right_eq box19941_31_gram333_checked box19941_31_gram340_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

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
private def box19941_25_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram74_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_25_gram100_run0 : Option (Grid 12) := box19941_25_gram100_run0Rows.map Grid.ofRows
private theorem box19941_25_gram100_run0_eq : (box19941_25_gram74_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_25_gram100_run0 := by decide +kernel

private theorem box19941_25_gram100_run : box19941_25_gram74_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_25_gram100_run0 :=
  box19941_25_gram100_run0_eq

private def box19941_25_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram100_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram100_left : Option (Grid 12) := box19941_25_gram100_leftRows.map Grid.ofRows
private theorem box19941_25_gram100_left_eq : splitChild? row19941Orientation.signs box19941_25_gram100_run0 0 0 1 11 (61157902896870) false = box19941_25_gram100_left := by decide +kernel

private def box19941_25_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram100_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram100_right : Option (Grid 12) := box19941_25_gram100_rightRows.map Grid.ofRows
private theorem box19941_25_gram100_right_eq : splitChild? row19941Orientation.signs box19941_25_gram100_run0 0 0 1 11 (61157902896870) true = box19941_25_gram100_right := by decide +kernel

private def box19941_25_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram100_left.bind (run row19941Orientation.signs 32 0x65406530631061b460b4b65260526532635164b061b0b680b21032108694605265326351803164b061b081b3215360526532b67184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_25_gram101_run0 : Option (Grid 12) := box19941_25_gram101_run0Rows.map Grid.ofRows
private theorem box19941_25_gram101_run0_eq : (box19941_25_gram100_left.bind (run row19941Orientation.signs 32 0x65406530631061b460b4b65260526532635164b061b0b680b21032108694605265326351803164b061b081b3215360526532b67184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031)) = box19941_25_gram101_run0 := by decide +kernel

private def box19941_25_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram101_run0.bind (run row19941Orientation.signs 10 0x65406530631061b460b4b65260526532635164b0))).map Grid.toRows)
private def box19941_25_gram101_run32 : Option (Grid 12) := box19941_25_gram101_run32Rows.map Grid.ofRows
private theorem box19941_25_gram101_run32_eq : (box19941_25_gram101_run0.bind (run row19941Orientation.signs 10 0x65406530631061b460b4b65260526532635164b0)) = box19941_25_gram101_run32 := by decide +kernel

private theorem box19941_25_gram101_run : box19941_25_gram100_left.bind (run row19941Orientation.signs 42 0x65406530631061b460b4b65260526532635164b061b0b680b21032108694605265326351803164b061b081b3215360526532b67184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031) = box19941_25_gram101_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x65406530631061b460b4b65260526532635164b061b0b680b21032108694605265326351803164b061b081b3215360526532b67184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031 box19941_25_gram101_run0_eq (box19941_25_gram101_run32_eq)

def box19941_25_gram101 : Tree 12 := .close 42 0x65406530631061b460b4b65260526532635164b061b0b680b21032108694605265326351803164b061b081b3215360526532b67184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_25_gram101_checked : box19941_25_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram101_run (by decide +kernel)

private def box19941_25_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram100_right.bind (run row19941Orientation.signs 12 0x65326571632061206153605250b1b073708181b3b251b051))).map Grid.toRows)
private def box19941_25_gram102_run0 : Option (Grid 12) := box19941_25_gram102_run0Rows.map Grid.ofRows
private theorem box19941_25_gram102_run0_eq : (box19941_25_gram100_right.bind (run row19941Orientation.signs 12 0x65326571632061206153605250b1b073708181b3b251b051)) = box19941_25_gram102_run0 := by decide +kernel

private theorem box19941_25_gram102_run : box19941_25_gram100_right.bind (run row19941Orientation.signs 12 0x65326571632061206153605250b1b073708181b3b251b051) = box19941_25_gram102_run0 :=
  box19941_25_gram102_run0_eq

private def box19941_25_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram102_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram102_left : Option (Grid 12) := box19941_25_gram102_leftRows.map Grid.ofRows
private theorem box19941_25_gram102_left_eq : splitChild? row19941Orientation.signs box19941_25_gram102_run0 0 0 4 11 (38475957199675) false = box19941_25_gram102_left := by decide +kernel

private def box19941_25_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram102_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram102_right : Option (Grid 12) := box19941_25_gram102_rightRows.map Grid.ofRows
private theorem box19941_25_gram102_right_eq : splitChild? row19941Orientation.signs box19941_25_gram102_run0 0 0 4 11 (38475957199675) true = box19941_25_gram102_right := by decide +kernel

private def box19941_25_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram102_left.bind (run row19941Orientation.signs 32 0x61b460b4b67184b064b021306120321060b4b0732153b652605270b1b671b251503164b021306120321060b4b0732153605270b1b67153415031403121306120321043ba60b4b7a3b0732153b6526052b671a3415341321043baa3b4b7a321534351a3415341403174ba43baa2b5a5b4a1b454b143b1))).map Grid.toRows)
private def box19941_25_gram103_run0 : Option (Grid 12) := box19941_25_gram103_run0Rows.map Grid.ofRows
private theorem box19941_25_gram103_run0_eq : (box19941_25_gram102_left.bind (run row19941Orientation.signs 32 0x61b460b4b67184b064b021306120321060b4b0732153b652605270b1b671b251503164b021306120321060b4b0732153605270b1b67153415031403121306120321043ba60b4b7a3b0732153b6526052b671a3415341321043baa3b4b7a321534351a3415341403174ba43baa2b5a5b4a1b454b143b1)) = box19941_25_gram103_run0 := by decide +kernel

private def box19941_25_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram103_run0.bind (run row19941Orientation.signs 27 0x61b460b4b67184b064b021306120321060b4b0732153b652605270b1b671b251503164b021306120321060b4b0732153605270b1b671))).map Grid.toRows)
private def box19941_25_gram103_run32 : Option (Grid 12) := box19941_25_gram103_run32Rows.map Grid.ofRows
private theorem box19941_25_gram103_run32_eq : (box19941_25_gram103_run0.bind (run row19941Orientation.signs 27 0x61b460b4b67184b064b021306120321060b4b0732153b652605270b1b671b251503164b021306120321060b4b0732153605270b1b671)) = box19941_25_gram103_run32 := by decide +kernel

private theorem box19941_25_gram103_run : box19941_25_gram102_left.bind (run row19941Orientation.signs 59 0x61b460b4b67184b064b021306120321060b4b0732153b652605270b1b671b251503164b021306120321060b4b0732153605270b1b67153415031403121306120321043ba60b4b7a3b0732153b6526052b671a3415341321043baa3b4b7a321534351a3415341403174ba43baa2b5a5b4a1b454b143b1) = box19941_25_gram103_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x61b460b4b67184b064b021306120321060b4b0732153b652605270b1b671b251503164b021306120321060b4b0732153605270b1b67153415031403121306120321043ba60b4b7a3b0732153b6526052b671a3415341321043baa3b4b7a321534351a3415341403174ba43baa2b5a5b4a1b454b143b1 box19941_25_gram103_run0_eq (box19941_25_gram103_run32_eq)

private def box19941_25_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram103_run32 0 0 1 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram103_left : Option (Grid 12) := box19941_25_gram103_leftRows.map Grid.ofRows
private theorem box19941_25_gram103_left_eq : splitChild? row19941Orientation.signs box19941_25_gram103_run32 0 0 1 11 (66828389321169) false = box19941_25_gram103_left := by decide +kernel

private def box19941_25_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram103_run32 0 0 1 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram103_right : Option (Grid 12) := box19941_25_gram103_rightRows.map Grid.ofRows
private theorem box19941_25_gram103_right_eq : splitChild? row19941Orientation.signs box19941_25_gram103_run32 0 0 1 11 (66828389321169) true = box19941_25_gram103_right := by decide +kernel

private def box19941_25_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram103_left.bind (run row19941Orientation.signs 32 0x43104096907660b490849764b654b05480a35062b65260526532b251a3419041a8b084b064b0b6806350215074306520632053103210a0b460b48694918484b3a0b380b370b32153a043b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210))).map Grid.toRows)
private def box19941_25_gram104_run0 : Option (Grid 12) := box19941_25_gram104_run0Rows.map Grid.ofRows
private theorem box19941_25_gram104_run0_eq : (box19941_25_gram103_left.bind (run row19941Orientation.signs 32 0x43104096907660b490849764b654b05480a35062b65260526532b251a3419041a8b084b064b0b6806350215074306520632053103210a0b460b48694918484b3a0b380b370b32153a043b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210)) = box19941_25_gram104_run0 := by decide +kernel

private def box19941_25_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram104_run0.bind (run row19941Orientation.signs 21 0x43104096907660b490849764b654b05480a35062b65260526532b251a3419041a8b084b064b0b6806350))).map Grid.toRows)
private def box19941_25_gram104_run32 : Option (Grid 12) := box19941_25_gram104_run32Rows.map Grid.ofRows
private theorem box19941_25_gram104_run32_eq : (box19941_25_gram104_run0.bind (run row19941Orientation.signs 21 0x43104096907660b490849764b654b05480a35062b65260526532b251a3419041a8b084b064b0b6806350)) = box19941_25_gram104_run32 := by decide +kernel

private theorem box19941_25_gram104_run : box19941_25_gram103_left.bind (run row19941Orientation.signs 53 0x43104096907660b490849764b654b05480a35062b65260526532b251a3419041a8b084b064b0b6806350215074306520632053103210a0b460b48694918484b3a0b380b370b32153a043b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210) = box19941_25_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x43104096907660b490849764b654b05480a35062b65260526532b251a3419041a8b084b064b0b6806350215074306520632053103210a0b460b48694918484b3a0b380b370b32153a043b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210 box19941_25_gram104_run0_eq (box19941_25_gram104_run32_eq)

def box19941_25_gram104 : Tree 12 := .close 53 0x43104096907660b490849764b654b05480a35062b65260526532b251a3419041a8b084b064b0b6806350215074306520632053103210a0b460b48694918484b3a0b380b370b32153a043b6526052653264b154b143b150b140b1b671b251b051b0312130632061203210
private theorem box19941_25_gram104_checked : box19941_25_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram103_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram104_run (by decide +kernel)

private def box19941_25_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram103_right.bind (run row19941Orientation.signs 32 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b0213063206120321043bab6a760b4a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a34153414031a5b4a1b4a8b3a1b3b07354b143b170b150b1b051b731))).map Grid.toRows)
private def box19941_25_gram105_run0 : Option (Grid 12) := box19941_25_gram105_run0Rows.map Grid.ofRows
private theorem box19941_25_gram105_run0_eq : (box19941_25_gram103_right.bind (run row19941Orientation.signs 32 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b0213063206120321043bab6a760b4a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a34153414031a5b4a1b4a8b3a1b3b07354b143b170b150b1b051b731)) = box19941_25_gram105_run0 := by decide +kernel

private def box19941_25_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram105_run0.bind (run row19941Orientation.signs 32 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b02130))).map Grid.toRows)
private def box19941_25_gram105_run32 : Option (Grid 12) := box19941_25_gram105_run32Rows.map Grid.ofRows
private theorem box19941_25_gram105_run32_eq : (box19941_25_gram105_run0.bind (run row19941Orientation.signs 32 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b02130)) = box19941_25_gram105_run32 := by decide +kernel

private def box19941_25_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram105_run32.bind (run row19941Orientation.signs 27 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a25350626052653253419041))).map Grid.toRows)
private def box19941_25_gram105_run64 : Option (Grid 12) := box19941_25_gram105_run64Rows.map Grid.ofRows
private theorem box19941_25_gram105_run64_eq : (box19941_25_gram105_run32.bind (run row19941Orientation.signs 27 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a25350626052653253419041)) = box19941_25_gram105_run64 := by decide +kernel

private theorem box19941_25_gram105_run : box19941_25_gram103_right.bind (run row19941Orientation.signs 91 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b0213063206120321043bab6a760b4a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a34153414031a5b4a1b4a8b3a1b3b07354b143b170b150b1b051b731) = box19941_25_gram105_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b0213063206120321043bab6a760b4a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a34153414031a5b4a1b4a8b3a1b3b07354b143b170b150b1b051b731 box19941_25_gram105_run0_eq (run_from_eq row19941Orientation.signs 32 27 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b02130 box19941_25_gram105_run32_eq (box19941_25_gram105_run64_eq))

def box19941_25_gram105 : Tree 12 := .close 91 0x84b08490409880949084b054b0a380a3906250626052a051503184b06520928660b4869482a3b0a380a3a253506260526532534190415031403184b064b0b6806320321043bab6a760b486949184a8b3a1b3a0b3b7a380a3b0732153a04360526532b671a671a051a34153415031403184b064b0213063206120321043bab6a760b4a8b3a1b3b7a380a32153a043605250b1b671a6714351a051a34153414031a5b4a1b4a8b3a1b3b07354b143b170b150b1b051b731
private theorem box19941_25_gram105_checked : box19941_25_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram105_run (by decide +kernel)

def box19941_25_gram103 : Tree 12 := .split 59 0x61b460b4b67184b064b021306120321060b4b0732153b652605270b1b671b251503164b021306120321060b4b0732153605270b1b67153415031403121306120321043ba60b4b7a3b0732153b6526052b671a3415341321043baa3b4b7a321534351a3415341403174ba43baa2b5a5b4a1b454b143b1 1 11 (66828389321169) box19941_25_gram104 box19941_25_gram105
private theorem box19941_25_gram103_checked : box19941_25_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram103_run box19941_25_gram103_left_eq box19941_25_gram103_right_eq box19941_25_gram104_checked box19941_25_gram105_checked

private theorem box19941_25_gram106_run : box19941_25_gram102_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram102_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram102_right

private def box19941_25_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram102_right 0 0 1 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram106_left : Option (Grid 12) := box19941_25_gram106_leftRows.map Grid.ofRows
private theorem box19941_25_gram106_left_eq : splitChild? row19941Orientation.signs box19941_25_gram102_right 0 0 1 11 (66828389321169) false = box19941_25_gram106_left := by decide +kernel

private def box19941_25_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram102_right 0 0 1 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram106_right : Option (Grid 12) := box19941_25_gram106_rightRows.map Grid.ofRows
private theorem box19941_25_gram106_right_eq : splitChild? row19941Orientation.signs box19941_25_gram102_right 0 0 1 11 (66828389321169) true = box19941_25_gram106_right := by decide +kernel

private def box19941_25_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram106_left.bind (run row19941Orientation.signs 30 0xb651b64161b0b6808640654061b460b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_25_gram107_run0 : Option (Grid 12) := box19941_25_gram107_run0Rows.map Grid.ofRows
private theorem box19941_25_gram107_run0_eq : (box19941_25_gram106_left.bind (run row19941Orientation.signs 30 0xb651b64161b0b6808640654061b460b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031)) = box19941_25_gram107_run0 := by decide +kernel

private theorem box19941_25_gram107_run : box19941_25_gram106_left.bind (run row19941Orientation.signs 30 0xb651b64161b0b6808640654061b460b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031) = box19941_25_gram107_run0 :=
  box19941_25_gram107_run0_eq

def box19941_25_gram107 : Tree 12 := .close 30 0xb651b64161b0b6808640654061b460b48694b65260526532b671635184b064b061b0b24042b580b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_25_gram107_checked : box19941_25_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram107_run (by decide +kernel)

private def box19941_25_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram106_right.bind (run row19941Orientation.signs 32 0xb6a760b4b671a051a341a6306320612060b4a8b36052a3b1a0b150b140b1b6714351a0516120a5b4a1b460b4b073b652605254b170b150b140b1b671b051b731))).map Grid.toRows)
private def box19941_25_gram108_run0 : Option (Grid 12) := box19941_25_gram108_run0Rows.map Grid.ofRows
private theorem box19941_25_gram108_run0_eq : (box19941_25_gram106_right.bind (run row19941Orientation.signs 32 0xb6a760b4b671a051a341a6306320612060b4a8b36052a3b1a0b150b140b1b6714351a0516120a5b4a1b460b4b073b652605254b170b150b140b1b671b051b731)) = box19941_25_gram108_run0 := by decide +kernel

private theorem box19941_25_gram108_run : box19941_25_gram106_right.bind (run row19941Orientation.signs 32 0xb6a760b4b671a051a341a6306320612060b4a8b36052a3b1a0b150b140b1b6714351a0516120a5b4a1b460b4b073b652605254b170b150b140b1b671b051b731) = box19941_25_gram108_run0 :=
  box19941_25_gram108_run0_eq

private def box19941_25_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram108_run0 0 0 3 11 (-123533253564158) false).map Grid.toRows)
private def box19941_25_gram108_left : Option (Grid 12) := box19941_25_gram108_leftRows.map Grid.ofRows
private theorem box19941_25_gram108_left_eq : splitChild? row19941Orientation.signs box19941_25_gram108_run0 0 0 3 11 (-123533253564158) false = box19941_25_gram108_left := by decide +kernel

private def box19941_25_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram108_run0 0 0 3 11 (-123533253564158) true).map Grid.toRows)
private def box19941_25_gram108_right : Option (Grid 12) := box19941_25_gram108_rightRows.map Grid.ofRows
private theorem box19941_25_gram108_right_eq : splitChild? row19941Orientation.signs box19941_25_gram108_run0 0 0 3 11 (-123533253564158) true = box19941_25_gram108_right := by decide +kernel

private def box19941_25_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram108_left.bind (run row19941Orientation.signs 32 0xb8418490813080949062927197617261618061b460b48694918480a372536052653263b19781a051904184b064b0b6806180b6a7a0b48694918480a371838173605250b140b1534184b064b0a63043bab6a7a0b460b4a8b387b381b380a3b0736532a3b1a0b1b671b731b031a6306120))).map Grid.toRows)
private def box19941_25_gram109_run0 : Option (Grid 12) := box19941_25_gram109_run0Rows.map Grid.ofRows
private theorem box19941_25_gram109_run0_eq : (box19941_25_gram108_left.bind (run row19941Orientation.signs 32 0xb8418490813080949062927197617261618061b460b48694918480a372536052653263b19781a051904184b064b0b6806180b6a7a0b48694918480a371838173605250b140b1534184b064b0a63043bab6a7a0b460b4a8b387b381b380a3b0736532a3b1a0b1b671b731b031a6306120)) = box19941_25_gram109_run0 := by decide +kernel

private def box19941_25_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram109_run0.bind (run row19941Orientation.signs 24 0xb8418490813080949062927197617261618061b460b48694918480a372536052653263b19781a051904184b064b0b680))).map Grid.toRows)
private def box19941_25_gram109_run32 : Option (Grid 12) := box19941_25_gram109_run32Rows.map Grid.ofRows
private theorem box19941_25_gram109_run32_eq : (box19941_25_gram109_run0.bind (run row19941Orientation.signs 24 0xb8418490813080949062927197617261618061b460b48694918480a372536052653263b19781a051904184b064b0b680)) = box19941_25_gram109_run32 := by decide +kernel

private theorem box19941_25_gram109_run : box19941_25_gram108_left.bind (run row19941Orientation.signs 56 0xb8418490813080949062927197617261618061b460b48694918480a372536052653263b19781a051904184b064b0b6806180b6a7a0b48694918480a371838173605250b140b1534184b064b0a63043bab6a7a0b460b4a8b387b381b380a3b0736532a3b1a0b1b671b731b031a6306120) = box19941_25_gram109_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xb8418490813080949062927197617261618061b460b48694918480a372536052653263b19781a051904184b064b0b6806180b6a7a0b48694918480a371838173605250b140b1534184b064b0a63043bab6a7a0b460b4a8b387b381b380a3b0736532a3b1a0b1b671b731b031a6306120 box19941_25_gram109_run0_eq (box19941_25_gram109_run32_eq)

def box19941_25_gram109 : Tree 12 := .close 56 0xb8418490813080949062927197617261618061b460b48694918480a372536052653263b19781a051904184b064b0b6806180b6a7a0b48694918480a371838173605250b140b1534184b064b0a63043bab6a7a0b460b4a8b387b381b380a3b0736532a3b1a0b1b671b731b031a6306120
private theorem box19941_25_gram109_checked : box19941_25_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram109_run (by decide +kernel)

private def box19941_25_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram108_right.bind (run row19941Orientation.signs 18 0x6532635161b0b6a06540a630a0b460b46052653250b140b1b671b03164b0632061203210))).map Grid.toRows)
private def box19941_25_gram110_run0 : Option (Grid 12) := box19941_25_gram110_run0Rows.map Grid.ofRows
private theorem box19941_25_gram110_run0_eq : (box19941_25_gram108_right.bind (run row19941Orientation.signs 18 0x6532635161b0b6a06540a630a0b460b46052653250b140b1b671b03164b0632061203210)) = box19941_25_gram110_run0 := by decide +kernel

private theorem box19941_25_gram110_run : box19941_25_gram108_right.bind (run row19941Orientation.signs 18 0x6532635161b0b6a06540a630a0b460b46052653250b140b1b671b03164b0632061203210) = box19941_25_gram110_run0 :=
  box19941_25_gram110_run0_eq

def box19941_25_gram110 : Tree 12 := .close 18 0x6532635161b0b6a06540a630a0b460b46052653250b140b1b671b03164b0632061203210
private theorem box19941_25_gram110_checked : box19941_25_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram110_run (by decide +kernel)

def box19941_25_gram108 : Tree 12 := .split 32 0xb6a760b4b671a051a341a6306320612060b4a8b36052a3b1a0b150b140b1b6714351a0516120a5b4a1b460b4b073b652605254b170b150b140b1b671b051b731 3 11 (-123533253564158) box19941_25_gram109 box19941_25_gram110
private theorem box19941_25_gram108_checked : box19941_25_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram106_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram108_run box19941_25_gram108_left_eq box19941_25_gram108_right_eq box19941_25_gram109_checked box19941_25_gram110_checked

def box19941_25_gram106 : Tree 12 := .split 0 0x0 1 11 (66828389321169) box19941_25_gram107 box19941_25_gram108
private theorem box19941_25_gram106_checked : box19941_25_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram102_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram106_run box19941_25_gram106_left_eq box19941_25_gram106_right_eq box19941_25_gram107_checked box19941_25_gram108_checked

def box19941_25_gram102 : Tree 12 := .split 12 0x65326571632061206153605250b1b073708181b3b251b051 4 11 (38475957199675) box19941_25_gram103 box19941_25_gram106
private theorem box19941_25_gram102_checked : box19941_25_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram100_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram102_run box19941_25_gram102_left_eq box19941_25_gram102_right_eq box19941_25_gram103_checked box19941_25_gram106_checked

def box19941_25_gram100 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (61157902896870) box19941_25_gram101 box19941_25_gram102
theorem box19941_25_gram100_checked : box19941_25_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram100_run box19941_25_gram100_left_eq box19941_25_gram100_right_eq box19941_25_gram101_checked box19941_25_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

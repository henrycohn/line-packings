module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram306_run : box17503_8_gram272_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram272_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram272_right

private def box17503_8_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram272_right 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram306_left : Option (Grid 11) := box17503_8_gram306_leftRows.map Grid.ofRows
private theorem box17503_8_gram306_left_eq : splitChild? row17503Orientation.signs box17503_8_gram272_right 0 0 1 8 (173611780115567) false = box17503_8_gram306_left := by decide +kernel

private def box17503_8_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram272_right 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram306_right : Option (Grid 11) := box17503_8_gram306_rightRows.map Grid.ofRows
private theorem box17503_8_gram306_right_eq : splitChild? row17503Orientation.signs box17503_8_gram272_right 0 0 1 8 (173611780115567) true = box17503_8_gram306_right := by decide +kernel

private def box17503_8_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram306_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_8_gram307_run0 : Option (Grid 11) := box17503_8_gram307_run0Rows.map Grid.ofRows
private theorem box17503_8_gram307_run0_eq : (box17503_8_gram306_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_8_gram307_run0 := by decide +kernel

private theorem box17503_8_gram307_run : box17503_8_gram306_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_8_gram307_run0 :=
  box17503_8_gram307_run0_eq

private def box17503_8_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram307_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram307_left : Option (Grid 11) := box17503_8_gram307_leftRows.map Grid.ofRows
private theorem box17503_8_gram307_left_eq : splitChild? row17503Orientation.signs box17503_8_gram307_run0 0 0 1 10 (84480884863232) false = box17503_8_gram307_left := by decide +kernel

private def box17503_8_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram307_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram307_right : Option (Grid 11) := box17503_8_gram307_rightRows.map Grid.ofRows
private theorem box17503_8_gram307_right_eq : splitChild? row17503Orientation.signs box17503_8_gram307_run0 0 0 1 10 (84480884863232) true = box17503_8_gram307_right := by decide +kernel

private def box17503_8_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram307_left.bind (run row17503Orientation.signs 3 0xa031a381a371))).map Grid.toRows)
private def box17503_8_gram308_run0 : Option (Grid 11) := box17503_8_gram308_run0Rows.map Grid.ofRows
private theorem box17503_8_gram308_run0_eq : (box17503_8_gram307_left.bind (run row17503Orientation.signs 3 0xa031a381a371)) = box17503_8_gram308_run0 := by decide +kernel

private theorem box17503_8_gram308_run : box17503_8_gram307_left.bind (run row17503Orientation.signs 3 0xa031a381a371) = box17503_8_gram308_run0 :=
  box17503_8_gram308_run0_eq

private def box17503_8_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram308_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram308_left : Option (Grid 11) := box17503_8_gram308_leftRows.map Grid.ofRows
private theorem box17503_8_gram308_left_eq : splitChild? row17503Orientation.signs box17503_8_gram308_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram308_left := by decide +kernel

private def box17503_8_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram308_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram308_right : Option (Grid 11) := box17503_8_gram308_rightRows.map Grid.ofRows
private theorem box17503_8_gram308_right_eq : splitChild? row17503Orientation.signs box17503_8_gram308_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram308_right := by decide +kernel

private def box17503_8_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram308_left.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a850a882a5918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram309_run0 : Option (Grid 11) := box17503_8_gram309_run0Rows.map Grid.ofRows
private theorem box17503_8_gram309_run0_eq : (box17503_8_gram308_left.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a850a882a5918487a384a140a1a381a081)) = box17503_8_gram309_run0 := by decide +kernel

private def box17503_8_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram309_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a8))).map Grid.toRows)
private def box17503_8_gram309_run8 : Option (Grid 11) := box17503_8_gram309_run8Rows.map Grid.ofRows
private theorem box17503_8_gram309_run8_eq : (box17503_8_gram309_run0.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a8)) = box17503_8_gram309_run8 := by decide +kernel

private def box17503_8_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram309_run8.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a8))).map Grid.toRows)
private def box17503_8_gram309_run16 : Option (Grid 11) := box17503_8_gram309_run16Rows.map Grid.ofRows
private theorem box17503_8_gram309_run16_eq : (box17503_8_gram309_run8.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a8)) = box17503_8_gram309_run16 := by decide +kernel

private def box17503_8_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram309_run16.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a285))).map Grid.toRows)
private def box17503_8_gram309_run24 : Option (Grid 11) := box17503_8_gram309_run24Rows.map Grid.ofRows
private theorem box17503_8_gram309_run24_eq : (box17503_8_gram309_run16.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a285)) = box17503_8_gram309_run24 := by decide +kernel

private def box17503_8_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram309_run24.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a03210))).map Grid.toRows)
private def box17503_8_gram309_run32 : Option (Grid 11) := box17503_8_gram309_run32Rows.map Grid.ofRows
private theorem box17503_8_gram309_run32_eq : (box17503_8_gram309_run24.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a03210)) = box17503_8_gram309_run32 := by decide +kernel

private def box17503_8_gram309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram309_run32.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285))).map Grid.toRows)
private def box17503_8_gram309_run40 : Option (Grid 11) := box17503_8_gram309_run40Rows.map Grid.ofRows
private theorem box17503_8_gram309_run40_eq : (box17503_8_gram309_run32.bind (run row17503Orientation.signs 8 0xa092a0529052a94290a1a941a241924121a042989276a285)) = box17503_8_gram309_run40 := by decide +kernel

private def box17503_8_gram309_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram309_run40.bind (run row17503Orientation.signs 4 0xa092a0529052a942))).map Grid.toRows)
private def box17503_8_gram309_run48 : Option (Grid 11) := box17503_8_gram309_run48Rows.map Grid.ofRows
private theorem box17503_8_gram309_run48_eq : (box17503_8_gram309_run40.bind (run row17503Orientation.signs 4 0xa092a0529052a942)) = box17503_8_gram309_run48 := by decide +kernel

private theorem box17503_8_gram309_run : box17503_8_gram308_left.bind (run row17503Orientation.signs 52 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a850a882a5918487a384a140a1a381a081) = box17503_8_gram309_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a850a882a5918487a384a140a1a381a081 box17503_8_gram309_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a8 box17503_8_gram309_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a8 box17503_8_gram309_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a285 box17503_8_gram309_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a03210 box17503_8_gram309_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa092a0529052a94290a1a941a241924121a042989276a285 box17503_8_gram309_run40_eq (box17503_8_gram309_run48_eq))))))

def box17503_8_gram309 : Tree 11 := .close 52 0xa092a0529052a94290a1a941a241924121a042989276a285924391a292a172a142a182a021a0321042989276a2857251425182a021a0a28582a097a475a174a154a17481a25151a85187938487a1a98143819041512075a850a882a5918487a384a140a1a381a081
private theorem box17503_8_gram309_checked : box17503_8_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram308_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram309_run (by decide +kernel)

private def box17503_8_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram308_right.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1a981748153a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_8_gram310_run0 : Option (Grid 11) := box17503_8_gram310_run0Rows.map Grid.ofRows
private theorem box17503_8_gram310_run0_eq : (box17503_8_gram308_right.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1a981748153a8918487a384a1a381a081)) = box17503_8_gram310_run0 := by decide +kernel

private def box17503_8_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram310_run0.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1))).map Grid.toRows)
private def box17503_8_gram310_run8 : Option (Grid 11) := box17503_8_gram310_run8Rows.map Grid.ofRows
private theorem box17503_8_gram310_run8_eq : (box17503_8_gram310_run0.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1)) = box17503_8_gram310_run8 := by decide +kernel

private def box17503_8_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram310_run8.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728575a192a182a042a021a0a28582a0))).map Grid.toRows)
private def box17503_8_gram310_run16 : Option (Grid 11) := box17503_8_gram310_run16Rows.map Grid.ofRows
private theorem box17503_8_gram310_run16_eq : (box17503_8_gram310_run8.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728575a192a182a042a021a0a28582a0)) = box17503_8_gram310_run16 := by decide +kernel

private def box17503_8_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram310_run16.bind (run row17503Orientation.signs 5 0xa24121a042989276a285))).map Grid.toRows)
private def box17503_8_gram310_run24 : Option (Grid 11) := box17503_8_gram310_run24Rows.map Grid.ofRows
private theorem box17503_8_gram310_run24_eq : (box17503_8_gram310_run16.bind (run row17503Orientation.signs 5 0xa24121a042989276a285)) = box17503_8_gram310_run24 := by decide +kernel

private theorem box17503_8_gram310_run : box17503_8_gram308_right.bind (run row17503Orientation.signs 29 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1a981748153a8918487a384a1a381a081) = box17503_8_gram310_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1a981748153a8918487a384a1a381a081 box17503_8_gram310_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1 box17503_8_gram310_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa24121a042989276a285728575a192a182a042a021a0a28582a0 box17503_8_gram310_run16_eq (box17503_8_gram310_run24_eq)))

def box17503_8_gram310 : Tree 11 := .close 29 0xa24121a042989276a285728575a192a182a042a021a0a28582a040a1a25151a8a08797a4518387a174a1a981748153a8918487a384a1a381a081
private theorem box17503_8_gram310_checked : box17503_8_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram308_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram310_run (by decide +kernel)

def box17503_8_gram308 : Tree 11 := .split 3 0xa031a381a371 8 10 (-109726581454584) box17503_8_gram309 box17503_8_gram310
private theorem box17503_8_gram308_checked : box17503_8_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram307_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram308_run box17503_8_gram308_left_eq box17503_8_gram308_right_eq box17503_8_gram309_checked box17503_8_gram310_checked

private def box17503_8_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram307_right.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_8_gram311_run0 : Option (Grid 11) := box17503_8_gram311_run0Rows.map Grid.ofRows
private theorem box17503_8_gram311_run0_eq : (box17503_8_gram307_right.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_8_gram311_run0 := by decide +kernel

private theorem box17503_8_gram311_run : box17503_8_gram307_right.bind (run row17503Orientation.signs 1 0x51a4) = box17503_8_gram311_run0 :=
  box17503_8_gram311_run0_eq

private def box17503_8_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram311_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram311_left : Option (Grid 11) := box17503_8_gram311_leftRows.map Grid.ofRows
private theorem box17503_8_gram311_left_eq : splitChild? row17503Orientation.signs box17503_8_gram311_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram311_left := by decide +kernel

private def box17503_8_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram311_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram311_right : Option (Grid 11) := box17503_8_gram311_rightRows.map Grid.ofRows
private theorem box17503_8_gram311_right_eq : splitChild? row17503Orientation.signs box17503_8_gram311_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram311_right := by decide +kernel

private def box17503_8_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram311_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_8_gram312_run0 : Option (Grid 11) := box17503_8_gram312_run0Rows.map Grid.ofRows
private theorem box17503_8_gram312_run0_eq : (box17503_8_gram311_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_8_gram312_run0 := by decide +kernel

private theorem box17503_8_gram312_run : box17503_8_gram311_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_8_gram312_run0 :=
  box17503_8_gram312_run0_eq

private def box17503_8_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram312_run0 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram312_left : Option (Grid 11) := box17503_8_gram312_leftRows.map Grid.ofRows
private theorem box17503_8_gram312_left_eq : splitChild? row17503Orientation.signs box17503_8_gram312_run0 0 0 1 8 (161374410411196) false = box17503_8_gram312_left := by decide +kernel

private def box17503_8_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram312_run0 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram312_right : Option (Grid 11) := box17503_8_gram312_rightRows.map Grid.ofRows
private theorem box17503_8_gram312_right_eq : splitChild? row17503Orientation.signs box17503_8_gram312_run0 0 0 1 8 (161374410411196) true = box17503_8_gram312_right := by decide +kernel

private def box17503_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram312_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram313_run0 : Option (Grid 11) := box17503_8_gram313_run0Rows.map Grid.ofRows
private theorem box17503_8_gram313_run0_eq : (box17503_8_gram312_left.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a981a251215051a850a8918484a1a0818031)) = box17503_8_gram313_run0 := by decide +kernel

private def box17503_8_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram313_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a981))).map Grid.toRows)
private def box17503_8_gram313_run8 : Option (Grid 11) := box17503_8_gram313_run8Rows.map Grid.ofRows
private theorem box17503_8_gram313_run8_eq : (box17503_8_gram313_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a981)) = box17503_8_gram313_run8 := by decide +kernel

private theorem box17503_8_gram313_run : box17503_8_gram312_left.bind (run row17503Orientation.signs 14 0x512021a9927697a172a1a981a251215051a850a8918484a1a0818031) = box17503_8_gram313_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a172a1a981a251215051a850a8918484a1a0818031 box17503_8_gram313_run0_eq (box17503_8_gram313_run8_eq)

def box17503_8_gram313 : Tree 11 := .close 14 0x512021a9927697a172a1a981a251215051a850a8918484a1a0818031
private theorem box17503_8_gram313_checked : box17503_8_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram312_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram313_run (by decide +kernel)

private def box17503_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram312_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a890a4918487a384a140a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram314_run0 : Option (Grid 11) := box17503_8_gram314_run0Rows.map Grid.ofRows
private theorem box17503_8_gram314_run0_eq : (box17503_8_gram312_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a890a4918487a384a140a1a381a0818031)) = box17503_8_gram314_run0 := by decide +kernel

private def box17503_8_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram314_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a8))).map Grid.toRows)
private def box17503_8_gram314_run8 : Option (Grid 11) := box17503_8_gram314_run8Rows.map Grid.ofRows
private theorem box17503_8_gram314_run8_eq : (box17503_8_gram314_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a8)) = box17503_8_gram314_run8 := by decide +kernel

private def box17503_8_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram314_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8))).map Grid.toRows)
private def box17503_8_gram314_run16 : Option (Grid 11) := box17503_8_gram314_run16Rows.map Grid.ofRows
private theorem box17503_8_gram314_run16_eq : (box17503_8_gram314_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8)) = box17503_8_gram314_run16 := by decide +kernel

private def box17503_8_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram314_run16.bind (run row17503Orientation.signs 7 0x8094409390a2905292a1a25121a0))).map Grid.toRows)
private def box17503_8_gram314_run24 : Option (Grid 11) := box17503_8_gram314_run24Rows.map Grid.ofRows
private theorem box17503_8_gram314_run24_eq : (box17503_8_gram314_run16.bind (run row17503Orientation.signs 7 0x8094409390a2905292a1a25121a0)) = box17503_8_gram314_run24 := by decide +kernel

private theorem box17503_8_gram314_run : box17503_8_gram312_right.bind (run row17503Orientation.signs 31 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a890a4918487a384a140a1a381a0818031) = box17503_8_gram314_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a890a4918487a384a140a1a381a0818031 box17503_8_gram314_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a8 box17503_8_gram314_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8 box17503_8_gram314_run16_eq (box17503_8_gram314_run24_eq)))

def box17503_8_gram314 : Tree 11 := .close 31 0x8094409390a2905292a1a25121a0927697a1a2517251a980215075a851a8908487a190a193814381a941512050a890a4918487a384a140a1a381a0818031
private theorem box17503_8_gram314_checked : box17503_8_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram312_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram314_run (by decide +kernel)

def box17503_8_gram312 : Tree 11 := .split 2 0xa031a381 1 8 (161374410411196) box17503_8_gram313 box17503_8_gram314
private theorem box17503_8_gram312_checked : box17503_8_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram311_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram312_run box17503_8_gram312_left_eq box17503_8_gram312_right_eq box17503_8_gram313_checked box17503_8_gram314_checked

private def box17503_8_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram311_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1a981a081a25151a89184a08384a1a381))).map Grid.toRows)
private def box17503_8_gram315_run0 : Option (Grid 11) := box17503_8_gram315_run0Rows.map Grid.ofRows
private theorem box17503_8_gram315_run0_eq : (box17503_8_gram311_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1a981a081a25151a89184a08384a1a381)) = box17503_8_gram315_run0 := by decide +kernel

private def box17503_8_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram315_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1))).map Grid.toRows)
private def box17503_8_gram315_run8 : Option (Grid 11) := box17503_8_gram315_run8Rows.map Grid.ofRows
private theorem box17503_8_gram315_run8_eq : (box17503_8_gram315_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1)) = box17503_8_gram315_run8 := by decide +kernel

private def box17503_8_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram315_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram315_run16 : Option (Grid 11) := box17503_8_gram315_run16Rows.map Grid.ofRows
private theorem box17503_8_gram315_run16_eq : (box17503_8_gram315_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a285)) = box17503_8_gram315_run16 := by decide +kernel

private def box17503_8_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram315_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a2))).map Grid.toRows)
private def box17503_8_gram315_run24 : Option (Grid 11) := box17503_8_gram315_run24Rows.map Grid.ofRows
private theorem box17503_8_gram315_run24_eq : (box17503_8_gram315_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94191a2)) = box17503_8_gram315_run24 := by decide +kernel

private def box17503_8_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram315_run24.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_8_gram315_run32 : Option (Grid 11) := box17503_8_gram315_run32Rows.map Grid.ofRows
private theorem box17503_8_gram315_run32_eq : (box17503_8_gram315_run24.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_8_gram315_run32 := by decide +kernel

private theorem box17503_8_gram315_run : box17503_8_gram311_right.bind (run row17503Orientation.signs 33 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1a981a081a25151a89184a08384a1a381) = box17503_8_gram315_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1a981a081a25151a89184a08384a1a381 box17503_8_gram315_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1 box17503_8_gram315_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a285 box17503_8_gram315_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276976297a192a1a94191a2 box17503_8_gram315_run24_eq (box17503_8_gram315_run32_eq))))

def box17503_8_gram315 : Tree 11 := .close 33 0x21a7219772969276976297a192a1a94191a29276a28572a182a021a0a28582a0a28597a474a182a0a285745182a075a154a1a981a081a25151a89184a08384a1a381
private theorem box17503_8_gram315_checked : box17503_8_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram311_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram315_run (by decide +kernel)

def box17503_8_gram311 : Tree 11 := .split 1 0x51a4 8 10 (-109726581454584) box17503_8_gram312 box17503_8_gram315
private theorem box17503_8_gram311_checked : box17503_8_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram307_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram311_run box17503_8_gram311_left_eq box17503_8_gram311_right_eq box17503_8_gram312_checked box17503_8_gram315_checked

def box17503_8_gram307 : Tree 11 := .split 1 0x8031 1 10 (84480884863232) box17503_8_gram308 box17503_8_gram311
private theorem box17503_8_gram307_checked : box17503_8_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram306_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram307_run box17503_8_gram307_left_eq box17503_8_gram307_right_eq box17503_8_gram308_checked box17503_8_gram311_checked

private def box17503_8_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram306_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_8_gram316_run0 : Option (Grid 11) := box17503_8_gram316_run0Rows.map Grid.ofRows
private theorem box17503_8_gram316_run0_eq : (box17503_8_gram306_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_8_gram316_run0 := by decide +kernel

private theorem box17503_8_gram316_run : box17503_8_gram306_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_8_gram316_run0 :=
  box17503_8_gram316_run0_eq

private def box17503_8_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram316_run0 0 0 1 10 (84480884863232) false).map Grid.toRows)
private def box17503_8_gram316_left : Option (Grid 11) := box17503_8_gram316_leftRows.map Grid.ofRows
private theorem box17503_8_gram316_left_eq : splitChild? row17503Orientation.signs box17503_8_gram316_run0 0 0 1 10 (84480884863232) false = box17503_8_gram316_left := by decide +kernel

private def box17503_8_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram316_run0 0 0 1 10 (84480884863232) true).map Grid.toRows)
private def box17503_8_gram316_right : Option (Grid 11) := box17503_8_gram316_rightRows.map Grid.ofRows
private theorem box17503_8_gram316_right_eq : splitChild? row17503Orientation.signs box17503_8_gram316_run0 0 0 1 10 (84480884863232) true = box17503_8_gram316_right := by decide +kernel

private def box17503_8_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram316_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_8_gram317_run0 : Option (Grid 11) := box17503_8_gram317_run0Rows.map Grid.ofRows
private theorem box17503_8_gram317_run0_eq : (box17503_8_gram316_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_8_gram317_run0 := by decide +kernel

private theorem box17503_8_gram317_run : box17503_8_gram316_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_8_gram317_run0 :=
  box17503_8_gram317_run0_eq

private def box17503_8_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram317_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram317_left : Option (Grid 11) := box17503_8_gram317_leftRows.map Grid.ofRows
private theorem box17503_8_gram317_left_eq : splitChild? row17503Orientation.signs box17503_8_gram317_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram317_left := by decide +kernel

private def box17503_8_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram317_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram317_right : Option (Grid 11) := box17503_8_gram317_rightRows.map Grid.ofRows
private theorem box17503_8_gram317_right_eq : splitChild? row17503Orientation.signs box17503_8_gram317_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram317_right := by decide +kernel

private def box17503_8_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram317_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1))).map Grid.toRows)
private def box17503_8_gram318_run0 : Option (Grid 11) := box17503_8_gram318_run0Rows.map Grid.ofRows
private theorem box17503_8_gram318_run0_eq : (box17503_8_gram317_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1)) = box17503_8_gram318_run0 := by decide +kernel

private theorem box17503_8_gram318_run : box17503_8_gram317_left.bind (run row17503Orientation.signs 5 0xa04140314381a28584a1) = box17503_8_gram318_run0 :=
  box17503_8_gram318_run0_eq

private def box17503_8_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram318_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram318_left : Option (Grid 11) := box17503_8_gram318_leftRows.map Grid.ofRows
private theorem box17503_8_gram318_left_eq : splitChild? row17503Orientation.signs box17503_8_gram318_run0 0 0 1 8 (185849149819938) false = box17503_8_gram318_left := by decide +kernel

private def box17503_8_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram318_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram318_right : Option (Grid 11) := box17503_8_gram318_rightRows.map Grid.ofRows
private theorem box17503_8_gram318_right_eq : splitChild? row17503Orientation.signs box17503_8_gram318_run0 0 0 1 8 (185849149819938) true = box17503_8_gram318_right := by decide +kernel

private def box17503_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram318_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a25151a8a941512050a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram319_run0 : Option (Grid 11) := box17503_8_gram319_run0Rows.map Grid.ofRows
private theorem box17503_8_gram319_run0_eq : (box17503_8_gram318_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a25151a8a941512050a8918484a1a0818031)) = box17503_8_gram319_run0 := by decide +kernel

private def box17503_8_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram319_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251))).map Grid.toRows)
private def box17503_8_gram319_run8 : Option (Grid 11) := box17503_8_gram319_run8Rows.map Grid.ofRows
private theorem box17503_8_gram319_run8_eq : (box17503_8_gram319_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285725182a021a097a175a1a251)) = box17503_8_gram319_run8 := by decide +kernel

private def box17503_8_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram319_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_8_gram319_run16 : Option (Grid 11) := box17503_8_gram319_run16Rows.map Grid.ofRows
private theorem box17503_8_gram319_run16_eq : (box17503_8_gram319_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_8_gram319_run16 := by decide +kernel

private theorem box17503_8_gram319_run : box17503_8_gram318_left.bind (run row17503Orientation.signs 18 0xa21021a99276a285725182a021a097a175a1a25151a8a941512050a8918484a1a0818031) = box17503_8_gram319_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a285725182a021a097a175a1a25151a8a941512050a8918484a1a0818031 box17503_8_gram319_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a285725182a021a097a175a1a251 box17503_8_gram319_run8_eq (box17503_8_gram319_run16_eq))

def box17503_8_gram319 : Tree 11 := .close 18 0xa21021a99276a285725182a021a097a175a1a25151a8a941512050a8918484a1a0818031
private theorem box17503_8_gram319_checked : box17503_8_gram319.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram318_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram319_run (by decide +kernel)

private def box17503_8_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram318_right.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a891a851a850a8a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram320_run0 : Option (Grid 11) := box17503_8_gram320_run0Rows.map Grid.ofRows
private theorem box17503_8_gram320_run0_eq : (box17503_8_gram318_right.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a891a851a850a8a3814381a08184318031)) = box17503_8_gram320_run0 := by decide +kernel

private def box17503_8_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram320_run0.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a8))).map Grid.toRows)
private def box17503_8_gram320_run8 : Option (Grid 11) := box17503_8_gram320_run8Rows.map Grid.ofRows
private theorem box17503_8_gram320_run8_eq : (box17503_8_gram320_run0.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a8)) = box17503_8_gram320_run8 := by decide +kernel

private def box17503_8_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram320_run8.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a050a875a1a25121a051a851989543))).map Grid.toRows)
private def box17503_8_gram320_run16 : Option (Grid 11) := box17503_8_gram320_run16Rows.map Grid.ofRows
private theorem box17503_8_gram320_run16_eq : (box17503_8_gram320_run8.bind (run row17503Orientation.signs 8 0x512021a99276a251725121a050a875a1a25121a051a851989543)) = box17503_8_gram320_run16 := by decide +kernel

private def box17503_8_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram320_run16.bind (run row17503Orientation.signs 5 0x512021a99276a2517251))).map Grid.toRows)
private def box17503_8_gram320_run24 : Option (Grid 11) := box17503_8_gram320_run24Rows.map Grid.ofRows
private theorem box17503_8_gram320_run24_eq : (box17503_8_gram320_run16.bind (run row17503Orientation.signs 5 0x512021a99276a2517251)) = box17503_8_gram320_run24 := by decide +kernel

private theorem box17503_8_gram320_run : box17503_8_gram318_right.bind (run row17503Orientation.signs 29 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a891a851a850a8a3814381a08184318031) = box17503_8_gram320_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a891a851a850a8a3814381a08184318031 box17503_8_gram320_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a8 box17503_8_gram320_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a99276a251725121a050a875a1a25121a051a851989543 box17503_8_gram320_run16_eq (box17503_8_gram320_run24_eq)))

def box17503_8_gram320 : Tree 11 := .close 29 0x512021a99276a251725121a050a875a1a25121a051a85198954397a154a19381a941a0414031512053a891a851a850a8a3814381a08184318031
private theorem box17503_8_gram320_checked : box17503_8_gram320.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram318_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram320_run (by decide +kernel)

def box17503_8_gram318 : Tree 11 := .split 5 0xa04140314381a28584a1 1 8 (185849149819938) box17503_8_gram319 box17503_8_gram320
private theorem box17503_8_gram318_checked : box17503_8_gram318.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram317_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram318_run box17503_8_gram318_left_eq box17503_8_gram318_right_eq box17503_8_gram319_checked box17503_8_gram320_checked

private def box17503_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram317_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381))).map Grid.toRows)
private def box17503_8_gram321_run0 : Option (Grid 11) := box17503_8_gram321_run0Rows.map Grid.ofRows
private theorem box17503_8_gram321_run0_eq : (box17503_8_gram317_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381)) = box17503_8_gram321_run0 := by decide +kernel

private theorem box17503_8_gram321_run : box17503_8_gram317_right.bind (run row17503Orientation.signs 5 0xa0414031438153a8a381) = box17503_8_gram321_run0 :=
  box17503_8_gram321_run0_eq

private def box17503_8_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram321_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram321_left : Option (Grid 11) := box17503_8_gram321_leftRows.map Grid.ofRows
private theorem box17503_8_gram321_left_eq : splitChild? row17503Orientation.signs box17503_8_gram321_run0 0 0 1 8 (185849149819938) false = box17503_8_gram321_left := by decide +kernel

private def box17503_8_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram321_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram321_right : Option (Grid 11) := box17503_8_gram321_rightRows.map Grid.ofRows
private theorem box17503_8_gram321_right_eq : splitChild? row17503Orientation.signs box17503_8_gram321_run0 0 0 1 8 (185849149819938) true = box17503_8_gram321_right := by decide +kernel

private def box17503_8_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram321_left.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a851a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram322_run0 : Option (Grid 11) := box17503_8_gram322_run0Rows.map Grid.ofRows
private theorem box17503_8_gram322_run0_eq : (box17503_8_gram321_left.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a851a8918487a3518384a1a381a0818031)) = box17503_8_gram322_run0 := by decide +kernel

private def box17503_8_gram322_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram322_run0.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a8))).map Grid.toRows)
private def box17503_8_gram322_run8 : Option (Grid 11) := box17503_8_gram322_run8Rows.map Grid.ofRows
private theorem box17503_8_gram322_run8_eq : (box17503_8_gram322_run0.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a8)) = box17503_8_gram322_run8 := by decide +kernel

private def box17503_8_gram322_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram322_run8.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a097a49384))).map Grid.toRows)
private def box17503_8_gram322_run16 : Option (Grid 11) := box17503_8_gram322_run16Rows.map Grid.ofRows
private theorem box17503_8_gram322_run16_eq : (box17503_8_gram322_run8.bind (run row17503Orientation.signs 8 0x92769285954397a1725182a021a097a49384)) = box17503_8_gram322_run16 := by decide +kernel

private def box17503_8_gram322_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram322_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_8_gram322_run24 : Option (Grid 11) := box17503_8_gram322_run24Rows.map Grid.ofRows
private theorem box17503_8_gram322_run24_eq : (box17503_8_gram322_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_8_gram322_run24 := by decide +kernel

private theorem box17503_8_gram322_run : box17503_8_gram321_left.bind (run row17503Orientation.signs 25 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a851a8918487a3518384a1a381a0818031) = box17503_8_gram322_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a851a8918487a3518384a1a381a0818031 box17503_8_gram322_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a8 box17503_8_gram322_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x92769285954397a1725182a021a097a49384 box17503_8_gram322_run16_eq (box17503_8_gram322_run24_eq)))

def box17503_8_gram322 : Tree 11 := .close 25 0x92769285954397a1725182a021a097a4938475a174a154a1a98174814381a25153a851a8918487a3518384a1a381a0818031
private theorem box17503_8_gram322_checked : box17503_8_gram322.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram321_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram322_run (by decide +kernel)

private def box17503_8_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram321_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram323_run0 : Option (Grid 11) := box17503_8_gram323_run0Rows.map Grid.ofRows
private theorem box17503_8_gram323_run0_eq : (box17503_8_gram321_right.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8918484a1a0818031)) = box17503_8_gram323_run0 := by decide +kernel

private def box17503_8_gram323_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram323_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a25151a897a1a9412150))).map Grid.toRows)
private def box17503_8_gram323_run8 : Option (Grid 11) := box17503_8_gram323_run8Rows.map Grid.ofRows
private theorem box17503_8_gram323_run8_eq : (box17503_8_gram323_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a251725121a075a1a25151a897a1a9412150)) = box17503_8_gram323_run8 := by decide +kernel

private def box17503_8_gram323_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram323_run8.bind (run row17503Orientation.signs 5 0x8051512021a99276a251))).map Grid.toRows)
private def box17503_8_gram323_run16 : Option (Grid 11) := box17503_8_gram323_run16Rows.map Grid.ofRows
private theorem box17503_8_gram323_run16_eq : (box17503_8_gram323_run8.bind (run row17503Orientation.signs 5 0x8051512021a99276a251)) = box17503_8_gram323_run16 := by decide +kernel

private theorem box17503_8_gram323_run : box17503_8_gram321_right.bind (run row17503Orientation.signs 21 0x8051512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8918484a1a0818031) = box17503_8_gram323_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8051512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8918484a1a0818031 box17503_8_gram323_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8051512021a99276a251725121a075a1a25151a897a1a9412150 box17503_8_gram323_run8_eq (box17503_8_gram323_run16_eq))

def box17503_8_gram323 : Tree 11 := .close 21 0x8051512021a99276a251725121a075a1a25151a897a1a9412150512091a851a850a8918484a1a0818031
private theorem box17503_8_gram323_checked : box17503_8_gram323.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram321_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram323_run (by decide +kernel)

def box17503_8_gram321 : Tree 11 := .split 5 0xa0414031438153a8a381 1 8 (185849149819938) box17503_8_gram322 box17503_8_gram323
private theorem box17503_8_gram321_checked : box17503_8_gram321.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram317_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram321_run box17503_8_gram321_left_eq box17503_8_gram321_right_eq box17503_8_gram322_checked box17503_8_gram323_checked

def box17503_8_gram317 : Tree 11 := .split 1 0xa371 8 10 (-109726581454584) box17503_8_gram318 box17503_8_gram321
private theorem box17503_8_gram317_checked : box17503_8_gram317.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram316_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram317_run box17503_8_gram317_left_eq box17503_8_gram317_right_eq box17503_8_gram318_checked box17503_8_gram321_checked

private def box17503_8_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram316_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_8_gram324_run0 : Option (Grid 11) := box17503_8_gram324_run0Rows.map Grid.ofRows
private theorem box17503_8_gram324_run0_eq : (box17503_8_gram316_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_8_gram324_run0 := by decide +kernel

private theorem box17503_8_gram324_run : box17503_8_gram316_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_8_gram324_run0 :=
  box17503_8_gram324_run0_eq

private def box17503_8_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram324_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram324_left : Option (Grid 11) := box17503_8_gram324_leftRows.map Grid.ofRows
private theorem box17503_8_gram324_left_eq : splitChild? row17503Orientation.signs box17503_8_gram324_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram324_left := by decide +kernel

private def box17503_8_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram324_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram324_right : Option (Grid 11) := box17503_8_gram324_rightRows.map Grid.ofRows
private theorem box17503_8_gram324_right_eq : splitChild? row17503Orientation.signs box17503_8_gram324_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram324_right := by decide +kernel

private def box17503_8_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram324_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1))).map Grid.toRows)
private def box17503_8_gram325_run0 : Option (Grid 11) := box17503_8_gram325_run0Rows.map Grid.ofRows
private theorem box17503_8_gram325_run0_eq : (box17503_8_gram324_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1)) = box17503_8_gram325_run0 := by decide +kernel

private theorem box17503_8_gram325_run : box17503_8_gram324_left.bind (run row17503Orientation.signs 5 0x97a1a94191a8a28584a1) = box17503_8_gram325_run0 :=
  box17503_8_gram325_run0_eq

private def box17503_8_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram325_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram325_left : Option (Grid 11) := box17503_8_gram325_leftRows.map Grid.ofRows
private theorem box17503_8_gram325_left_eq : splitChild? row17503Orientation.signs box17503_8_gram325_run0 0 0 1 8 (185849149819938) false = box17503_8_gram325_left := by decide +kernel

private def box17503_8_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram325_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram325_right : Option (Grid 11) := box17503_8_gram325_rightRows.map Grid.ofRows
private theorem box17503_8_gram325_right_eq : splitChild? row17503Orientation.signs box17503_8_gram325_run0 0 0 1 8 (185849149819938) true = box17503_8_gram325_right := by decide +kernel

private def box17503_8_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram325_left.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381a081a03153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_8_gram326_run0 : Option (Grid 11) := box17503_8_gram326_run0Rows.map Grid.ofRows
private theorem box17503_8_gram326_run0_eq : (box17503_8_gram325_left.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381a081a03153a851a884a1a38193818031)) = box17503_8_gram326_run0 := by decide +kernel

private def box17503_8_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram326_run0.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381))).map Grid.toRows)
private def box17503_8_gram326_run8 : Option (Grid 11) := box17503_8_gram326_run8Rows.map Grid.ofRows
private theorem box17503_8_gram326_run8_eq : (box17503_8_gram326_run0.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381)) = box17503_8_gram326_run8 := by decide +kernel

private def box17503_8_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram326_run8.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a851989543))).map Grid.toRows)
private def box17503_8_gram326_run16 : Option (Grid 11) := box17503_8_gram326_run16Rows.map Grid.ofRows
private theorem box17503_8_gram326_run16_eq : (box17503_8_gram326_run8.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a851989543)) = box17503_8_gram326_run16 := by decide +kernel

private def box17503_8_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram326_run16.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a4))).map Grid.toRows)
private def box17503_8_gram326_run24 : Option (Grid 11) := box17503_8_gram326_run24Rows.map Grid.ofRows
private theorem box17503_8_gram326_run24_eq : (box17503_8_gram326_run16.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a4)) = box17503_8_gram326_run24 := by decide +kernel

private def box17503_8_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram326_run24.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1))).map Grid.toRows)
private def box17503_8_gram326_run32 : Option (Grid 11) := box17503_8_gram326_run32Rows.map Grid.ofRows
private theorem box17503_8_gram326_run32_eq : (box17503_8_gram326_run24.bind (run row17503Orientation.signs 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1)) = box17503_8_gram326_run32 := by decide +kernel

private def box17503_8_gram326_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram326_run32.bind (run row17503Orientation.signs 8 0x82948254429342539243824343929342))).map Grid.toRows)
private def box17503_8_gram326_run40 : Option (Grid 11) := box17503_8_gram326_run40Rows.map Grid.ofRows
private theorem box17503_8_gram326_run40_eq : (box17503_8_gram326_run32.bind (run row17503Orientation.signs 8 0x82948254429342539243824343929342)) = box17503_8_gram326_run40 := by decide +kernel

private theorem box17503_8_gram326_run : box17503_8_gram325_left.bind (run row17503Orientation.signs 48 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381a081a03153a851a884a1a38193818031) = box17503_8_gram326_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381a081a03153a851a884a1a38193818031 box17503_8_gram326_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381 box17503_8_gram326_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a851989543 box17503_8_gram326_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a4 box17503_8_gram326_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1 box17503_8_gram326_run32_eq (box17503_8_gram326_run40_eq)))))

def box17503_8_gram326 : Tree 11 := .close 48 0x8294825442934253924382434392934242a1a25121a0321021a94296927692a1a251725121a0a251425121a064a771a475a174a154a17451a25151a85198954375a154a1215050a85198954354a14381a081a03153a851a884a1a38193818031
private theorem box17503_8_gram326_checked : box17503_8_gram326.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram325_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram326_run (by decide +kernel)

private def box17503_8_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram325_right.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a891a851a884a1a3814381a08184318031))).map Grid.toRows)
private def box17503_8_gram327_run0 : Option (Grid 11) := box17503_8_gram327_run0Rows.map Grid.ofRows
private theorem box17503_8_gram327_run0_eq : (box17503_8_gram325_right.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a891a851a884a1a3814381a08184318031)) = box17503_8_gram327_run0 := by decide +kernel

private def box17503_8_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run0.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a8))).map Grid.toRows)
private def box17503_8_gram327_run8 : Option (Grid 11) := box17503_8_gram327_run8Rows.map Grid.ofRows
private theorem box17503_8_gram327_run8_eq : (box17503_8_gram327_run0.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a8)) = box17503_8_gram327_run8 := by decide +kernel

private def box17503_8_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run8.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a1))).map Grid.toRows)
private def box17503_8_gram327_run16 : Option (Grid 11) := box17503_8_gram327_run16Rows.map Grid.ofRows
private theorem box17503_8_gram327_run16_eq : (box17503_8_gram327_run8.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a1)) = box17503_8_gram327_run16 := by decide +kernel

private def box17503_8_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run16.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251))).map Grid.toRows)
private def box17503_8_gram327_run24 : Option (Grid 11) := box17503_8_gram327_run24Rows.map Grid.ofRows
private theorem box17503_8_gram327_run24_eq : (box17503_8_gram327_run16.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251)) = box17503_8_gram327_run24 := by decide +kernel

private def box17503_8_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run24.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a7))).map Grid.toRows)
private def box17503_8_gram327_run32 : Option (Grid 11) := box17503_8_gram327_run32Rows.map Grid.ofRows
private theorem box17503_8_gram327_run32_eq : (box17503_8_gram327_run24.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a7)) = box17503_8_gram327_run32 := by decide +kernel

private def box17503_8_gram327_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run32.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a18231))).map Grid.toRows)
private def box17503_8_gram327_run40 : Option (Grid 11) := box17503_8_gram327_run40Rows.map Grid.ofRows
private theorem box17503_8_gram327_run40_eq : (box17503_8_gram327_run32.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a18231)) = box17503_8_gram327_run40 := by decide +kernel

private def box17503_8_gram327_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run40.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a1))).map Grid.toRows)
private def box17503_8_gram327_run48 : Option (Grid 11) := box17503_8_gram327_run48Rows.map Grid.ofRows
private theorem box17503_8_gram327_run48_eq : (box17503_8_gram327_run40.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a1)) = box17503_8_gram327_run48 := by decide +kernel

private def box17503_8_gram327_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run48.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a2858243))).map Grid.toRows)
private def box17503_8_gram327_run56 : Option (Grid 11) := box17503_8_gram327_run56Rows.map Grid.ofRows
private theorem box17503_8_gram327_run56_eq : (box17503_8_gram327_run48.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a182314280213032a84298927682a5a2858243)) = box17503_8_gram327_run56 := by decide +kernel

private def box17503_8_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram327_run56.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a18231))).map Grid.toRows)
private def box17503_8_gram327_run64 : Option (Grid 11) := box17503_8_gram327_run64Rows.map Grid.ofRows
private theorem box17503_8_gram327_run64_eq : (box17503_8_gram327_run56.bind (run row17503Orientation.signs 8 0x80949084408384929082905292a18231)) = box17503_8_gram327_run64 := by decide +kernel

private theorem box17503_8_gram327_run : box17503_8_gram325_right.bind (run row17503Orientation.signs 72 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a891a851a884a1a3814381a08184318031) = box17503_8_gram327_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a891a851a884a1a3814381a08184318031 box17503_8_gram327_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a8 box17503_8_gram327_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a1 box17503_8_gram327_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251 box17503_8_gram327_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a7 box17503_8_gram327_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a18231 box17503_8_gram327_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a1 box17503_8_gram327_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x80949084408384929082905292a182314280213032a84298927682a5a2858243 box17503_8_gram327_run56_eq (box17503_8_gram327_run64_eq))))))))

def box17503_8_gram327 : Tree 11 := .close 72 0x80949084408384929082905292a182314280213032a84298927682a5a285824372a142a1a271321072964276a28592a17251823121a032107296a28592a1823121a03210a2854251823121a0321064a775a174a1a25121a050a851987451a251a341a041403121a095a85198954397a175a154a193814381a941a041403153a891a851a884a1a3814381a08184318031
private theorem box17503_8_gram327_checked : box17503_8_gram327.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram325_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram327_run (by decide +kernel)

def box17503_8_gram325 : Tree 11 := .split 5 0x97a1a94191a8a28584a1 1 8 (185849149819938) box17503_8_gram326 box17503_8_gram327
private theorem box17503_8_gram325_checked : box17503_8_gram325.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram324_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram325_run box17503_8_gram325_left_eq box17503_8_gram325_right_eq box17503_8_gram326_checked box17503_8_gram327_checked

private def box17503_8_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram324_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1))).map Grid.toRows)
private def box17503_8_gram328_run0 : Option (Grid 11) := box17503_8_gram328_run0Rows.map Grid.ofRows
private theorem box17503_8_gram328_run0_eq : (box17503_8_gram324_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1)) = box17503_8_gram328_run0 := by decide +kernel

private theorem box17503_8_gram328_run : box17503_8_gram324_right.bind (run row17503Orientation.signs 5 0xa0414031438191a884a1) = box17503_8_gram328_run0 :=
  box17503_8_gram328_run0_eq

private def box17503_8_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram328_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram328_left : Option (Grid 11) := box17503_8_gram328_leftRows.map Grid.ofRows
private theorem box17503_8_gram328_left_eq : splitChild? row17503Orientation.signs box17503_8_gram328_run0 0 0 1 8 (185849149819938) false = box17503_8_gram328_left := by decide +kernel

private def box17503_8_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram328_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram328_right : Option (Grid 11) := box17503_8_gram328_rightRows.map Grid.ofRows
private theorem box17503_8_gram328_right_eq : splitChild? row17503Orientation.signs box17503_8_gram328_run0 0 0 1 8 (185849149819938) true = box17503_8_gram328_right := by decide +kernel

private def box17503_8_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram328_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a285725182a021a097a175a1a251a941215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_8_gram329_run0 : Option (Grid 11) := box17503_8_gram329_run0Rows.map Grid.ofRows
private theorem box17503_8_gram329_run0_eq : (box17503_8_gram328_left.bind (run row17503Orientation.signs 8 0x8051512021a99276a285725182a021a097a175a1a251a941215051a850a8918484a1a0818031)) = box17503_8_gram329_run0 := by decide +kernel

private def box17503_8_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram329_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a285725182a021a097a175a1a251))).map Grid.toRows)
private def box17503_8_gram329_run8 : Option (Grid 11) := box17503_8_gram329_run8Rows.map Grid.ofRows
private theorem box17503_8_gram329_run8_eq : (box17503_8_gram329_run0.bind (run row17503Orientation.signs 8 0x8051512021a99276a285725182a021a097a175a1a251)) = box17503_8_gram329_run8 := by decide +kernel

private def box17503_8_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram329_run8.bind (run row17503Orientation.signs 3 0x8051512021a9))).map Grid.toRows)
private def box17503_8_gram329_run16 : Option (Grid 11) := box17503_8_gram329_run16Rows.map Grid.ofRows
private theorem box17503_8_gram329_run16_eq : (box17503_8_gram329_run8.bind (run row17503Orientation.signs 3 0x8051512021a9)) = box17503_8_gram329_run16 := by decide +kernel

private theorem box17503_8_gram329_run : box17503_8_gram328_left.bind (run row17503Orientation.signs 19 0x8051512021a99276a285725182a021a097a175a1a251a941215051a850a8918484a1a0818031) = box17503_8_gram329_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x8051512021a99276a285725182a021a097a175a1a251a941215051a850a8918484a1a0818031 box17503_8_gram329_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x8051512021a99276a285725182a021a097a175a1a251 box17503_8_gram329_run8_eq (box17503_8_gram329_run16_eq))

def box17503_8_gram329 : Tree 11 := .close 19 0x8051512021a99276a285725182a021a097a175a1a251a941215051a850a8918484a1a0818031
private theorem box17503_8_gram329_checked : box17503_8_gram329.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram328_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram329_run (by decide +kernel)

private def box17503_8_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram328_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a041403153a891a851a884a1a381438184318031))).map Grid.toRows)
private def box17503_8_gram330_run0 : Option (Grid 11) := box17503_8_gram330_run0Rows.map Grid.ofRows
private theorem box17503_8_gram330_run0_eq : (box17503_8_gram328_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a041403153a891a851a884a1a381438184318031)) = box17503_8_gram330_run0 := by decide +kernel

private def box17503_8_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram330_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a0414031))).map Grid.toRows)
private def box17503_8_gram330_run8 : Option (Grid 11) := box17503_8_gram330_run8Rows.map Grid.ofRows
private theorem box17503_8_gram330_run8_eq : (box17503_8_gram330_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a0414031)) = box17503_8_gram330_run8 := by decide +kernel

private def box17503_8_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram330_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a8))).map Grid.toRows)
private def box17503_8_gram330_run16 : Option (Grid 11) := box17503_8_gram330_run16Rows.map Grid.ofRows
private theorem box17503_8_gram330_run16_eq : (box17503_8_gram330_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a8)) = box17503_8_gram330_run16 := by decide +kernel

private def box17503_8_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram330_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_8_gram330_run24 : Option (Grid 11) := box17503_8_gram330_run24Rows.map Grid.ofRows
private theorem box17503_8_gram330_run24_eq : (box17503_8_gram330_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a151989543)) = box17503_8_gram330_run24 := by decide +kernel

private def box17503_8_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram330_run24.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_8_gram330_run32 : Option (Grid 11) := box17503_8_gram330_run32Rows.map Grid.ofRows
private theorem box17503_8_gram330_run32_eq : (box17503_8_gram330_run24.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1)) = box17503_8_gram330_run32 := by decide +kernel

private def box17503_8_gram330_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram330_run32.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198))).map Grid.toRows)
private def box17503_8_gram330_run40 : Option (Grid 11) := box17503_8_gram330_run40Rows.map Grid.ofRows
private theorem box17503_8_gram330_run40_eq : (box17503_8_gram330_run32.bind (run row17503Orientation.signs 8 0xa25121a0a25121a075a1a25151a85198)) = box17503_8_gram330_run40 := by decide +kernel

private theorem box17503_8_gram330_run : box17503_8_gram328_right.bind (run row17503Orientation.signs 48 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a041403153a891a851a884a1a381438184318031) = box17503_8_gram330_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a041403153a891a851a884a1a381438184318031 box17503_8_gram330_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a0414031 box17503_8_gram330_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a8 box17503_8_gram330_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a151989543 box17503_8_gram330_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a1 box17503_8_gram330_run32_eq (box17503_8_gram330_run40_eq)))))

private def box17503_8_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram330_run40 0 0 1 10 (90792309011070) false).map Grid.toRows)
private def box17503_8_gram330_left : Option (Grid 11) := box17503_8_gram330_leftRows.map Grid.ofRows
private theorem box17503_8_gram330_left_eq : splitChild? row17503Orientation.signs box17503_8_gram330_run40 0 0 1 10 (90792309011070) false = box17503_8_gram330_left := by decide +kernel

private def box17503_8_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram330_run40 0 0 1 10 (90792309011070) true).map Grid.toRows)
private def box17503_8_gram330_right : Option (Grid 11) := box17503_8_gram330_rightRows.map Grid.ofRows
private theorem box17503_8_gram330_right_eq : splitChild? row17503Orientation.signs box17503_8_gram330_run40 0 0 1 10 (90792309011070) true = box17503_8_gram330_right := by decide +kernel

private def box17503_8_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram330_left.bind (run row17503Orientation.signs 8 0x439292a142a1a25142513251a94121a0a210321021a951a892769384918497a184a1a081a2517251a94121a0))).map Grid.toRows)
private def box17503_8_gram331_run0 : Option (Grid 11) := box17503_8_gram331_run0Rows.map Grid.ofRows
private theorem box17503_8_gram331_run0_eq : (box17503_8_gram330_left.bind (run row17503Orientation.signs 8 0x439292a142a1a25142513251a94121a0a210321021a951a892769384918497a184a1a081a2517251a94121a0)) = box17503_8_gram331_run0 := by decide +kernel

private def box17503_8_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram331_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25142513251a94121a0a210321021a951a892769384))).map Grid.toRows)
private def box17503_8_gram331_run8 : Option (Grid 11) := box17503_8_gram331_run8Rows.map Grid.ofRows
private theorem box17503_8_gram331_run8_eq : (box17503_8_gram331_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a25142513251a94121a0a210321021a951a892769384)) = box17503_8_gram331_run8 := by decide +kernel

private def box17503_8_gram331_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram331_run8.bind (run row17503Orientation.signs 6 0x439292a142a1a25142513251))).map Grid.toRows)
private def box17503_8_gram331_run16 : Option (Grid 11) := box17503_8_gram331_run16Rows.map Grid.ofRows
private theorem box17503_8_gram331_run16_eq : (box17503_8_gram331_run8.bind (run row17503Orientation.signs 6 0x439292a142a1a25142513251)) = box17503_8_gram331_run16 := by decide +kernel

private theorem box17503_8_gram331_run : box17503_8_gram330_left.bind (run row17503Orientation.signs 22 0x439292a142a1a25142513251a94121a0a210321021a951a892769384918497a184a1a081a2517251a94121a0) = box17503_8_gram331_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x439292a142a1a25142513251a94121a0a210321021a951a892769384918497a184a1a081a2517251a94121a0 box17503_8_gram331_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x439292a142a1a25142513251a94121a0a210321021a951a892769384 box17503_8_gram331_run8_eq (box17503_8_gram331_run16_eq))

def box17503_8_gram331 : Tree 11 := .close 22 0x439292a142a1a25142513251a94121a0a210321021a951a892769384918497a184a1a081a2517251a94121a0
private theorem box17503_8_gram331_checked : box17503_8_gram331.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram330_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram331_run (by decide +kernel)

private def box17503_8_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram330_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a891a471a474a1a081a25121a0))).map Grid.toRows)
private def box17503_8_gram332_run0 : Option (Grid 11) := box17503_8_gram332_run0Rows.map Grid.ofRows
private theorem box17503_8_gram332_run0_eq : (box17503_8_gram330_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a891a471a474a1a081a25121a0)) = box17503_8_gram332_run0 := by decide +kernel

private def box17503_8_gram332_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram332_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_8_gram332_run8 : Option (Grid 11) := box17503_8_gram332_run8Rows.map Grid.ofRows
private theorem box17503_8_gram332_run8_eq : (box17503_8_gram332_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a9927697a1a2517251a94121a091a8)) = box17503_8_gram332_run8 := by decide +kernel

private def box17503_8_gram332_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram332_run8.bind (run row17503Orientation.signs 4 0xa52121a05120a210))).map Grid.toRows)
private def box17503_8_gram332_run16 : Option (Grid 11) := box17503_8_gram332_run16Rows.map Grid.ofRows
private theorem box17503_8_gram332_run16_eq : (box17503_8_gram332_run8.bind (run row17503Orientation.signs 4 0xa52121a05120a210)) = box17503_8_gram332_run16 := by decide +kernel

private theorem box17503_8_gram332_run : box17503_8_gram330_right.bind (run row17503Orientation.signs 20 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a891a471a474a1a081a25121a0) = box17503_8_gram332_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a891a471a474a1a081a25121a0 box17503_8_gram332_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121a05120a21021a9927697a1a2517251a94121a091a8 box17503_8_gram332_run8_eq (box17503_8_gram332_run16_eq))

def box17503_8_gram332 : Tree 11 := .close 20 0xa52121a05120a21021a9927697a1a2517251a94121a091a851a850a891a471a474a1a081a25121a0
private theorem box17503_8_gram332_checked : box17503_8_gram332.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram330_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram332_run (by decide +kernel)

def box17503_8_gram330 : Tree 11 := .split 48 0xa25121a0a25121a075a1a25151a85198954354a15198954354a15198954354a15198954354a15198954354a15198954354a174515198954375a154a1215050a85198954354a193814381a081a041403153a891a851a884a1a381438184318031 1 10 (90792309011070) box17503_8_gram331 box17503_8_gram332
private theorem box17503_8_gram330_checked : box17503_8_gram330.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram328_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram330_run box17503_8_gram330_left_eq box17503_8_gram330_right_eq box17503_8_gram331_checked box17503_8_gram332_checked

def box17503_8_gram328 : Tree 11 := .split 5 0xa0414031438191a884a1 1 8 (185849149819938) box17503_8_gram329 box17503_8_gram330
private theorem box17503_8_gram328_checked : box17503_8_gram328.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram324_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram328_run box17503_8_gram328_left_eq box17503_8_gram328_right_eq box17503_8_gram329_checked box17503_8_gram330_checked

def box17503_8_gram324 : Tree 11 := .split 2 0x91a451a4 8 10 (-109726581454584) box17503_8_gram325 box17503_8_gram328
private theorem box17503_8_gram324_checked : box17503_8_gram324.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram316_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram324_run box17503_8_gram324_left_eq box17503_8_gram324_right_eq box17503_8_gram325_checked box17503_8_gram328_checked

def box17503_8_gram316 : Tree 11 := .split 1 0x8431 1 10 (84480884863232) box17503_8_gram317 box17503_8_gram324
private theorem box17503_8_gram316_checked : box17503_8_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram306_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram316_run box17503_8_gram316_left_eq box17503_8_gram316_right_eq box17503_8_gram317_checked box17503_8_gram324_checked

def box17503_8_gram306 : Tree 11 := .split 0 0x0 1 8 (173611780115567) box17503_8_gram307 box17503_8_gram316
theorem box17503_8_gram306_checked : box17503_8_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram272_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram306_run box17503_8_gram306_left_eq box17503_8_gram306_right_eq box17503_8_gram307_checked box17503_8_gram316_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

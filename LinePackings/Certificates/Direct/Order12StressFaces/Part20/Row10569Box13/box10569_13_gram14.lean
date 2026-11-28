module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box13.Bounds

/-! # Gram checks for row 10569 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram0_right.bind (run row10569Orientation.signs 18 0x403143804310403143804310403143804310403143804310403143804310403143804031))).map Grid.toRows)
private def box10569_13_gram14_run0 : Option (Grid 12) := box10569_13_gram14_run0Rows.map Grid.ofRows
private theorem box10569_13_gram14_run0_eq : (box10569_13_gram0_right.bind (run row10569Orientation.signs 18 0x403143804310403143804310403143804310403143804310403143804310403143804031)) = box10569_13_gram14_run0 := by decide +kernel

private theorem box10569_13_gram14_run : box10569_13_gram0_right.bind (run row10569Orientation.signs 18 0x403143804310403143804310403143804310403143804310403143804310403143804031) = box10569_13_gram14_run0 :=
  box10569_13_gram14_run0_eq

private def box10569_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram14_run0 0 0 7 8 (83911497607586) false).map Grid.toRows)
private def box10569_13_gram14_left : Option (Grid 12) := box10569_13_gram14_leftRows.map Grid.ofRows
private theorem box10569_13_gram14_left_eq : splitChild? row10569Orientation.signs box10569_13_gram14_run0 0 0 7 8 (83911497607586) false = box10569_13_gram14_left := by decide +kernel

private def box10569_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram14_run0 0 0 7 8 (83911497607586) true).map Grid.toRows)
private def box10569_13_gram14_right : Option (Grid 12) := box10569_13_gram14_rightRows.map Grid.ofRows
private theorem box10569_13_gram14_right_eq : splitChild? row10569Orientation.signs box10569_13_gram14_run0 0 0 7 8 (83911497607586) true = box10569_13_gram14_right := by decide +kernel

private def box10569_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram14_left.bind (run row10569Orientation.signs 32 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a0747083814343818041403121a04380823043103210a074708381438041403121a04380431090a4a0747083804140314310403186a043104031a8949874a1747183438198a7817481734310))).map Grid.toRows)
private def box10569_13_gram15_run0 : Option (Grid 12) := box10569_13_gram15_run0Rows.map Grid.ofRows
private theorem box10569_13_gram15_run0_eq : (box10569_13_gram14_left.bind (run row10569Orientation.signs 32 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a0747083814343818041403121a04380823043103210a074708381438041403121a04380431090a4a0747083804140314310403186a043104031a8949874a1747183438198a7817481734310)) = box10569_13_gram15_run0 := by decide +kernel

private def box10569_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram15_run0.bind (run row10569Orientation.signs 32 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a07470838143438180414031))).map Grid.toRows)
private def box10569_13_gram15_run32 : Option (Grid 12) := box10569_13_gram15_run32Rows.map Grid.ofRows
private theorem box10569_13_gram15_run32_eq : (box10569_13_gram15_run0.bind (run row10569Orientation.signs 32 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a07470838143438180414031)) = box10569_13_gram15_run32 := by decide +kernel

private def box10569_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram15_run32.bind (run row10569Orientation.signs 32 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0))).map Grid.toRows)
private def box10569_13_gram15_run64 : Option (Grid 12) := box10569_13_gram15_run64Rows.map Grid.ofRows
private theorem box10569_13_gram15_run64_eq : (box10569_13_gram15_run32.bind (run row10569Orientation.signs 32 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0)) = box10569_13_gram15_run64 := by decide +kernel

private def box10569_13_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram15_run64.bind (run row10569Orientation.signs 5 0x32103296219693849284))).map Grid.toRows)
private def box10569_13_gram15_run96 : Option (Grid 12) := box10569_13_gram15_run96Rows.map Grid.ofRows
private theorem box10569_13_gram15_run96_eq : (box10569_13_gram15_run64.bind (run row10569Orientation.signs 5 0x32103296219693849284)) = box10569_13_gram15_run96 := by decide +kernel

private theorem box10569_13_gram15_run : box10569_13_gram14_left.bind (run row10569Orientation.signs 101 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a0747083814343818041403121a04380823043103210a074708381438041403121a04380431090a4a0747083804140314310403186a043104031a8949874a1747183438198a7817481734310) = box10569_13_gram15_run96 :=
  run_from_eq row10569Orientation.signs 32 69 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a0747083814343818041403121a04380823043103210a074708381438041403121a04380431090a4a0747083804140314310403186a043104031a8949874a1747183438198a7817481734310 box10569_13_gram15_run0_eq (run_from_eq row10569Orientation.signs 32 37 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a07470838143438180414031 box10569_13_gram15_run32_eq (run_from_eq row10569Orientation.signs 32 5 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0 box10569_13_gram15_run64_eq (box10569_13_gram15_run96_eq)))

def box10569_13_gram15 : Tree 12 := .close 101 0x32103296219693849284918492638143637261727691728182314231438072402130632061204310321072a821a860a861988296a274a07470838143827180414231403186a042a021a0438092307230213043104210321072a861a8938491849084a07470838143438182718041403121a04380723021304310321072a8a0747083814343818041403121a04380823043103210a074708381438041403121a04380431090a4a0747083804140314310403186a043104031a8949874a1747183438198a7817481734310
private theorem box10569_13_gram15_checked : box10569_13_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram15_run (by decide +kernel)

private def box10569_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram14_right.bind (run row10569Orientation.signs 4 0x90a4987481744380))).map Grid.toRows)
private def box10569_13_gram16_run0 : Option (Grid 12) := box10569_13_gram16_run0Rows.map Grid.ofRows
private theorem box10569_13_gram16_run0_eq : (box10569_13_gram14_right.bind (run row10569Orientation.signs 4 0x90a4987481744380)) = box10569_13_gram16_run0 := by decide +kernel

private theorem box10569_13_gram16_run : box10569_13_gram14_right.bind (run row10569Orientation.signs 4 0x90a4987481744380) = box10569_13_gram16_run0 :=
  box10569_13_gram16_run0_eq

private def box10569_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram16_run0 0 0 4 11 (-71446237879839) false).map Grid.toRows)
private def box10569_13_gram16_left : Option (Grid 12) := box10569_13_gram16_leftRows.map Grid.ofRows
private theorem box10569_13_gram16_left_eq : splitChild? row10569Orientation.signs box10569_13_gram16_run0 0 0 4 11 (-71446237879839) false = box10569_13_gram16_left := by decide +kernel

private def box10569_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram16_run0 0 0 4 11 (-71446237879839) true).map Grid.toRows)
private def box10569_13_gram16_right : Option (Grid 12) := box10569_13_gram16_rightRows.map Grid.ofRows
private theorem box10569_13_gram16_right_eq : splitChild? row10569Orientation.signs box10569_13_gram16_run0 0 0 4 11 (-71446237879839) true = box10569_13_gram16_right := by decide +kernel

private theorem box10569_13_gram17_run : box10569_13_gram16_left.bind (run row10569Orientation.signs 0 0x0) = box10569_13_gram16_left :=
  run_from_zero row10569Orientation.signs 0 box10569_13_gram16_left

private def box10569_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram16_left 0 0 7 8 (108989468240896) false).map Grid.toRows)
private def box10569_13_gram17_left : Option (Grid 12) := box10569_13_gram17_leftRows.map Grid.ofRows
private theorem box10569_13_gram17_left_eq : splitChild? row10569Orientation.signs box10569_13_gram16_left 0 0 7 8 (108989468240896) false = box10569_13_gram17_left := by decide +kernel

private def box10569_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram16_left 0 0 7 8 (108989468240896) true).map Grid.toRows)
private def box10569_13_gram17_right : Option (Grid 12) := box10569_13_gram17_rightRows.map Grid.ofRows
private theorem box10569_13_gram17_right_eq : splitChild? row10569Orientation.signs box10569_13_gram16_left 0 0 7 8 (108989468240896) true = box10569_13_gram17_right := by decide +kernel

private def box10569_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram17_left.bind (run row10569Orientation.signs 5 0xb794987498a7a8748174))).map Grid.toRows)
private def box10569_13_gram18_run0 : Option (Grid 12) := box10569_13_gram18_run0Rows.map Grid.ofRows
private theorem box10569_13_gram18_run0_eq : (box10569_13_gram17_left.bind (run row10569Orientation.signs 5 0xb794987498a7a8748174)) = box10569_13_gram18_run0 := by decide +kernel

private theorem box10569_13_gram18_run : box10569_13_gram17_left.bind (run row10569Orientation.signs 5 0xb794987498a7a8748174) = box10569_13_gram18_run0 :=
  box10569_13_gram18_run0_eq

private def box10569_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram18_run0 0 0 4 11 (-93328210768595) false).map Grid.toRows)
private def box10569_13_gram18_left : Option (Grid 12) := box10569_13_gram18_leftRows.map Grid.ofRows
private theorem box10569_13_gram18_left_eq : splitChild? row10569Orientation.signs box10569_13_gram18_run0 0 0 4 11 (-93328210768595) false = box10569_13_gram18_left := by decide +kernel

private def box10569_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram18_run0 0 0 4 11 (-93328210768595) true).map Grid.toRows)
private def box10569_13_gram18_right : Option (Grid 12) := box10569_13_gram18_rightRows.map Grid.ofRows
private theorem box10569_13_gram18_right_eq : splitChild? row10569Orientation.signs box10569_13_gram18_run0 0 0 4 11 (-93328210768595) true = box10569_13_gram18_right := by decide +kernel

private def box10569_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram18_left.bind (run row10569Orientation.signs 20 0x92b1b291b96121306120321021b960a892b661a4b2912130321086b964b921b992b6b295b984b184))).map Grid.toRows)
private def box10569_13_gram19_run0 : Option (Grid 12) := box10569_13_gram19_run0Rows.map Grid.ofRows
private theorem box10569_13_gram19_run0_eq : (box10569_13_gram18_left.bind (run row10569Orientation.signs 20 0x92b1b291b96121306120321021b960a892b661a4b2912130321086b964b921b992b6b295b984b184)) = box10569_13_gram19_run0 := by decide +kernel

private theorem box10569_13_gram19_run : box10569_13_gram18_left.bind (run row10569Orientation.signs 20 0x92b1b291b96121306120321021b960a892b661a4b2912130321086b964b921b992b6b295b984b184) = box10569_13_gram19_run0 :=
  box10569_13_gram19_run0_eq

def box10569_13_gram19 : Tree 12 := .close 20 0x92b1b291b96121306120321021b960a892b661a4b2912130321086b964b921b992b6b295b984b184
private theorem box10569_13_gram19_checked : box10569_13_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram19_run (by decide +kernel)

private theorem box10569_13_gram20_run : box10569_13_gram18_right.bind (run row10569Orientation.signs 0 0x0) = box10569_13_gram18_right :=
  run_from_zero row10569Orientation.signs 0 box10569_13_gram18_right

private def box10569_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram18_right 0 0 7 8 (96450482924241) false).map Grid.toRows)
private def box10569_13_gram20_left : Option (Grid 12) := box10569_13_gram20_leftRows.map Grid.ofRows
private theorem box10569_13_gram20_left_eq : splitChild? row10569Orientation.signs box10569_13_gram18_right 0 0 7 8 (96450482924241) false = box10569_13_gram20_left := by decide +kernel

private def box10569_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram18_right 0 0 7 8 (96450482924241) true).map Grid.toRows)
private def box10569_13_gram20_right : Option (Grid 12) := box10569_13_gram20_rightRows.map Grid.ofRows
private theorem box10569_13_gram20_right_eq : splitChild? row10569Orientation.signs box10569_13_gram18_right 0 0 7 8 (96450482924241) true = box10569_13_gram20_right := by decide +kernel

private def box10569_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram20_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_13_gram21_run0 : Option (Grid 12) := box10569_13_gram21_run0Rows.map Grid.ofRows
private theorem box10569_13_gram21_run0_eq : (box10569_13_gram20_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_13_gram21_run0 := by decide +kernel

private theorem box10569_13_gram21_run : box10569_13_gram20_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_13_gram21_run0 :=
  box10569_13_gram21_run0_eq

def box10569_13_gram21 : Tree 12 := .close 2 0x30414387
private theorem box10569_13_gram21_checked : box10569_13_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram21_run (by decide +kernel)

private def box10569_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram20_right.bind (run row10569Orientation.signs 32 0xb042b2714231403121b021a0b2903290724092307230213043104210b19892b6b296b09691a490a4b0849084a1748174b074a074807472a371838073b2438143704340313240923043104210b09690a4b3849084937442a380a3a041403193a860a8a3874387b984b784a8749874a1747183))).map Grid.toRows)
private def box10569_13_gram22_run0 : Option (Grid 12) := box10569_13_gram22_run0Rows.map Grid.ofRows
private theorem box10569_13_gram22_run0_eq : (box10569_13_gram20_right.bind (run row10569Orientation.signs 32 0xb042b2714231403121b021a0b2903290724092307230213043104210b19892b6b296b09691a490a4b0849084a1748174b074a074807472a371838073b2438143704340313240923043104210b09690a4b3849084937442a380a3a041403193a860a8a3874387b984b784a8749874a1747183)) = box10569_13_gram22_run0 := by decide +kernel

private def box10569_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram22_run0.bind (run row10569Orientation.signs 25 0xb042b2714231403121b021a0b2903290724092307230213043104210b19892b6b296b09691a490a4b0849084a1748174b074))).map Grid.toRows)
private def box10569_13_gram22_run32 : Option (Grid 12) := box10569_13_gram22_run32Rows.map Grid.ofRows
private theorem box10569_13_gram22_run32_eq : (box10569_13_gram22_run0.bind (run row10569Orientation.signs 25 0xb042b2714231403121b021a0b2903290724092307230213043104210b19892b6b296b09691a490a4b0849084a1748174b074)) = box10569_13_gram22_run32 := by decide +kernel

private theorem box10569_13_gram22_run : box10569_13_gram20_right.bind (run row10569Orientation.signs 57 0xb042b2714231403121b021a0b2903290724092307230213043104210b19892b6b296b09691a490a4b0849084a1748174b074a074807472a371838073b2438143704340313240923043104210b09690a4b3849084937442a380a3a041403193a860a8a3874387b984b784a8749874a1747183) = box10569_13_gram22_run32 :=
  run_from_eq row10569Orientation.signs 32 25 0xb042b2714231403121b021a0b2903290724092307230213043104210b19892b6b296b09691a490a4b0849084a1748174b074a074807472a371838073b2438143704340313240923043104210b09690a4b3849084937442a380a3a041403193a860a8a3874387b984b784a8749874a1747183 box10569_13_gram22_run0_eq (box10569_13_gram22_run32_eq)

def box10569_13_gram22 : Tree 12 := .close 57 0xb042b2714231403121b021a0b2903290724092307230213043104210b19892b6b296b09691a490a4b0849084a1748174b074a074807472a371838073b2438143704340313240923043104210b09690a4b3849084937442a380a3a041403193a860a8a3874387b984b784a8749874a1747183
private theorem box10569_13_gram22_checked : box10569_13_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram22_run (by decide +kernel)

def box10569_13_gram20 : Tree 12 := .split 0 0x0 7 8 (96450482924241) box10569_13_gram21 box10569_13_gram22
private theorem box10569_13_gram20_checked : box10569_13_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram20_run box10569_13_gram20_left_eq box10569_13_gram20_right_eq box10569_13_gram21_checked box10569_13_gram22_checked

def box10569_13_gram18 : Tree 12 := .split 5 0xb794987498a7a8748174 4 11 (-93328210768595) box10569_13_gram19 box10569_13_gram20
private theorem box10569_13_gram18_checked : box10569_13_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram18_run box10569_13_gram18_left_eq box10569_13_gram18_right_eq box10569_13_gram19_checked box10569_13_gram20_checked

private def box10569_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram17_right.bind (run row10569Orientation.signs 24 0x43974387b0a691a487a380a3a04193a7a397a174718393a893a7a387708487a3632060a8a387b784b18498748174a873))).map Grid.toRows)
private def box10569_13_gram23_run0 : Option (Grid 12) := box10569_13_gram23_run0Rows.map Grid.ofRows
private theorem box10569_13_gram23_run0_eq : (box10569_13_gram17_right.bind (run row10569Orientation.signs 24 0x43974387b0a691a487a380a3a04193a7a397a174718393a893a7a387708487a3632060a8a387b784b18498748174a873)) = box10569_13_gram23_run0 := by decide +kernel

private theorem box10569_13_gram23_run : box10569_13_gram17_right.bind (run row10569Orientation.signs 24 0x43974387b0a691a487a380a3a04193a7a397a174718393a893a7a387708487a3632060a8a387b784b18498748174a873) = box10569_13_gram23_run0 :=
  box10569_13_gram23_run0_eq

private def box10569_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram23_run0 0 0 4 11 (-93328210768595) false).map Grid.toRows)
private def box10569_13_gram23_left : Option (Grid 12) := box10569_13_gram23_leftRows.map Grid.ofRows
private theorem box10569_13_gram23_left_eq : splitChild? row10569Orientation.signs box10569_13_gram23_run0 0 0 4 11 (-93328210768595) false = box10569_13_gram23_left := by decide +kernel

private def box10569_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram23_run0 0 0 4 11 (-93328210768595) true).map Grid.toRows)
private def box10569_13_gram23_right : Option (Grid 12) := box10569_13_gram23_rightRows.map Grid.ofRows
private theorem box10569_13_gram23_right_eq : splitChild? row10569Orientation.signs box10569_13_gram23_run0 0 0 4 11 (-93328210768595) true = box10569_13_gram23_right := by decide +kernel

private def box10569_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram23_left.bind (run row10569Orientation.signs 32 0x3290923090a49031403193a893a7a3974397438787a393a893a7a39793a893a7a39793a893a7a39793a893a7a39793a893a7a397a04193a893a7a397a1747183))).map Grid.toRows)
private def box10569_13_gram24_run0 : Option (Grid 12) := box10569_13_gram24_run0Rows.map Grid.ofRows
private theorem box10569_13_gram24_run0_eq : (box10569_13_gram23_left.bind (run row10569Orientation.signs 32 0x3290923090a49031403193a893a7a3974397438787a393a893a7a39793a893a7a39793a893a7a39793a893a7a39793a893a7a397a04193a893a7a397a1747183)) = box10569_13_gram24_run0 := by decide +kernel

private theorem box10569_13_gram24_run : box10569_13_gram23_left.bind (run row10569Orientation.signs 32 0x3290923090a49031403193a893a7a3974397438787a393a893a7a39793a893a7a39793a893a7a39793a893a7a39793a893a7a397a04193a893a7a397a1747183) = box10569_13_gram24_run0 :=
  box10569_13_gram24_run0_eq

private def box10569_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram24_run0 0 0 4 11 (-104269197212973) false).map Grid.toRows)
private def box10569_13_gram24_left : Option (Grid 12) := box10569_13_gram24_leftRows.map Grid.ofRows
private theorem box10569_13_gram24_left_eq : splitChild? row10569Orientation.signs box10569_13_gram24_run0 0 0 4 11 (-104269197212973) false = box10569_13_gram24_left := by decide +kernel

private def box10569_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram24_run0 0 0 4 11 (-104269197212973) true).map Grid.toRows)
private def box10569_13_gram24_right : Option (Grid 12) := box10569_13_gram24_rightRows.map Grid.ofRows
private theorem box10569_13_gram24_right_eq : splitChild? row10569Orientation.signs box10569_13_gram24_run0 0 0 4 11 (-104269197212973) true = box10569_13_gram24_right := by decide +kernel

private def box10569_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram24_left.bind (run row10569Orientation.signs 1 0x2130))).map Grid.toRows)
private def box10569_13_gram25_run0 : Option (Grid 12) := box10569_13_gram25_run0Rows.map Grid.ofRows
private theorem box10569_13_gram25_run0_eq : (box10569_13_gram24_left.bind (run row10569Orientation.signs 1 0x2130)) = box10569_13_gram25_run0 := by decide +kernel

private theorem box10569_13_gram25_run : box10569_13_gram24_left.bind (run row10569Orientation.signs 1 0x2130) = box10569_13_gram25_run0 :=
  box10569_13_gram25_run0_eq

private def box10569_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram25_run0 0 0 7 8 (117755145816159) false).map Grid.toRows)
private def box10569_13_gram25_left : Option (Grid 12) := box10569_13_gram25_leftRows.map Grid.ofRows
private theorem box10569_13_gram25_left_eq : splitChild? row10569Orientation.signs box10569_13_gram25_run0 0 0 7 8 (117755145816159) false = box10569_13_gram25_left := by decide +kernel

private def box10569_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram25_run0 0 0 7 8 (117755145816159) true).map Grid.toRows)
private def box10569_13_gram25_right : Option (Grid 12) := box10569_13_gram25_rightRows.map Grid.ofRows
private theorem box10569_13_gram25_right_eq : splitChild? row10569Orientation.signs box10569_13_gram25_run0 0 0 7 8 (117755145816159) true = box10569_13_gram25_right := by decide +kernel

private def box10569_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram25_left.bind (run row10569Orientation.signs 15 0x21b992b6b296b295b984987492b1b971923093a7a38798a4b184a8748174))).map Grid.toRows)
private def box10569_13_gram26_run0 : Option (Grid 12) := box10569_13_gram26_run0Rows.map Grid.ofRows
private theorem box10569_13_gram26_run0_eq : (box10569_13_gram25_left.bind (run row10569Orientation.signs 15 0x21b992b6b296b295b984987492b1b971923093a7a38798a4b184a8748174)) = box10569_13_gram26_run0 := by decide +kernel

private theorem box10569_13_gram26_run : box10569_13_gram25_left.bind (run row10569Orientation.signs 15 0x21b992b6b296b295b984987492b1b971923093a7a38798a4b184a8748174) = box10569_13_gram26_run0 :=
  box10569_13_gram26_run0_eq

def box10569_13_gram26 : Tree 12 := .close 15 0x21b992b6b296b295b984987492b1b971923093a7a38798a4b184a8748174
private theorem box10569_13_gram26_checked : box10569_13_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram26_run (by decide +kernel)

private def box10569_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram25_right.bind (run row10569Orientation.signs 32 0xb02121b0b2909280923082302130b120b210321021b9b19893a7a39792b6b2968296b09691a481a490a4b984b084a17480a3b29360937183926392b1b291a0419031403163903290923086ba63bab9a8b3a893a843a860a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873))).map Grid.toRows)
private def box10569_13_gram27_run0 : Option (Grid 12) := box10569_13_gram27_run0Rows.map Grid.ofRows
private theorem box10569_13_gram27_run0_eq : (box10569_13_gram25_right.bind (run row10569Orientation.signs 32 0xb02121b0b2909280923082302130b120b210321021b9b19893a7a39792b6b2968296b09691a481a490a4b984b084a17480a3b29360937183926392b1b291a0419031403163903290923086ba63bab9a8b3a893a843a860a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873)) = box10569_13_gram27_run0 := by decide +kernel

private def box10569_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram27_run0.bind (run row10569Orientation.signs 29 0xb02121b0b2909280923082302130b120b210321021b9b19893a7a39792b6b2968296b09691a481a490a4b984b084a17480a3b293609371839263))).map Grid.toRows)
private def box10569_13_gram27_run32 : Option (Grid 12) := box10569_13_gram27_run32Rows.map Grid.ofRows
private theorem box10569_13_gram27_run32_eq : (box10569_13_gram27_run0.bind (run row10569Orientation.signs 29 0xb02121b0b2909280923082302130b120b210321021b9b19893a7a39792b6b2968296b09691a481a490a4b984b084a17480a3b293609371839263)) = box10569_13_gram27_run32 := by decide +kernel

private theorem box10569_13_gram27_run : box10569_13_gram25_right.bind (run row10569Orientation.signs 61 0xb02121b0b2909280923082302130b120b210321021b9b19893a7a39792b6b2968296b09691a481a490a4b984b084a17480a3b29360937183926392b1b291a0419031403163903290923086ba63bab9a8b3a893a843a860a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873) = box10569_13_gram27_run32 :=
  run_from_eq row10569Orientation.signs 32 29 0xb02121b0b2909280923082302130b120b210321021b9b19893a7a39792b6b2968296b09691a481a490a4b984b084a17480a3b29360937183926392b1b291a0419031403163903290923086ba63bab9a8b3a893a843a860a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873 box10569_13_gram27_run0_eq (box10569_13_gram27_run32_eq)

def box10569_13_gram27 : Tree 12 := .close 61 0xb02121b0b2909280923082302130b120b210321021b9b19893a7a39792b6b2968296b09691a481a490a4b984b084a17480a3b29360937183926392b1b291a0419031403163903290923086ba63bab9a8b3a893a843a860a8b19893a7a3874387b2a698a491a481a4ba94ba84b984b1849874a17481747183a873
private theorem box10569_13_gram27_checked : box10569_13_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram27_run (by decide +kernel)

def box10569_13_gram25 : Tree 12 := .split 1 0x2130 7 8 (117755145816159) box10569_13_gram26 box10569_13_gram27
private theorem box10569_13_gram25_checked : box10569_13_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram25_run box10569_13_gram25_left_eq box10569_13_gram25_right_eq box10569_13_gram26_checked box10569_13_gram27_checked

private def box10569_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram24_right.bind (run row10569Orientation.signs 4 0x85baba94b9842130))).map Grid.toRows)
private def box10569_13_gram28_run0 : Option (Grid 12) := box10569_13_gram28_run0Rows.map Grid.ofRows
private theorem box10569_13_gram28_run0_eq : (box10569_13_gram24_right.bind (run row10569Orientation.signs 4 0x85baba94b9842130)) = box10569_13_gram28_run0 := by decide +kernel

private theorem box10569_13_gram28_run : box10569_13_gram24_right.bind (run row10569Orientation.signs 4 0x85baba94b9842130) = box10569_13_gram28_run0 :=
  box10569_13_gram28_run0_eq

private def box10569_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram28_run0 0 0 7 8 (117755145816159) false).map Grid.toRows)
private def box10569_13_gram28_left : Option (Grid 12) := box10569_13_gram28_leftRows.map Grid.ofRows
private theorem box10569_13_gram28_left_eq : splitChild? row10569Orientation.signs box10569_13_gram28_run0 0 0 7 8 (117755145816159) false = box10569_13_gram28_left := by decide +kernel

private def box10569_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram28_run0 0 0 7 8 (117755145816159) true).map Grid.toRows)
private def box10569_13_gram28_right : Option (Grid 12) := box10569_13_gram28_rightRows.map Grid.ofRows
private theorem box10569_13_gram28_right_eq : splitChild? row10569Orientation.signs box10569_13_gram28_run0 0 0 7 8 (117755145816159) true = box10569_13_gram28_right := by decide +kernel

private def box10569_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram28_left.bind (run row10569Orientation.signs 17 0x321032ba21b9b3a892b6b296a2b5b295ba94b984987492b1a38798a4b184a8748174))).map Grid.toRows)
private def box10569_13_gram29_run0 : Option (Grid 12) := box10569_13_gram29_run0Rows.map Grid.ofRows
private theorem box10569_13_gram29_run0_eq : (box10569_13_gram28_left.bind (run row10569Orientation.signs 17 0x321032ba21b9b3a892b6b296a2b5b295ba94b984987492b1a38798a4b184a8748174)) = box10569_13_gram29_run0 := by decide +kernel

private theorem box10569_13_gram29_run : box10569_13_gram28_left.bind (run row10569Orientation.signs 17 0x321032ba21b9b3a892b6b296a2b5b295ba94b984987492b1a38798a4b184a8748174) = box10569_13_gram29_run0 :=
  box10569_13_gram29_run0_eq

def box10569_13_gram29 : Tree 12 := .close 17 0x321032ba21b9b3a892b6b296a2b5b295ba94b984987492b1a38798a4b184a8748174
private theorem box10569_13_gram29_checked : box10569_13_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram29_run (by decide +kernel)

private def box10569_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram28_right.bind (run row10569Orientation.signs 29 0xb062605260a850a8b08465a3b293a0939031403163903290923086ba85ba63ba53bab3a893a863a853a843a893a7a387ba94ba84b9849874a873))).map Grid.toRows)
private def box10569_13_gram30_run0 : Option (Grid 12) := box10569_13_gram30_run0Rows.map Grid.ofRows
private theorem box10569_13_gram30_run0_eq : (box10569_13_gram28_right.bind (run row10569Orientation.signs 29 0xb062605260a850a8b08465a3b293a0939031403163903290923086ba85ba63ba53bab3a893a863a853a843a893a7a387ba94ba84b9849874a873)) = box10569_13_gram30_run0 := by decide +kernel

private theorem box10569_13_gram30_run : box10569_13_gram28_right.bind (run row10569Orientation.signs 29 0xb062605260a850a8b08465a3b293a0939031403163903290923086ba85ba63ba53bab3a893a863a853a843a893a7a387ba94ba84b9849874a873) = box10569_13_gram30_run0 :=
  box10569_13_gram30_run0_eq

def box10569_13_gram30 : Tree 12 := .close 29 0xb062605260a850a8b08465a3b293a0939031403163903290923086ba85ba63ba53bab3a893a863a853a843a893a7a387ba94ba84b9849874a873
private theorem box10569_13_gram30_checked : box10569_13_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram30_run (by decide +kernel)

def box10569_13_gram28 : Tree 12 := .split 4 0x85baba94b9842130 7 8 (117755145816159) box10569_13_gram29 box10569_13_gram30
private theorem box10569_13_gram28_checked : box10569_13_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram28_run box10569_13_gram28_left_eq box10569_13_gram28_right_eq box10569_13_gram29_checked box10569_13_gram30_checked

def box10569_13_gram24 : Tree 12 := .split 32 0x3290923090a49031403193a893a7a3974397438787a393a893a7a39793a893a7a39793a893a7a39793a893a7a39793a893a7a397a04193a893a7a397a1747183 4 11 (-104269197212973) box10569_13_gram25 box10569_13_gram28
private theorem box10569_13_gram24_checked : box10569_13_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram24_run box10569_13_gram24_left_eq box10569_13_gram24_right_eq box10569_13_gram25_checked box10569_13_gram28_checked

private def box10569_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram23_right.bind (run row10569Orientation.signs 27 0x87a380a340313290a3974397903193a893a7a39793a853a860a893a7a39793a7a39785ba93a8b2a690a4ba94b984b0747083b7914031))).map Grid.toRows)
private def box10569_13_gram31_run0 : Option (Grid 12) := box10569_13_gram31_run0Rows.map Grid.ofRows
private theorem box10569_13_gram31_run0_eq : (box10569_13_gram23_right.bind (run row10569Orientation.signs 27 0x87a380a340313290a3974397903193a893a7a39793a853a860a893a7a39793a7a39785ba93a8b2a690a4ba94b984b0747083b7914031)) = box10569_13_gram31_run0 := by decide +kernel

private theorem box10569_13_gram31_run : box10569_13_gram23_right.bind (run row10569Orientation.signs 27 0x87a380a340313290a3974397903193a893a7a39793a853a860a893a7a39793a7a39785ba93a8b2a690a4ba94b984b0747083b7914031) = box10569_13_gram31_run0 :=
  box10569_13_gram31_run0_eq

private def box10569_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram31_run0 0 0 4 11 (-82387224324217) false).map Grid.toRows)
private def box10569_13_gram31_left : Option (Grid 12) := box10569_13_gram31_leftRows.map Grid.ofRows
private theorem box10569_13_gram31_left_eq : splitChild? row10569Orientation.signs box10569_13_gram31_run0 0 0 4 11 (-82387224324217) false = box10569_13_gram31_left := by decide +kernel

private def box10569_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram31_run0 0 0 4 11 (-82387224324217) true).map Grid.toRows)
private def box10569_13_gram31_right : Option (Grid 12) := box10569_13_gram31_rightRows.map Grid.ofRows
private theorem box10569_13_gram31_right_eq : splitChild? row10569Orientation.signs box10569_13_gram31_run0 0 0 4 11 (-82387224324217) true = box10569_13_gram31_right := by decide +kernel

private def box10569_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram31_left.bind (run row10569Orientation.signs 5 0x86bab2a698b4ba942130))).map Grid.toRows)
private def box10569_13_gram32_run0 : Option (Grid 12) := box10569_13_gram32_run0Rows.map Grid.ofRows
private theorem box10569_13_gram32_run0_eq : (box10569_13_gram31_left.bind (run row10569Orientation.signs 5 0x86bab2a698b4ba942130)) = box10569_13_gram32_run0 := by decide +kernel

private theorem box10569_13_gram32_run : box10569_13_gram31_left.bind (run row10569Orientation.signs 5 0x86bab2a698b4ba942130) = box10569_13_gram32_run0 :=
  box10569_13_gram32_run0_eq

private def box10569_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram32_run0 0 0 7 8 (117755145816159) false).map Grid.toRows)
private def box10569_13_gram32_left : Option (Grid 12) := box10569_13_gram32_leftRows.map Grid.ofRows
private theorem box10569_13_gram32_left_eq : splitChild? row10569Orientation.signs box10569_13_gram32_run0 0 0 7 8 (117755145816159) false = box10569_13_gram32_left := by decide +kernel

private def box10569_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram32_run0 0 0 7 8 (117755145816159) true).map Grid.toRows)
private def box10569_13_gram32_right : Option (Grid 12) := box10569_13_gram32_rightRows.map Grid.ofRows
private theorem box10569_13_gram32_right_eq : splitChild? row10569Orientation.signs box10569_13_gram32_run0 0 0 7 8 (117755145816159) true = box10569_13_gram32_right := by decide +kernel

private def box10569_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram32_left.bind (run row10569Orientation.signs 26 0x321032ba21b992b6b296b2a3a25392b1b2a132a0329053bab3a893a853a8b387a387a2b5ba94b984b784b184a874987481747183))).map Grid.toRows)
private def box10569_13_gram33_run0 : Option (Grid 12) := box10569_13_gram33_run0Rows.map Grid.ofRows
private theorem box10569_13_gram33_run0_eq : (box10569_13_gram32_left.bind (run row10569Orientation.signs 26 0x321032ba21b992b6b296b2a3a25392b1b2a132a0329053bab3a893a853a8b387a387a2b5ba94b984b784b184a874987481747183)) = box10569_13_gram33_run0 := by decide +kernel

private theorem box10569_13_gram33_run : box10569_13_gram32_left.bind (run row10569Orientation.signs 26 0x321032ba21b992b6b296b2a3a25392b1b2a132a0329053bab3a893a853a8b387a387a2b5ba94b984b784b184a874987481747183) = box10569_13_gram33_run0 :=
  box10569_13_gram33_run0_eq

def box10569_13_gram33 : Tree 12 := .close 26 0x321032ba21b992b6b296b2a3a25392b1b2a132a0329053bab3a893a853a8b387a387a2b5ba94b984b784b184a874987481747183
private theorem box10569_13_gram33_checked : box10569_13_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram33_run (by decide +kernel)

private def box10569_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram32_right.bind (run row10569Orientation.signs 27 0x312021bab19832a6a2b591a481a4a174b2a37183a25332a053bab3a863a853a8a387a2b598a481a4ba94b9849874a17481747183a873))).map Grid.toRows)
private def box10569_13_gram34_run0 : Option (Grid 12) := box10569_13_gram34_run0Rows.map Grid.ofRows
private theorem box10569_13_gram34_run0_eq : (box10569_13_gram32_right.bind (run row10569Orientation.signs 27 0x312021bab19832a6a2b591a481a4a174b2a37183a25332a053bab3a863a853a8a387a2b598a481a4ba94b9849874a17481747183a873)) = box10569_13_gram34_run0 := by decide +kernel

private theorem box10569_13_gram34_run : box10569_13_gram32_right.bind (run row10569Orientation.signs 27 0x312021bab19832a6a2b591a481a4a174b2a37183a25332a053bab3a863a853a8a387a2b598a481a4ba94b9849874a17481747183a873) = box10569_13_gram34_run0 :=
  box10569_13_gram34_run0_eq

def box10569_13_gram34 : Tree 12 := .close 27 0x312021bab19832a6a2b591a481a4a174b2a37183a25332a053bab3a863a853a8a387a2b598a481a4ba94b9849874a17481747183a873
private theorem box10569_13_gram34_checked : box10569_13_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram34_run (by decide +kernel)

def box10569_13_gram32 : Tree 12 := .split 5 0x86bab2a698b4ba942130 7 8 (117755145816159) box10569_13_gram33 box10569_13_gram34
private theorem box10569_13_gram32_checked : box10569_13_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram32_run box10569_13_gram32_left_eq box10569_13_gram32_right_eq box10569_13_gram33_checked box10569_13_gram34_checked

private def box10569_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram31_right.bind (run row10569Orientation.signs 29 0xa82082a6a2b5a0b55062b2a065a860a850a882b6a2b5b2a3a253b06232a086ba53ba85b953b9b3a8b387b2a6a2b598b4ba94b794b984b784b084))).map Grid.toRows)
private def box10569_13_gram35_run0 : Option (Grid 12) := box10569_13_gram35_run0Rows.map Grid.ofRows
private theorem box10569_13_gram35_run0_eq : (box10569_13_gram31_right.bind (run row10569Orientation.signs 29 0xa82082a6a2b5a0b55062b2a065a860a850a882b6a2b5b2a3a253b06232a086ba53ba85b953b9b3a8b387b2a6a2b598b4ba94b794b984b784b084)) = box10569_13_gram35_run0 := by decide +kernel

private theorem box10569_13_gram35_run : box10569_13_gram31_right.bind (run row10569Orientation.signs 29 0xa82082a6a2b5a0b55062b2a065a860a850a882b6a2b5b2a3a253b06232a086ba53ba85b953b9b3a8b387b2a6a2b598b4ba94b794b984b784b084) = box10569_13_gram35_run0 :=
  box10569_13_gram35_run0_eq

def box10569_13_gram35 : Tree 12 := .close 29 0xa82082a6a2b5a0b55062b2a065a860a850a882b6a2b5b2a3a253b06232a086ba53ba85b953b9b3a8b387b2a6a2b598b4ba94b794b984b784b084
private theorem box10569_13_gram35_checked : box10569_13_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram31_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram35_run (by decide +kernel)

def box10569_13_gram31 : Tree 12 := .split 27 0x87a380a340313290a3974397903193a893a7a39793a853a860a893a7a39793a7a39785ba93a8b2a690a4ba94b984b0747083b7914031 4 11 (-82387224324217) box10569_13_gram32 box10569_13_gram35
private theorem box10569_13_gram31_checked : box10569_13_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram31_run box10569_13_gram31_left_eq box10569_13_gram31_right_eq box10569_13_gram32_checked box10569_13_gram35_checked

def box10569_13_gram23 : Tree 12 := .split 24 0x43974387b0a691a487a380a3a04193a7a397a174718393a893a7a387708487a3632060a8a387b784b18498748174a873 4 11 (-93328210768595) box10569_13_gram24 box10569_13_gram31
private theorem box10569_13_gram23_checked : box10569_13_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram23_run box10569_13_gram23_left_eq box10569_13_gram23_right_eq box10569_13_gram24_checked box10569_13_gram31_checked

def box10569_13_gram17 : Tree 12 := .split 0 0x0 7 8 (108989468240896) box10569_13_gram18 box10569_13_gram23
private theorem box10569_13_gram17_checked : box10569_13_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram17_run box10569_13_gram17_left_eq box10569_13_gram17_right_eq box10569_13_gram18_checked box10569_13_gram23_checked

private def box10569_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram16_right.bind (run row10569Orientation.signs 5 0x85ba87a398b4ba94b984))).map Grid.toRows)
private def box10569_13_gram36_run0 : Option (Grid 12) := box10569_13_gram36_run0Rows.map Grid.ofRows
private theorem box10569_13_gram36_run0_eq : (box10569_13_gram16_right.bind (run row10569Orientation.signs 5 0x85ba87a398b4ba94b984)) = box10569_13_gram36_run0 := by decide +kernel

private theorem box10569_13_gram36_run : box10569_13_gram16_right.bind (run row10569Orientation.signs 5 0x85ba87a398b4ba94b984) = box10569_13_gram36_run0 :=
  box10569_13_gram36_run0_eq

private def box10569_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram36_run0 0 0 7 8 (108325060127260) false).map Grid.toRows)
private def box10569_13_gram36_left : Option (Grid 12) := box10569_13_gram36_leftRows.map Grid.ofRows
private theorem box10569_13_gram36_left_eq : splitChild? row10569Orientation.signs box10569_13_gram36_run0 0 0 7 8 (108325060127260) false = box10569_13_gram36_left := by decide +kernel

private def box10569_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram36_run0 0 0 7 8 (108325060127260) true).map Grid.toRows)
private def box10569_13_gram36_right : Option (Grid 12) := box10569_13_gram36_rightRows.map Grid.ofRows
private theorem box10569_13_gram36_right_eq : splitChild? row10569Orientation.signs box10569_13_gram36_run0 0 0 7 8 (108325060127260) true = box10569_13_gram36_right := by decide +kernel

private def box10569_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram36_left.bind (run row10569Orientation.signs 2 0x85baba85))).map Grid.toRows)
private def box10569_13_gram37_run0 : Option (Grid 12) := box10569_13_gram37_run0Rows.map Grid.ofRows
private theorem box10569_13_gram37_run0_eq : (box10569_13_gram36_left.bind (run row10569Orientation.signs 2 0x85baba85)) = box10569_13_gram37_run0 := by decide +kernel

private theorem box10569_13_gram37_run : box10569_13_gram36_left.bind (run row10569Orientation.signs 2 0x85baba85) = box10569_13_gram37_run0 :=
  box10569_13_gram37_run0_eq

private def box10569_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram37_run0 0 0 4 11 (-49564264991084) false).map Grid.toRows)
private def box10569_13_gram37_left : Option (Grid 12) := box10569_13_gram37_leftRows.map Grid.ofRows
private theorem box10569_13_gram37_left_eq : splitChild? row10569Orientation.signs box10569_13_gram37_run0 0 0 4 11 (-49564264991084) false = box10569_13_gram37_left := by decide +kernel

private def box10569_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram37_run0 0 0 4 11 (-49564264991084) true).map Grid.toRows)
private def box10569_13_gram37_right : Option (Grid 12) := box10569_13_gram37_rightRows.map Grid.ofRows
private theorem box10569_13_gram37_right_eq : splitChild? row10569Orientation.signs box10569_13_gram37_run0 0 0 4 11 (-49564264991084) true = box10569_13_gram37_right := by decide +kernel

private theorem box10569_13_gram38_run : box10569_13_gram37_left.bind (run row10569Orientation.signs 0 0x0) = box10569_13_gram37_left :=
  run_from_zero row10569Orientation.signs 0 box10569_13_gram37_left

private def box10569_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram37_left 0 0 7 8 (96118278867423) false).map Grid.toRows)
private def box10569_13_gram38_left : Option (Grid 12) := box10569_13_gram38_leftRows.map Grid.ofRows
private theorem box10569_13_gram38_left_eq : splitChild? row10569Orientation.signs box10569_13_gram37_left 0 0 7 8 (96118278867423) false = box10569_13_gram38_left := by decide +kernel

private def box10569_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_13_gram37_left 0 0 7 8 (96118278867423) true).map Grid.toRows)
private def box10569_13_gram38_right : Option (Grid 12) := box10569_13_gram38_rightRows.map Grid.ofRows
private theorem box10569_13_gram38_right_eq : splitChild? row10569Orientation.signs box10569_13_gram37_left 0 0 7 8 (96118278867423) true = box10569_13_gram38_right := by decide +kernel

private def box10569_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram38_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_13_gram39_run0 : Option (Grid 12) := box10569_13_gram39_run0Rows.map Grid.ofRows
private theorem box10569_13_gram39_run0_eq : (box10569_13_gram38_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_13_gram39_run0 := by decide +kernel

private theorem box10569_13_gram39_run : box10569_13_gram38_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_13_gram39_run0 :=
  box10569_13_gram39_run0_eq

def box10569_13_gram39 : Tree 12 := .close 2 0x30414387
private theorem box10569_13_gram39_checked : box10569_13_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box10569_13_gram39_run (by decide +kernel)

private def box10569_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram38_right.bind (run row10569Orientation.signs 32 0x20a882a68296a2b5a074b2a382a3a253a043704332a092304310b3a853a882a6a2b5ba8590849374a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183))).map Grid.toRows)
private def box10569_13_gram40_run0 : Option (Grid 12) := box10569_13_gram40_run0Rows.map Grid.ofRows
private theorem box10569_13_gram40_run0_eq : (box10569_13_gram38_right.bind (run row10569Orientation.signs 32 0x20a882a68296a2b5a074b2a382a3a253a043704332a092304310b3a853a882a6a2b5ba8590849374a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183)) = box10569_13_gram40_run0 := by decide +kernel

private def box10569_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram40_run0.bind (run row10569Orientation.signs 2 0x20a882a6))).map Grid.toRows)
private def box10569_13_gram40_run32 : Option (Grid 12) := box10569_13_gram40_run32Rows.map Grid.ofRows
private theorem box10569_13_gram40_run32_eq : (box10569_13_gram40_run0.bind (run row10569Orientation.signs 2 0x20a882a6)) = box10569_13_gram40_run32 := by decide +kernel

private theorem box10569_13_gram40_run : box10569_13_gram38_right.bind (run row10569Orientation.signs 34 0x20a882a68296a2b5a074b2a382a3a253a043704332a092304310b3a853a882a6a2b5ba8590849374a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183) = box10569_13_gram40_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0x20a882a68296a2b5a074b2a382a3a253a043704332a092304310b3a853a882a6a2b5ba8590849374a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183 box10569_13_gram40_run0_eq (box10569_13_gram40_run32_eq)

def box10569_13_gram40 : Tree 12 := .close 34 0x20a882a68296a2b5a074b2a382a3a253a043704332a092304310b3a853a882a6a2b5ba8590849374a043a041403186ba85b9a3874387b2a6ba94b984a8749874a1747183
private theorem box10569_13_gram40_checked : box10569_13_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram40_run (by decide +kernel)

def box10569_13_gram38 : Tree 12 := .split 0 0x0 7 8 (96118278867423) box10569_13_gram39 box10569_13_gram40
private theorem box10569_13_gram38_checked : box10569_13_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram38_run box10569_13_gram38_left_eq box10569_13_gram38_right_eq box10569_13_gram39_checked box10569_13_gram40_checked

private def box10569_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram37_right.bind (run row10569Orientation.signs 20 0x312021ba32a8a38782a6a2b582b5ba85a894b17486b985b9b2a6b2a598b4ba94b794b984b784b184))).map Grid.toRows)
private def box10569_13_gram41_run0 : Option (Grid 12) := box10569_13_gram41_run0Rows.map Grid.ofRows
private theorem box10569_13_gram41_run0_eq : (box10569_13_gram37_right.bind (run row10569Orientation.signs 20 0x312021ba32a8a38782a6a2b582b5ba85a894b17486b985b9b2a6b2a598b4ba94b794b984b784b184)) = box10569_13_gram41_run0 := by decide +kernel

private theorem box10569_13_gram41_run : box10569_13_gram37_right.bind (run row10569Orientation.signs 20 0x312021ba32a8a38782a6a2b582b5ba85a894b17486b985b9b2a6b2a598b4ba94b794b984b784b184) = box10569_13_gram41_run0 :=
  box10569_13_gram41_run0_eq

def box10569_13_gram41 : Tree 12 := .close 20 0x312021ba32a8a38782a6a2b582b5ba85a894b17486b985b9b2a6b2a598b4ba94b794b984b784b184
private theorem box10569_13_gram41_checked : box10569_13_gram41.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram41_run (by decide +kernel)

def box10569_13_gram37 : Tree 12 := .split 2 0x85baba85 4 11 (-49564264991084) box10569_13_gram38 box10569_13_gram41
private theorem box10569_13_gram37_checked : box10569_13_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box10569_13_gram37_run box10569_13_gram37_left_eq box10569_13_gram37_right_eq box10569_13_gram38_checked box10569_13_gram41_checked

private def box10569_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_13_gram36_right.bind (run row10569Orientation.signs 30 0x20a882a6a285a0855062a04182a085b995a865a882b6b2a682a6a2b5ba94a1747183a04186ba85b960a8b498b2a6ba94b9849874a17481747183a873))).map Grid.toRows)
private def box10569_13_gram42_run0 : Option (Grid 12) := box10569_13_gram42_run0Rows.map Grid.ofRows
private theorem box10569_13_gram42_run0_eq : (box10569_13_gram36_right.bind (run row10569Orientation.signs 30 0x20a882a6a285a0855062a04182a085b995a865a882b6b2a682a6a2b5ba94a1747183a04186ba85b960a8b498b2a6ba94b9849874a17481747183a873)) = box10569_13_gram42_run0 := by decide +kernel

private theorem box10569_13_gram42_run : box10569_13_gram36_right.bind (run row10569Orientation.signs 30 0x20a882a6a285a0855062a04182a085b995a865a882b6b2a682a6a2b5ba94a1747183a04186ba85b960a8b498b2a6ba94b9849874a17481747183a873) = box10569_13_gram42_run0 :=
  box10569_13_gram42_run0_eq

def box10569_13_gram42 : Tree 12 := .close 30 0x20a882a6a285a0855062a04182a085b995a865a882b6b2a682a6a2b5ba94a1747183a04186ba85b960a8b498b2a6ba94b9849874a17481747183a873
private theorem box10569_13_gram42_checked : box10569_13_gram42.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box10569_13_gram42_run (by decide +kernel)

def box10569_13_gram36 : Tree 12 := .split 5 0x85ba87a398b4ba94b984 7 8 (108325060127260) box10569_13_gram37 box10569_13_gram42
private theorem box10569_13_gram36_checked : box10569_13_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram36_run box10569_13_gram36_left_eq box10569_13_gram36_right_eq box10569_13_gram37_checked box10569_13_gram42_checked

def box10569_13_gram16 : Tree 12 := .split 4 0x90a4987481744380 4 11 (-71446237879839) box10569_13_gram17 box10569_13_gram36
private theorem box10569_13_gram16_checked : box10569_13_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram16_run box10569_13_gram16_left_eq box10569_13_gram16_right_eq box10569_13_gram17_checked box10569_13_gram36_checked

def box10569_13_gram14 : Tree 12 := .split 18 0x403143804310403143804310403143804310403143804310403143804310403143804031 7 8 (83911497607586) box10569_13_gram15 box10569_13_gram16
theorem box10569_13_gram14_checked : box10569_13_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_13_gram14_run box10569_13_gram14_left_eq box10569_13_gram14_right_eq box10569_13_gram15_checked box10569_13_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram434_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_1_gram435_run0 : Option (Grid 12) := box27686_1_gram435_run0Rows.map Grid.ofRows
private theorem box27686_1_gram435_run0_eq : (box27686_1_gram434_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_1_gram435_run0 := by decide +kernel

private theorem box27686_1_gram435_run : box27686_1_gram434_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_1_gram435_run0 :=
  box27686_1_gram435_run0_eq

private def box27686_1_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram435_run0 0 0 1 7 (-37896595626460) false).map Grid.toRows)
private def box27686_1_gram435_left : Option (Grid 12) := box27686_1_gram435_leftRows.map Grid.ofRows
private theorem box27686_1_gram435_left_eq : splitChild? row27686Orientation.signs box27686_1_gram435_run0 0 0 1 7 (-37896595626460) false = box27686_1_gram435_left := by decide +kernel

private def box27686_1_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram435_run0 0 0 1 7 (-37896595626460) true).map Grid.toRows)
private def box27686_1_gram435_right : Option (Grid 12) := box27686_1_gram435_rightRows.map Grid.ofRows
private theorem box27686_1_gram435_right_eq : splitChild? row27686Orientation.signs box27686_1_gram435_run0 0 0 1 7 (-37896595626460) true = box27686_1_gram435_right := by decide +kernel

private def box27686_1_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram435_left.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_1_gram436_run0 : Option (Grid 12) := box27686_1_gram436_run0Rows.map Grid.ofRows
private theorem box27686_1_gram436_run0_eq : (box27686_1_gram435_left.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_1_gram436_run0 := by decide +kernel

private theorem box27686_1_gram436_run : box27686_1_gram435_left.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_1_gram436_run0 :=
  box27686_1_gram436_run0_eq

private def box27686_1_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram436_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram436_left : Option (Grid 12) := box27686_1_gram436_leftRows.map Grid.ofRows
private theorem box27686_1_gram436_left_eq : splitChild? row27686Orientation.signs box27686_1_gram436_run0 0 0 1 10 (85399659460456) false = box27686_1_gram436_left := by decide +kernel

private def box27686_1_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram436_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram436_right : Option (Grid 12) := box27686_1_gram436_rightRows.map Grid.ofRows
private theorem box27686_1_gram436_right_eq : splitChild? row27686Orientation.signs box27686_1_gram436_run0 0 0 1 10 (85399659460456) true = box27686_1_gram436_right := by decide +kernel

private def box27686_1_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram436_left.bind (run row27686Orientation.signs 26 0x81a781979784718498749174978387a184718741973184909840718491748174978384a1a48140818490984084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram437_run0 : Option (Grid 12) := box27686_1_gram437_run0Rows.map Grid.ofRows
private theorem box27686_1_gram437_run0_eq : (box27686_1_gram436_left.bind (run row27686Orientation.signs 26 0x81a781979784718498749174978387a184718741973184909840718491748174978384a1a48140818490984084a7807387a1a471)) = box27686_1_gram437_run0 := by decide +kernel

private theorem box27686_1_gram437_run : box27686_1_gram436_left.bind (run row27686Orientation.signs 26 0x81a781979784718498749174978387a184718741973184909840718491748174978384a1a48140818490984084a7807387a1a471) = box27686_1_gram437_run0 :=
  box27686_1_gram437_run0_eq

def box27686_1_gram437 : Tree 12 := .close 26 0x81a781979784718498749174978387a184718741973184909840718491748174978384a1a48140818490984084a7807387a1a471
private theorem box27686_1_gram437_checked : box27686_1_gram437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram436_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram437_run (by decide +kernel)

private def box27686_1_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram436_right.bind (run row27686Orientation.signs 32 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783917387a19871973191748193978387a1987181939173987197319174978391739871973191749783403198408493847343714031983043a7807387a1a471a371))).map Grid.toRows)
private def box27686_1_gram438_run0 : Option (Grid 12) := box27686_1_gram438_run0Rows.map Grid.ofRows
private theorem box27686_1_gram438_run0_eq : (box27686_1_gram436_right.bind (run row27686Orientation.signs 32 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783917387a19871973191748193978387a1987181939173987197319174978391739871973191749783403198408493847343714031983043a7807387a1a471a371)) = box27686_1_gram438_run0 := by decide +kernel

private def box27686_1_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram438_run0.bind (run row27686Orientation.signs 32 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783))).map Grid.toRows)
private def box27686_1_gram438_run32 : Option (Grid 12) := box27686_1_gram438_run32Rows.map Grid.ofRows
private theorem box27686_1_gram438_run32_eq : (box27686_1_gram438_run0.bind (run row27686Orientation.signs 32 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783)) = box27686_1_gram438_run32 := by decide +kernel

private def box27686_1_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram438_run32.bind (run row27686Orientation.signs 14 0x71a881a7a184817487a1a481a4718471874184909840718481939173))).map Grid.toRows)
private def box27686_1_gram438_run64 : Option (Grid 12) := box27686_1_gram438_run64Rows.map Grid.ofRows
private theorem box27686_1_gram438_run64_eq : (box27686_1_gram438_run32.bind (run row27686Orientation.signs 14 0x71a881a7a184817487a1a481a4718471874184909840718481939173)) = box27686_1_gram438_run64 := by decide +kernel

private theorem box27686_1_gram438_run : box27686_1_gram436_right.bind (run row27686Orientation.signs 78 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783917387a19871973191748193978387a1987181939173987197319174978391739871973191749783403198408493847343714031983043a7807387a1a471a371) = box27686_1_gram438_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783917387a19871973191748193978387a1987181939173987197319174978391739871973191749783403198408493847343714031983043a7807387a1a471a371 box27686_1_gram438_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783 box27686_1_gram438_run32_eq (box27686_1_gram438_run64_eq))

def box27686_1_gram438 : Tree 12 := .close 78 0x71a881a7a184817487a1a481a4718471874184909840718481939173807387a18091408198718471874197319031849084a79174819397839173807387a187918091987197319031917481939783917387a198719731917481939783917387a19871973191748193978387a1987181939173987197319174978391739871973191749783403198408493847343714031983043a7807387a1a471a371
private theorem box27686_1_gram438_checked : box27686_1_gram438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram436_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram438_run (by decide +kernel)

def box27686_1_gram436 : Tree 12 := .split 3 0x847143717031 1 10 (85399659460456) box27686_1_gram437 box27686_1_gram438
private theorem box27686_1_gram436_checked : box27686_1_gram436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram435_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram436_run box27686_1_gram436_left_eq box27686_1_gram436_right_eq box27686_1_gram437_checked box27686_1_gram438_checked

private def box27686_1_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram435_right.bind (run row27686Orientation.signs 9 0x2130321021303210217321303210a2732173))).map Grid.toRows)
private def box27686_1_gram439_run0 : Option (Grid 12) := box27686_1_gram439_run0Rows.map Grid.ofRows
private theorem box27686_1_gram439_run0_eq : (box27686_1_gram435_right.bind (run row27686Orientation.signs 9 0x2130321021303210217321303210a2732173)) = box27686_1_gram439_run0 := by decide +kernel

private theorem box27686_1_gram439_run : box27686_1_gram435_right.bind (run row27686Orientation.signs 9 0x2130321021303210217321303210a2732173) = box27686_1_gram439_run0 :=
  box27686_1_gram439_run0_eq

private def box27686_1_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram439_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram439_left : Option (Grid 12) := box27686_1_gram439_leftRows.map Grid.ofRows
private theorem box27686_1_gram439_left_eq : splitChild? row27686Orientation.signs box27686_1_gram439_run0 0 0 1 10 (85399659460456) false = box27686_1_gram439_left := by decide +kernel

private def box27686_1_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram439_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram439_right : Option (Grid 12) := box27686_1_gram439_rightRows.map Grid.ofRows
private theorem box27686_1_gram439_right_eq : splitChild? row27686Orientation.signs box27686_1_gram439_run0 0 0 1 10 (85399659460456) true = box27686_1_gram439_right := by decide +kernel

private def box27686_1_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram439_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_1_gram440_run0 : Option (Grid 12) := box27686_1_gram440_run0Rows.map Grid.ofRows
private theorem box27686_1_gram440_run0_eq : (box27686_1_gram439_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_1_gram440_run0 := by decide +kernel

private theorem box27686_1_gram440_run : box27686_1_gram439_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_1_gram440_run0 :=
  box27686_1_gram440_run0_eq

private def box27686_1_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram440_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram440_left : Option (Grid 12) := box27686_1_gram440_leftRows.map Grid.ofRows
private theorem box27686_1_gram440_left_eq : splitChild? row27686Orientation.signs box27686_1_gram440_run0 0 0 3 7 (70578587032875) false = box27686_1_gram440_left := by decide +kernel

private def box27686_1_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram440_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram440_right : Option (Grid 12) := box27686_1_gram440_rightRows.map Grid.ofRows
private theorem box27686_1_gram440_right_eq : splitChild? row27686Orientation.signs box27686_1_gram440_run0 0 0 3 7 (70578587032875) true = box27686_1_gram440_right := by decide +kernel

private def box27686_1_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram440_left.bind (run row27686Orientation.signs 32 0x6321213032106387618721868675617582658673827361735263763263a8a6858571a62186212130321086a561a585738273a6537653635287a1a271213063203210527381736072703287a1213032108173217376536372a37153717031))).map Grid.toRows)
private def box27686_1_gram441_run0 : Option (Grid 12) := box27686_1_gram441_run0Rows.map Grid.ofRows
private theorem box27686_1_gram441_run0_eq : (box27686_1_gram440_left.bind (run row27686Orientation.signs 32 0x6321213032106387618721868675617582658673827361735263763263a8a6858571a62186212130321086a561a585738273a6537653635287a1a271213063203210527381736072703287a1213032108173217376536372a37153717031)) = box27686_1_gram441_run0 := by decide +kernel

private def box27686_1_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram441_run0.bind (run row27686Orientation.signs 15 0x6321213032106387618721868675617582658673827361735263763263a8))).map Grid.toRows)
private def box27686_1_gram441_run32 : Option (Grid 12) := box27686_1_gram441_run32Rows.map Grid.ofRows
private theorem box27686_1_gram441_run32_eq : (box27686_1_gram441_run0.bind (run row27686Orientation.signs 15 0x6321213032106387618721868675617582658673827361735263763263a8)) = box27686_1_gram441_run32 := by decide +kernel

private theorem box27686_1_gram441_run : box27686_1_gram440_left.bind (run row27686Orientation.signs 47 0x6321213032106387618721868675617582658673827361735263763263a8a6858571a62186212130321086a561a585738273a6537653635287a1a271213063203210527381736072703287a1213032108173217376536372a37153717031) = box27686_1_gram441_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x6321213032106387618721868675617582658673827361735263763263a8a6858571a62186212130321086a561a585738273a6537653635287a1a271213063203210527381736072703287a1213032108173217376536372a37153717031 box27686_1_gram441_run0_eq (box27686_1_gram441_run32_eq)

def box27686_1_gram441 : Tree 12 := .close 47 0x6321213032106387618721868675617582658673827361735263763263a8a6858571a62186212130321086a561a585738273a6537653635287a1a271213063203210527381736072703287a1213032108173217376536372a37153717031
private theorem box27686_1_gram441_checked : box27686_1_gram441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram440_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram441_run (by decide +kernel)

private def box27686_1_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram440_right.bind (run row27686Orientation.signs 7 0x9783983021303210817321738073))).map Grid.toRows)
private def box27686_1_gram442_run0 : Option (Grid 12) := box27686_1_gram442_run0Rows.map Grid.ofRows
private theorem box27686_1_gram442_run0_eq : (box27686_1_gram440_right.bind (run row27686Orientation.signs 7 0x9783983021303210817321738073)) = box27686_1_gram442_run0 := by decide +kernel

private theorem box27686_1_gram442_run : box27686_1_gram440_right.bind (run row27686Orientation.signs 7 0x9783983021303210817321738073) = box27686_1_gram442_run0 :=
  box27686_1_gram442_run0_eq

private def box27686_1_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram442_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram442_left : Option (Grid 12) := box27686_1_gram442_leftRows.map Grid.ofRows
private theorem box27686_1_gram442_left_eq : splitChild? row27686Orientation.signs box27686_1_gram442_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram442_left := by decide +kernel

private def box27686_1_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram442_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram442_right : Option (Grid 12) := box27686_1_gram442_rightRows.map Grid.ofRows
private theorem box27686_1_gram442_right_eq : splitChild? row27686Orientation.signs box27686_1_gram442_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram442_right := by decide +kernel

private def box27686_1_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram442_left.bind (run row27686Orientation.signs 32 0x8174817387a18490819391738173807387a1987187419731903140319180917484938193978381738073984387a184a1987143718490918043a784a59174857380738571a4715471a3717031))).map Grid.toRows)
private def box27686_1_gram443_run0 : Option (Grid 12) := box27686_1_gram443_run0Rows.map Grid.ofRows
private theorem box27686_1_gram443_run0_eq : (box27686_1_gram442_left.bind (run row27686Orientation.signs 32 0x8174817387a18490819391738173807387a1987187419731903140319180917484938193978381738073984387a184a1987143718490918043a784a59174857380738571a4715471a3717031)) = box27686_1_gram443_run0 := by decide +kernel

private def box27686_1_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram443_run0.bind (run row27686Orientation.signs 6 0x8174817387a1849081939173))).map Grid.toRows)
private def box27686_1_gram443_run32 : Option (Grid 12) := box27686_1_gram443_run32Rows.map Grid.ofRows
private theorem box27686_1_gram443_run32_eq : (box27686_1_gram443_run0.bind (run row27686Orientation.signs 6 0x8174817387a1849081939173)) = box27686_1_gram443_run32 := by decide +kernel

private theorem box27686_1_gram443_run : box27686_1_gram442_left.bind (run row27686Orientation.signs 38 0x8174817387a18490819391738173807387a1987187419731903140319180917484938193978381738073984387a184a1987143718490918043a784a59174857380738571a4715471a3717031) = box27686_1_gram443_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x8174817387a18490819391738173807387a1987187419731903140319180917484938193978381738073984387a184a1987143718490918043a784a59174857380738571a4715471a3717031 box27686_1_gram443_run0_eq (box27686_1_gram443_run32_eq)

def box27686_1_gram443 : Tree 12 := .close 38 0x8174817387a18490819391738173807387a1987187419731903140319180917484938193978381738073984387a184a1987143718490918043a784a59174857380738571a4715471a3717031
private theorem box27686_1_gram443_checked : box27686_1_gram443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram442_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram443_run (by decide +kernel)

private def box27686_1_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram442_right.bind (run row27686Orientation.signs 31 0x528686758265827352637632321063a886a5a6858573a65386537653635287a185715371213063203210527381732173607287a175a1a371537176517031))).map Grid.toRows)
private def box27686_1_gram444_run0 : Option (Grid 12) := box27686_1_gram444_run0Rows.map Grid.ofRows
private theorem box27686_1_gram444_run0_eq : (box27686_1_gram442_right.bind (run row27686Orientation.signs 31 0x528686758265827352637632321063a886a5a6858573a65386537653635287a185715371213063203210527381732173607287a175a1a371537176517031)) = box27686_1_gram444_run0 := by decide +kernel

private theorem box27686_1_gram444_run : box27686_1_gram442_right.bind (run row27686Orientation.signs 31 0x528686758265827352637632321063a886a5a6858573a65386537653635287a185715371213063203210527381732173607287a175a1a371537176517031) = box27686_1_gram444_run0 :=
  box27686_1_gram444_run0_eq

def box27686_1_gram444 : Tree 12 := .close 31 0x528686758265827352637632321063a886a5a6858573a65386537653635287a185715371213063203210527381732173607287a175a1a371537176517031
private theorem box27686_1_gram444_checked : box27686_1_gram444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram442_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram444_run (by decide +kernel)

def box27686_1_gram442 : Tree 12 := .split 7 0x9783983021303210817321738073 1 7 (-26020829667961) box27686_1_gram443 box27686_1_gram444
private theorem box27686_1_gram442_checked : box27686_1_gram442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram440_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram442_run box27686_1_gram442_left_eq box27686_1_gram442_right_eq box27686_1_gram443_checked box27686_1_gram444_checked

def box27686_1_gram440 : Tree 12 := .split 2 0x87a175a1 3 7 (70578587032875) box27686_1_gram441 box27686_1_gram442
private theorem box27686_1_gram440_checked : box27686_1_gram440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram439_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram440_run box27686_1_gram440_left_eq box27686_1_gram440_right_eq box27686_1_gram441_checked box27686_1_gram442_checked

private def box27686_1_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram439_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_1_gram445_run0 : Option (Grid 12) := box27686_1_gram445_run0Rows.map Grid.ofRows
private theorem box27686_1_gram445_run0_eq : (box27686_1_gram439_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_1_gram445_run0 := by decide +kernel

private theorem box27686_1_gram445_run : box27686_1_gram439_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_1_gram445_run0 :=
  box27686_1_gram445_run0_eq

private def box27686_1_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram445_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram445_left : Option (Grid 12) := box27686_1_gram445_leftRows.map Grid.ofRows
private theorem box27686_1_gram445_left_eq : splitChild? row27686Orientation.signs box27686_1_gram445_run0 0 0 3 7 (70578587032875) false = box27686_1_gram445_left := by decide +kernel

private def box27686_1_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram445_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram445_right : Option (Grid 12) := box27686_1_gram445_rightRows.map Grid.ofRows
private theorem box27686_1_gram445_right_eq : splitChild? row27686Orientation.signs box27686_1_gram445_run0 0 0 3 7 (70578587032875) true = box27686_1_gram445_right := by decide +kernel

private def box27686_1_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram445_left.bind (run row27686Orientation.signs 32 0x81628132826121303210618721866175827386717621321061a587a1a62161a5a2738173a6537653635287a12130632032105273817321736072703287a1a37153717031))).map Grid.toRows)
private def box27686_1_gram446_run0 : Option (Grid 12) := box27686_1_gram446_run0Rows.map Grid.ofRows
private theorem box27686_1_gram446_run0_eq : (box27686_1_gram445_left.bind (run row27686Orientation.signs 32 0x81628132826121303210618721866175827386717621321061a587a1a62161a5a2738173a6537653635287a12130632032105273817321736072703287a1a37153717031)) = box27686_1_gram446_run0 := by decide +kernel

private def box27686_1_gram446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram446_run0.bind (run row27686Orientation.signs 2 0x81628132))).map Grid.toRows)
private def box27686_1_gram446_run32 : Option (Grid 12) := box27686_1_gram446_run32Rows.map Grid.ofRows
private theorem box27686_1_gram446_run32_eq : (box27686_1_gram446_run0.bind (run row27686Orientation.signs 2 0x81628132)) = box27686_1_gram446_run32 := by decide +kernel

private theorem box27686_1_gram446_run : box27686_1_gram445_left.bind (run row27686Orientation.signs 34 0x81628132826121303210618721866175827386717621321061a587a1a62161a5a2738173a6537653635287a12130632032105273817321736072703287a1a37153717031) = box27686_1_gram446_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x81628132826121303210618721866175827386717621321061a587a1a62161a5a2738173a6537653635287a12130632032105273817321736072703287a1a37153717031 box27686_1_gram446_run0_eq (box27686_1_gram446_run32_eq)

def box27686_1_gram446 : Tree 12 := .close 34 0x81628132826121303210618721866175827386717621321061a587a1a62161a5a2738173a6537653635287a12130632032105273817321736072703287a1a37153717031
private theorem box27686_1_gram446_checked : box27686_1_gram446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram445_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram446_run (by decide +kernel)

private def box27686_1_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram445_right.bind (run row27686Orientation.signs 6 0x923032108173217387a18471))).map Grid.toRows)
private def box27686_1_gram447_run0 : Option (Grid 12) := box27686_1_gram447_run0Rows.map Grid.ofRows
private theorem box27686_1_gram447_run0_eq : (box27686_1_gram445_right.bind (run row27686Orientation.signs 6 0x923032108173217387a18471)) = box27686_1_gram447_run0 := by decide +kernel

private theorem box27686_1_gram447_run : box27686_1_gram445_right.bind (run row27686Orientation.signs 6 0x923032108173217387a18471) = box27686_1_gram447_run0 :=
  box27686_1_gram447_run0_eq

private def box27686_1_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram447_run0 0 0 1 7 (-26020829667961) false).map Grid.toRows)
private def box27686_1_gram447_left : Option (Grid 12) := box27686_1_gram447_leftRows.map Grid.ofRows
private theorem box27686_1_gram447_left_eq : splitChild? row27686Orientation.signs box27686_1_gram447_run0 0 0 1 7 (-26020829667961) false = box27686_1_gram447_left := by decide +kernel

private def box27686_1_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram447_run0 0 0 1 7 (-26020829667961) true).map Grid.toRows)
private def box27686_1_gram447_right : Option (Grid 12) := box27686_1_gram447_rightRows.map Grid.ofRows
private theorem box27686_1_gram447_right_eq : splitChild? row27686Orientation.signs box27686_1_gram447_run0 0 0 1 7 (-26020829667961) true = box27686_1_gram447_right := by decide +kernel

private def box27686_1_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram447_left.bind (run row27686Orientation.signs 32 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a1984091748193978352739173807387a184a198719731403191748493a9839783847381739143a07287a153714371984084a743a7a2738173a073807387a175a1a4715471a3717031))).map Grid.toRows)
private def box27686_1_gram448_run0 : Option (Grid 12) := box27686_1_gram448_run0Rows.map Grid.ofRows
private theorem box27686_1_gram448_run0_eq : (box27686_1_gram447_left.bind (run row27686Orientation.signs 32 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a1984091748193978352739173807387a184a198719731403191748493a9839783847381739143a07287a153714371984084a743a7a2738173a073807387a175a1a4715471a3717031)) = box27686_1_gram448_run0 := by decide +kernel

private def box27686_1_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram448_run0.bind (run row27686Orientation.signs 32 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a19840917481939783))).map Grid.toRows)
private def box27686_1_gram448_run32 : Option (Grid 12) := box27686_1_gram448_run32Rows.map Grid.ofRows
private theorem box27686_1_gram448_run32_eq : (box27686_1_gram448_run0.bind (run row27686Orientation.signs 32 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a19840917481939783)) = box27686_1_gram448_run32 := by decide +kernel

private def box27686_1_gram448_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram448_run32.bind (run row27686Orientation.signs 32 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b781957184718741))).map Grid.toRows)
private def box27686_1_gram448_run64 : Option (Grid 12) := box27686_1_gram448_run64Rows.map Grid.ofRows
private theorem box27686_1_gram448_run64_eq : (box27686_1_gram448_run32.bind (run row27686Orientation.signs 32 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b781957184718741)) = box27686_1_gram448_run64 := by decide +kernel

private def box27686_1_gram448_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram448_run64.bind (run row27686Orientation.signs 11 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398))).map Grid.toRows)
private def box27686_1_gram448_run96 : Option (Grid 12) := box27686_1_gram448_run96Rows.map Grid.ofRows
private theorem box27686_1_gram448_run96_eq : (box27686_1_gram448_run64.bind (run row27686Orientation.signs 11 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398)) = box27686_1_gram448_run96 := by decide +kernel

private theorem box27686_1_gram448_run : box27686_1_gram447_left.bind (run row27686Orientation.signs 107 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a1984091748193978352739173807387a184a198719731403191748493a9839783847381739143a07287a153714371984084a743a7a2738173a073807387a175a1a4715471a3717031) = box27686_1_gram448_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a1984091748193978352739173807387a184a198719731403191748493a9839783847381739143a07287a153714371984084a743a7a2738173a073807387a175a1a4715471a3717031 box27686_1_gram448_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a19840917481939783 box27686_1_gram448_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b781957184718741 box27686_1_gram448_run64_eq (box27686_1_gram448_run96_eq)))

def box27686_1_gram448 : Tree 12 := .close 107 0x52b3b563b253b5626352b2a1ba81632063b9b5a8b398b19852b6ba85b265b18491748193978391739672b562ba3287a18571847192a084909840b398b597b297b1979174819397839173807387a1b78195718471874185419731903192a084909840b184a9749174b193819397839173807387a18471903184909840b398b7949174819397839173807387a184a1984091748193978352739173807387a184a198719731403191748493a9839783847381739143a07287a153714371984084a743a7a2738173a073807387a175a1a4715471a3717031
private theorem box27686_1_gram448_checked : box27686_1_gram448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram447_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram448_run (by decide +kernel)

private def box27686_1_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram447_right.bind (run row27686Orientation.signs 28 0x82612130321061872186617587a186717621213061a582738173a6537653635287a163203210527381732173607287a175a1a37153717031))).map Grid.toRows)
private def box27686_1_gram449_run0 : Option (Grid 12) := box27686_1_gram449_run0Rows.map Grid.ofRows
private theorem box27686_1_gram449_run0_eq : (box27686_1_gram447_right.bind (run row27686Orientation.signs 28 0x82612130321061872186617587a186717621213061a582738173a6537653635287a163203210527381732173607287a175a1a37153717031)) = box27686_1_gram449_run0 := by decide +kernel

private theorem box27686_1_gram449_run : box27686_1_gram447_right.bind (run row27686Orientation.signs 28 0x82612130321061872186617587a186717621213061a582738173a6537653635287a163203210527381732173607287a175a1a37153717031) = box27686_1_gram449_run0 :=
  box27686_1_gram449_run0_eq

def box27686_1_gram449 : Tree 12 := .close 28 0x82612130321061872186617587a186717621213061a582738173a6537653635287a163203210527381732173607287a175a1a37153717031
private theorem box27686_1_gram449_checked : box27686_1_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram447_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram449_run (by decide +kernel)

def box27686_1_gram447 : Tree 12 := .split 6 0x923032108173217387a18471 1 7 (-26020829667961) box27686_1_gram448 box27686_1_gram449
private theorem box27686_1_gram447_checked : box27686_1_gram447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram445_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram447_run box27686_1_gram447_left_eq box27686_1_gram447_right_eq box27686_1_gram448_checked box27686_1_gram449_checked

def box27686_1_gram445 : Tree 12 := .split 1 0x75a1 3 7 (70578587032875) box27686_1_gram446 box27686_1_gram447
private theorem box27686_1_gram445_checked : box27686_1_gram445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram439_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram445_run box27686_1_gram445_left_eq box27686_1_gram445_right_eq box27686_1_gram446_checked box27686_1_gram447_checked

def box27686_1_gram439 : Tree 12 := .split 9 0x2130321021303210217321303210a2732173 1 10 (85399659460456) box27686_1_gram440 box27686_1_gram445
private theorem box27686_1_gram439_checked : box27686_1_gram439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram435_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram439_run box27686_1_gram439_left_eq box27686_1_gram439_right_eq box27686_1_gram440_checked box27686_1_gram445_checked

def box27686_1_gram435 : Tree 12 := .split 2 0x32707031 1 7 (-37896595626460) box27686_1_gram436 box27686_1_gram439
theorem box27686_1_gram435_checked : box27686_1_gram435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram434_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram435_run box27686_1_gram435_left_eq box27686_1_gram435_right_eq box27686_1_gram436_checked box27686_1_gram439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

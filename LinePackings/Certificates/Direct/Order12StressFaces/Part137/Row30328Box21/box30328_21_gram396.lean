module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram374_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_21_gram396_run0 : Option (Grid 12) := box30328_21_gram396_run0Rows.map Grid.ofRows
private theorem box30328_21_gram396_run0_eq : (box30328_21_gram374_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_21_gram396_run0 := by decide +kernel

private theorem box30328_21_gram396_run : box30328_21_gram374_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_21_gram396_run0 :=
  box30328_21_gram396_run0_eq

private def box30328_21_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram396_run0 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram396_left : Option (Grid 12) := box30328_21_gram396_leftRows.map Grid.ofRows
private theorem box30328_21_gram396_left_eq : splitChild? row30328Orientation.signs box30328_21_gram396_run0 0 0 5 7 (-144809477712410) false = box30328_21_gram396_left := by decide +kernel

private def box30328_21_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram396_run0 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram396_right : Option (Grid 12) := box30328_21_gram396_rightRows.map Grid.ofRows
private theorem box30328_21_gram396_right_eq : splitChild? row30328Orientation.signs box30328_21_gram396_run0 0 0 5 7 (-144809477712410) true = box30328_21_gram396_right := by decide +kernel

private def box30328_21_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram396_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram397_run0 : Option (Grid 12) := box30328_21_gram397_run0Rows.map Grid.ofRows
private theorem box30328_21_gram397_run0_eq : (box30328_21_gram396_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram397_run0 := by decide +kernel

private theorem box30328_21_gram397_run : box30328_21_gram396_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram397_run0 :=
  box30328_21_gram397_run0_eq

def box30328_21_gram397 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram397_checked : box30328_21_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram396_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram397_run (by decide +kernel)

private def box30328_21_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram396_right.bind (run row30328Orientation.signs 24 0xa2b5b2a0a2b5a0b571a563726072b052a1b0b2a072a03270b0a7a2b572b5a0b5b0a5b2a065b7b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_21_gram398_run0 : Option (Grid 12) := box30328_21_gram398_run0Rows.map Grid.ofRows
private theorem box30328_21_gram398_run0_eq : (box30328_21_gram396_right.bind (run row30328Orientation.signs 24 0xa2b5b2a0a2b5a0b571a563726072b052a1b0b2a072a03270b0a7a2b572b5a0b5b0a5b2a065b7b0a7a0b5b0a5ba75b075)) = box30328_21_gram398_run0 := by decide +kernel

private theorem box30328_21_gram398_run : box30328_21_gram396_right.bind (run row30328Orientation.signs 24 0xa2b5b2a0a2b5a0b571a563726072b052a1b0b2a072a03270b0a7a2b572b5a0b5b0a5b2a065b7b0a7a0b5b0a5ba75b075) = box30328_21_gram398_run0 :=
  box30328_21_gram398_run0_eq

private def box30328_21_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram398_run0 0 0 0 5 (196420360869623) false).map Grid.toRows)
private def box30328_21_gram398_left : Option (Grid 12) := box30328_21_gram398_leftRows.map Grid.ofRows
private theorem box30328_21_gram398_left_eq : splitChild? row30328Orientation.signs box30328_21_gram398_run0 0 0 0 5 (196420360869623) false = box30328_21_gram398_left := by decide +kernel

private def box30328_21_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram398_run0 0 0 0 5 (196420360869623) true).map Grid.toRows)
private def box30328_21_gram398_right : Option (Grid 12) := box30328_21_gram398_rightRows.map Grid.ofRows
private theorem box30328_21_gram398_right_eq : splitChild? row30328Orientation.signs box30328_21_gram398_run0 0 0 0 5 (196420360869623) true = box30328_21_gram398_right := by decide +kernel

private def box30328_21_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram398_left.bind (run row30328Orientation.signs 19 0xa8b7a2b5a0b5b0a5807363a26072b05287b0b2a072a0a2b5a0b571a5b0a5a1b0b2a0b0522150))).map Grid.toRows)
private def box30328_21_gram399_run0 : Option (Grid 12) := box30328_21_gram399_run0Rows.map Grid.ofRows
private theorem box30328_21_gram399_run0_eq : (box30328_21_gram398_left.bind (run row30328Orientation.signs 19 0xa8b7a2b5a0b5b0a5807363a26072b05287b0b2a072a0a2b5a0b571a5b0a5a1b0b2a0b0522150)) = box30328_21_gram399_run0 := by decide +kernel

private theorem box30328_21_gram399_run : box30328_21_gram398_left.bind (run row30328Orientation.signs 19 0xa8b7a2b5a0b5b0a5807363a26072b05287b0b2a072a0a2b5a0b571a5b0a5a1b0b2a0b0522150) = box30328_21_gram399_run0 :=
  box30328_21_gram399_run0_eq

private def box30328_21_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram399_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram399_left : Option (Grid 12) := box30328_21_gram399_leftRows.map Grid.ofRows
private theorem box30328_21_gram399_left_eq : splitChild? row30328Orientation.signs box30328_21_gram399_run0 0 0 0 7 (104969822908416) false = box30328_21_gram399_left := by decide +kernel

private def box30328_21_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram399_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram399_right : Option (Grid 12) := box30328_21_gram399_rightRows.map Grid.ofRows
private theorem box30328_21_gram399_right_eq : splitChild? row30328Orientation.signs box30328_21_gram399_run0 0 0 0 7 (104969822908416) true = box30328_21_gram399_right := by decide +kernel

private def box30328_21_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram399_left.bind (run row30328Orientation.signs 32 0x6520658760738763873063b8b3a5867380738753a37280528730b3105310321063b882b6b1a586738253a172805287b031707130b310531063b882b6b376b1a5a1723172805282a0867063703270713082b6a8533172607272a0867053703270))).map Grid.toRows)
private def box30328_21_gram400_run0 : Option (Grid 12) := box30328_21_gram400_run0Rows.map Grid.ofRows
private theorem box30328_21_gram400_run0_eq : (box30328_21_gram399_left.bind (run row30328Orientation.signs 32 0x6520658760738763873063b8b3a5867380738753a37280528730b3105310321063b882b6b1a586738253a172805287b031707130b310531063b882b6b376b1a5a1723172805282a0867063703270713082b6a8533172607272a0867053703270)) = box30328_21_gram400_run0 := by decide +kernel

private def box30328_21_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram400_run0.bind (run row30328Orientation.signs 16 0x6520658760738763873063b8b3a5867380738753a37280528730b31053103210))).map Grid.toRows)
private def box30328_21_gram400_run32 : Option (Grid 12) := box30328_21_gram400_run32Rows.map Grid.ofRows
private theorem box30328_21_gram400_run32_eq : (box30328_21_gram400_run0.bind (run row30328Orientation.signs 16 0x6520658760738763873063b8b3a5867380738753a37280528730b31053103210)) = box30328_21_gram400_run32 := by decide +kernel

private theorem box30328_21_gram400_run : box30328_21_gram399_left.bind (run row30328Orientation.signs 48 0x6520658760738763873063b8b3a5867380738753a37280528730b3105310321063b882b6b1a586738253a172805287b031707130b310531063b882b6b376b1a5a1723172805282a0867063703270713082b6a8533172607272a0867053703270) = box30328_21_gram400_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x6520658760738763873063b8b3a5867380738753a37280528730b3105310321063b882b6b1a586738253a172805287b031707130b310531063b882b6b376b1a5a1723172805282a0867063703270713082b6a8533172607272a0867053703270 box30328_21_gram400_run0_eq (box30328_21_gram400_run32_eq)

def box30328_21_gram400 : Tree 12 := .close 48 0x6520658760738763873063b8b3a5867380738753a37280528730b3105310321063b882b6b1a586738253a172805287b031707130b310531063b882b6b376b1a5a1723172805282a0867063703270713082b6a8533172607272a0867053703270
private theorem box30328_21_gram400_checked : box30328_21_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram399_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram400_run (by decide +kernel)

private def box30328_21_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram399_right.bind (run row30328Orientation.signs 32 0x807387628052853282a032a0531082b6a2b5a0b58073a372b05287b086a0b2a072a032a0a37031707130a8b7a0b5b0a5a0738073a853a672a3723172607287b0537032707250))).map Grid.toRows)
private def box30328_21_gram401_run0 : Option (Grid 12) := box30328_21_gram401_run0Rows.map Grid.ofRows
private theorem box30328_21_gram401_run0_eq : (box30328_21_gram399_right.bind (run row30328Orientation.signs 32 0x807387628052853282a032a0531082b6a2b5a0b58073a372b05287b086a0b2a072a032a0a37031707130a8b7a0b5b0a5a0738073a853a672a3723172607287b0537032707250)) = box30328_21_gram401_run0 := by decide +kernel

private def box30328_21_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram401_run0.bind (run row30328Orientation.signs 3 0x807387628052))).map Grid.toRows)
private def box30328_21_gram401_run32 : Option (Grid 12) := box30328_21_gram401_run32Rows.map Grid.ofRows
private theorem box30328_21_gram401_run32_eq : (box30328_21_gram401_run0.bind (run row30328Orientation.signs 3 0x807387628052)) = box30328_21_gram401_run32 := by decide +kernel

private theorem box30328_21_gram401_run : box30328_21_gram399_right.bind (run row30328Orientation.signs 35 0x807387628052853282a032a0531082b6a2b5a0b58073a372b05287b086a0b2a072a032a0a37031707130a8b7a0b5b0a5a0738073a853a672a3723172607287b0537032707250) = box30328_21_gram401_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x807387628052853282a032a0531082b6a2b5a0b58073a372b05287b086a0b2a072a032a0a37031707130a8b7a0b5b0a5a0738073a853a672a3723172607287b0537032707250 box30328_21_gram401_run0_eq (box30328_21_gram401_run32_eq)

def box30328_21_gram401 : Tree 12 := .close 35 0x807387628052853282a032a0531082b6a2b5a0b58073a372b05287b086a0b2a072a032a0a37031707130a8b7a0b5b0a5a0738073a853a672a3723172607287b0537032707250
private theorem box30328_21_gram401_checked : box30328_21_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram399_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram401_run (by decide +kernel)

def box30328_21_gram399 : Tree 12 := .split 19 0xa8b7a2b5a0b5b0a5807363a26072b05287b0b2a072a0a2b5a0b571a5b0a5a1b0b2a0b0522150 0 7 (104969822908416) box30328_21_gram400 box30328_21_gram401
private theorem box30328_21_gram399_checked : box30328_21_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram398_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram399_run box30328_21_gram399_left_eq box30328_21_gram399_right_eq box30328_21_gram400_checked box30328_21_gram401_checked

private def box30328_21_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram398_right.bind (run row30328Orientation.signs 32 0x5280852082b6867380738762805282a063b8a8b782b6a2b5a0b5b0a586738073a85387b0b2a06370b31063b8b3a7a2b5a0b5b3a5b1a5b0a58675b275a175b075a0756572a372a17231726072537032707250715021506520))).map Grid.toRows)
private def box30328_21_gram402_run0 : Option (Grid 12) := box30328_21_gram402_run0Rows.map Grid.ofRows
private theorem box30328_21_gram402_run0_eq : (box30328_21_gram398_right.bind (run row30328Orientation.signs 32 0x5280852082b6867380738762805282a063b8a8b782b6a2b5a0b5b0a586738073a85387b0b2a06370b31063b8b3a7a2b5a0b5b3a5b1a5b0a58675b275a175b075a0756572a372a17231726072537032707250715021506520)) = box30328_21_gram402_run0 := by decide +kernel

private def box30328_21_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram402_run0.bind (run row30328Orientation.signs 12 0x5280852082b6867380738762805282a063b8a8b782b6a2b5))).map Grid.toRows)
private def box30328_21_gram402_run32 : Option (Grid 12) := box30328_21_gram402_run32Rows.map Grid.ofRows
private theorem box30328_21_gram402_run32_eq : (box30328_21_gram402_run0.bind (run row30328Orientation.signs 12 0x5280852082b6867380738762805282a063b8a8b782b6a2b5)) = box30328_21_gram402_run32 := by decide +kernel

private theorem box30328_21_gram402_run : box30328_21_gram398_right.bind (run row30328Orientation.signs 44 0x5280852082b6867380738762805282a063b8a8b782b6a2b5a0b5b0a586738073a85387b0b2a06370b31063b8b3a7a2b5a0b5b3a5b1a5b0a58675b275a175b075a0756572a372a17231726072537032707250715021506520) = box30328_21_gram402_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x5280852082b6867380738762805282a063b8a8b782b6a2b5a0b5b0a586738073a85387b0b2a06370b31063b8b3a7a2b5a0b5b3a5b1a5b0a58675b275a175b075a0756572a372a17231726072537032707250715021506520 box30328_21_gram402_run0_eq (box30328_21_gram402_run32_eq)

def box30328_21_gram402 : Tree 12 := .close 44 0x5280852082b6867380738762805282a063b8a8b782b6a2b5a0b5b0a586738073a85387b0b2a06370b31063b8b3a7a2b5a0b5b3a5b1a5b0a58675b275a175b075a0756572a372a17231726072537032707250715021506520
private theorem box30328_21_gram402_checked : box30328_21_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram398_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram402_run (by decide +kernel)

def box30328_21_gram398 : Tree 12 := .split 24 0xa2b5b2a0a2b5a0b571a563726072b052a1b0b2a072a03270b0a7a2b572b5a0b5b0a5b2a065b7b0a7a0b5b0a5ba75b075 0 5 (196420360869623) box30328_21_gram399 box30328_21_gram402
private theorem box30328_21_gram398_checked : box30328_21_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram396_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram398_run box30328_21_gram398_left_eq box30328_21_gram398_right_eq box30328_21_gram399_checked box30328_21_gram402_checked

def box30328_21_gram396 : Tree 12 := .split 1 0xa073 5 7 (-144809477712410) box30328_21_gram397 box30328_21_gram398
theorem box30328_21_gram396_checked : box30328_21_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram374_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram396_run box30328_21_gram396_left_eq box30328_21_gram396_right_eq box30328_21_gram397_checked box30328_21_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

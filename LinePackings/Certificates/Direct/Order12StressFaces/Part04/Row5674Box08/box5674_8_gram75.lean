module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box08.Bounds

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_8_gram75_run : box5674_8_gram74_left.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram74_left :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram74_left

private def box5674_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram74_left 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5674_8_gram75_left : Option (Grid 12) := box5674_8_gram75_leftRows.map Grid.ofRows
private theorem box5674_8_gram75_left_eq : splitChild? row5674Orientation.signs box5674_8_gram74_left 0 0 1 9 (64666156701617) false = box5674_8_gram75_left := by decide +kernel

private def box5674_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram74_left 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5674_8_gram75_right : Option (Grid 12) := box5674_8_gram75_rightRows.map Grid.ofRows
private theorem box5674_8_gram75_right_eq : splitChild? row5674Orientation.signs box5674_8_gram74_left 0 0 1 9 (64666156701617) true = box5674_8_gram75_right := by decide +kernel

private theorem box5674_8_gram76_run : box5674_8_gram75_left.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram75_left :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram75_left

private def box5674_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram75_left 0 0 3 9 (-167719813483758) false).map Grid.toRows)
private def box5674_8_gram76_left : Option (Grid 12) := box5674_8_gram76_leftRows.map Grid.ofRows
private theorem box5674_8_gram76_left_eq : splitChild? row5674Orientation.signs box5674_8_gram75_left 0 0 3 9 (-167719813483758) false = box5674_8_gram76_left := by decide +kernel

private def box5674_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram75_left 0 0 3 9 (-167719813483758) true).map Grid.toRows)
private def box5674_8_gram76_right : Option (Grid 12) := box5674_8_gram76_rightRows.map Grid.ofRows
private theorem box5674_8_gram76_right_eq : splitChild? row5674Orientation.signs box5674_8_gram75_left 0 0 3 9 (-167719813483758) true = box5674_8_gram76_right := by decide +kernel

private def box5674_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram76_left.bind (run row5674Orientation.signs 2 0x90739063))).map Grid.toRows)
private def box5674_8_gram77_run0 : Option (Grid 12) := box5674_8_gram77_run0Rows.map Grid.ofRows
private theorem box5674_8_gram77_run0_eq : (box5674_8_gram76_left.bind (run row5674Orientation.signs 2 0x90739063)) = box5674_8_gram77_run0 := by decide +kernel

private theorem box5674_8_gram77_run : box5674_8_gram76_left.bind (run row5674Orientation.signs 2 0x90739063) = box5674_8_gram77_run0 :=
  box5674_8_gram77_run0_eq

private def box5674_8_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram77_run0 0 0 7 9 (-91561698861648) false).map Grid.toRows)
private def box5674_8_gram77_left : Option (Grid 12) := box5674_8_gram77_leftRows.map Grid.ofRows
private theorem box5674_8_gram77_left_eq : splitChild? row5674Orientation.signs box5674_8_gram77_run0 0 0 7 9 (-91561698861648) false = box5674_8_gram77_left := by decide +kernel

private def box5674_8_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram77_run0 0 0 7 9 (-91561698861648) true).map Grid.toRows)
private def box5674_8_gram77_right : Option (Grid 12) := box5674_8_gram77_rightRows.map Grid.ofRows
private theorem box5674_8_gram77_right_eq : splitChild? row5674Orientation.signs box5674_8_gram77_run0 0 0 7 9 (-91561698861648) true = box5674_8_gram77_right := by decide +kernel

private def box5674_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram77_left.bind (run row5674Orientation.signs 8 0xa295a17395a2a697a397a297719676937290))).map Grid.toRows)
private def box5674_8_gram78_run0 : Option (Grid 12) := box5674_8_gram78_run0Rows.map Grid.ofRows
private theorem box5674_8_gram78_run0_eq : (box5674_8_gram77_left.bind (run row5674Orientation.signs 8 0xa295a17395a2a697a397a297719676937290)) = box5674_8_gram78_run0 := by decide +kernel

private def box5674_8_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram78_run0.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_8_gram78_run8 : Option (Grid 12) := box5674_8_gram78_run8Rows.map Grid.ofRows
private theorem box5674_8_gram78_run8_eq : (box5674_8_gram78_run0.bind (run row5674Orientation.signs 1 0xa295)) = box5674_8_gram78_run8 := by decide +kernel

private theorem box5674_8_gram78_run : box5674_8_gram77_left.bind (run row5674Orientation.signs 9 0xa295a17395a2a697a397a297719676937290) = box5674_8_gram78_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0xa295a17395a2a697a397a297719676937290 box5674_8_gram78_run0_eq (box5674_8_gram78_run8_eq)

private def box5674_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram78_run8 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5674_8_gram78_left : Option (Grid 12) := box5674_8_gram78_leftRows.map Grid.ofRows
private theorem box5674_8_gram78_left_eq : splitChild? row5674Orientation.signs box5674_8_gram78_run8 0 0 3 9 (-187416309892333) false = box5674_8_gram78_left := by decide +kernel

private def box5674_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram78_run8 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5674_8_gram78_right : Option (Grid 12) := box5674_8_gram78_rightRows.map Grid.ofRows
private theorem box5674_8_gram78_right_eq : splitChild? row5674Orientation.signs box5674_8_gram78_run8 0 0 3 9 (-187416309892333) true = box5674_8_gram78_right := by decide +kernel

private def box5674_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram78_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram79_run0 : Option (Grid 12) := box5674_8_gram79_run0Rows.map Grid.ofRows
private theorem box5674_8_gram79_run0_eq : (box5674_8_gram78_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram79_run0 := by decide +kernel

private theorem box5674_8_gram79_run : box5674_8_gram78_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram79_run0 :=
  box5674_8_gram79_run0_eq

def box5674_8_gram79 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram79_checked : box5674_8_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram78_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram79_run (by decide +kernel)

private def box5674_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram78_right.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063))).map Grid.toRows)
private def box5674_8_gram80_run0 : Option (Grid 12) := box5674_8_gram80_run0Rows.map Grid.ofRows
private theorem box5674_8_gram80_run0_eq : (box5674_8_gram78_right.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063)) = box5674_8_gram80_run0 := by decide +kernel

private def box5674_8_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram80_run0.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a291))).map Grid.toRows)
private def box5674_8_gram80_run8 : Option (Grid 12) := box5674_8_gram80_run8Rows.map Grid.ofRows
private theorem box5674_8_gram80_run8_eq : (box5674_8_gram80_run0.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a291)) = box5674_8_gram80_run8 := by decide +kernel

private def box5674_8_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram80_run8.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a291))).map Grid.toRows)
private def box5674_8_gram80_run16 : Option (Grid 12) := box5674_8_gram80_run16Rows.map Grid.ofRows
private theorem box5674_8_gram80_run16_eq : (box5674_8_gram80_run8.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a291)) = box5674_8_gram80_run16 := by decide +kernel

private def box5674_8_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram80_run16.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a297))).map Grid.toRows)
private def box5674_8_gram80_run24 : Option (Grid 12) := box5674_8_gram80_run24Rows.map Grid.ofRows
private theorem box5674_8_gram80_run24_eq : (box5674_8_gram80_run16.bind (run row5674Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a297)) = box5674_8_gram80_run24 := by decide +kernel

private def box5674_8_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram80_run24.bind (run row5674Orientation.signs 5 0x70327290327032a73296))).map Grid.toRows)
private def box5674_8_gram80_run32 : Option (Grid 12) := box5674_8_gram80_run32Rows.map Grid.ofRows
private theorem box5674_8_gram80_run32_eq : (box5674_8_gram80_run24.bind (run row5674Orientation.signs 5 0x70327290327032a73296)) = box5674_8_gram80_run32 := by decide +kernel

private theorem box5674_8_gram80_run : box5674_8_gram78_right.bind (run row5674Orientation.signs 37 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063) = box5674_8_gram80_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063 box5674_8_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a291 box5674_8_gram80_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a291 box5674_8_gram80_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x70327290327032a7329672a5a29595a27092907275909270a297 box5674_8_gram80_run24_eq (box5674_8_gram80_run32_eq))))

def box5674_8_gram80 : Tree 12 := .close 37 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063
private theorem box5674_8_gram80_checked : box5674_8_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram78_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram80_run (by decide +kernel)

def box5674_8_gram78 : Tree 12 := .split 9 0xa295a17395a2a697a397a297719676937290 3 9 (-187416309892333) box5674_8_gram79 box5674_8_gram80
private theorem box5674_8_gram78_checked : box5674_8_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram77_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram78_run box5674_8_gram78_left_eq box5674_8_gram78_right_eq box5674_8_gram79_checked box5674_8_gram80_checked

private def box5674_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram77_right.bind (run row5674Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073))).map Grid.toRows)
private def box5674_8_gram81_run0 : Option (Grid 12) := box5674_8_gram81_run0Rows.map Grid.ofRows
private theorem box5674_8_gram81_run0_eq : (box5674_8_gram77_right.bind (run row5674Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073)) = box5674_8_gram81_run0 := by decide +kernel

private def box5674_8_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram81_run0.bind (run row5674Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a17391637290))).map Grid.toRows)
private def box5674_8_gram81_run8 : Option (Grid 12) := box5674_8_gram81_run8Rows.map Grid.ofRows
private theorem box5674_8_gram81_run8_eq : (box5674_8_gram81_run0.bind (run row5674Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a17391637290)) = box5674_8_gram81_run8 := by decide +kernel

private def box5674_8_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram81_run8.bind (run row5674Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a09192617290))).map Grid.toRows)
private def box5674_8_gram81_run16 : Option (Grid 12) := box5674_8_gram81_run16Rows.map Grid.ofRows
private theorem box5674_8_gram81_run16_eq : (box5674_8_gram81_run8.bind (run row5674Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a09192617290)) = box5674_8_gram81_run16 := by decide +kernel

private def box5674_8_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram81_run16.bind (run row5674Orientation.signs 7 0x72a57590729095a250a2a297a097))).map Grid.toRows)
private def box5674_8_gram81_run24 : Option (Grid 12) := box5674_8_gram81_run24Rows.map Grid.ofRows
private theorem box5674_8_gram81_run24_eq : (box5674_8_gram81_run16.bind (run row5674Orientation.signs 7 0x72a57590729095a250a2a297a097)) = box5674_8_gram81_run24 := by decide +kernel

private theorem box5674_8_gram81_run : box5674_8_gram77_right.bind (run row5674Orientation.signs 31 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073) = box5674_8_gram81_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073 box5674_8_gram81_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a17391637290 box5674_8_gram81_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x72a57590729095a250a2a297a097907672a5a295769395a2a09192617290 box5674_8_gram81_run16_eq (box5674_8_gram81_run24_eq)))

def box5674_8_gram81 : Tree 12 := .close 31 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073
private theorem box5674_8_gram81_checked : box5674_8_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram77_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram81_run (by decide +kernel)

def box5674_8_gram77 : Tree 12 := .split 2 0x90739063 7 9 (-91561698861648) box5674_8_gram78 box5674_8_gram81
private theorem box5674_8_gram77_checked : box5674_8_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram76_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram77_run box5674_8_gram77_left_eq box5674_8_gram77_right_eq box5674_8_gram78_checked box5674_8_gram81_checked

private def box5674_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram76_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_8_gram82_run0 : Option (Grid 12) := box5674_8_gram82_run0Rows.map Grid.ofRows
private theorem box5674_8_gram82_run0_eq : (box5674_8_gram76_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_8_gram82_run0 := by decide +kernel

private theorem box5674_8_gram82_run : box5674_8_gram76_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_8_gram82_run0 :=
  box5674_8_gram82_run0_eq

private def box5674_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram82_run0 0 0 7 9 (-91561698861648) false).map Grid.toRows)
private def box5674_8_gram82_left : Option (Grid 12) := box5674_8_gram82_leftRows.map Grid.ofRows
private theorem box5674_8_gram82_left_eq : splitChild? row5674Orientation.signs box5674_8_gram82_run0 0 0 7 9 (-91561698861648) false = box5674_8_gram82_left := by decide +kernel

private def box5674_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram82_run0 0 0 7 9 (-91561698861648) true).map Grid.toRows)
private def box5674_8_gram82_right : Option (Grid 12) := box5674_8_gram82_rightRows.map Grid.ofRows
private theorem box5674_8_gram82_right_eq : splitChild? row5674Orientation.signs box5674_8_gram82_run0 0 0 7 9 (-91561698861648) true = box5674_8_gram82_right := by decide +kernel

private def box5674_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram82_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_8_gram83_run0 : Option (Grid 12) := box5674_8_gram83_run0Rows.map Grid.ofRows
private theorem box5674_8_gram83_run0_eq : (box5674_8_gram82_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_8_gram83_run0 := by decide +kernel

private theorem box5674_8_gram83_run : box5674_8_gram82_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_8_gram83_run0 :=
  box5674_8_gram83_run0_eq

private def box5674_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram83_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5674_8_gram83_left : Option (Grid 12) := box5674_8_gram83_leftRows.map Grid.ofRows
private theorem box5674_8_gram83_left_eq : splitChild? row5674Orientation.signs box5674_8_gram83_run0 0 0 1 9 (43448595549854) false = box5674_8_gram83_left := by decide +kernel

private def box5674_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram83_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5674_8_gram83_right : Option (Grid 12) := box5674_8_gram83_rightRows.map Grid.ofRows
private theorem box5674_8_gram83_right_eq : splitChild? row5674Orientation.signs box5674_8_gram83_run0 0 0 1 9 (43448595549854) true = box5674_8_gram83_right := by decide +kernel

private def box5674_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram83_left.bind (run row5674Orientation.signs 8 0x3210a29595a26592a29192612190a17392617190))).map Grid.toRows)
private def box5674_8_gram84_run0 : Option (Grid 12) := box5674_8_gram84_run0Rows.map Grid.ofRows
private theorem box5674_8_gram84_run0_eq : (box5674_8_gram83_left.bind (run row5674Orientation.signs 8 0x3210a29595a26592a29192612190a17392617190)) = box5674_8_gram84_run0 := by decide +kernel

private def box5674_8_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram84_run0.bind (run row5674Orientation.signs 2 0x3210a295))).map Grid.toRows)
private def box5674_8_gram84_run8 : Option (Grid 12) := box5674_8_gram84_run8Rows.map Grid.ofRows
private theorem box5674_8_gram84_run8_eq : (box5674_8_gram84_run0.bind (run row5674Orientation.signs 2 0x3210a295)) = box5674_8_gram84_run8 := by decide +kernel

private theorem box5674_8_gram84_run : box5674_8_gram83_left.bind (run row5674Orientation.signs 10 0x3210a29595a26592a29192612190a17392617190) = box5674_8_gram84_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x3210a29595a26592a29192612190a17392617190 box5674_8_gram84_run0_eq (box5674_8_gram84_run8_eq)

private def box5674_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram84_run8 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram84_left : Option (Grid 12) := box5674_8_gram84_leftRows.map Grid.ofRows
private theorem box5674_8_gram84_left_eq : splitChild? row5674Orientation.signs box5674_8_gram84_run8 0 0 3 9 (-148023317075183) false = box5674_8_gram84_left := by decide +kernel

private def box5674_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram84_run8 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram84_right : Option (Grid 12) := box5674_8_gram84_rightRows.map Grid.ofRows
private theorem box5674_8_gram84_right_eq : splitChild? row5674Orientation.signs box5674_8_gram84_run8 0 0 3 9 (-148023317075183) true = box5674_8_gram84_right := by decide +kernel

private def box5674_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram84_left.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063))).map Grid.toRows)
private def box5674_8_gram85_run0 : Option (Grid 12) := box5674_8_gram85_run0Rows.map Grid.ofRows
private theorem box5674_8_gram85_run0_eq : (box5674_8_gram84_left.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063)) = box5674_8_gram85_run0 := by decide +kernel

private def box5674_8_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram85_run0.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a2919261))).map Grid.toRows)
private def box5674_8_gram85_run8 : Option (Grid 12) := box5674_8_gram85_run8Rows.map Grid.ofRows
private theorem box5674_8_gram85_run8_eq : (box5674_8_gram85_run0.bind (run row5674Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a2919261)) = box5674_8_gram85_run8 := by decide +kernel

private def box5674_8_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram85_run8.bind (run row5674Orientation.signs 3 0x72a5a295a291))).map Grid.toRows)
private def box5674_8_gram85_run16 : Option (Grid 12) := box5674_8_gram85_run16Rows.map Grid.ofRows
private theorem box5674_8_gram85_run16_eq : (box5674_8_gram85_run8.bind (run row5674Orientation.signs 3 0x72a5a295a291)) = box5674_8_gram85_run16 := by decide +kernel

private theorem box5674_8_gram85_run : box5674_8_gram84_left.bind (run row5674Orientation.signs 19 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063) = box5674_8_gram85_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063 box5674_8_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x72a5a295a29175907290a17395a250a2a092a2919261 box5674_8_gram85_run8_eq (box5674_8_gram85_run16_eq))

def box5674_8_gram85 : Tree 12 := .close 19 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063
private theorem box5674_8_gram85_checked : box5674_8_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram84_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram85_run (by decide +kernel)

private def box5674_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram84_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031))).map Grid.toRows)
private def box5674_8_gram86_run0 : Option (Grid 12) := box5674_8_gram86_run0Rows.map Grid.ofRows
private theorem box5674_8_gram86_run0_eq : (box5674_8_gram84_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031)) = box5674_8_gram86_run0 := by decide +kernel

private def box5674_8_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram86_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a2919261759021303210))).map Grid.toRows)
private def box5674_8_gram86_run8 : Option (Grid 12) := box5674_8_gram86_run8Rows.map Grid.ofRows
private theorem box5674_8_gram86_run8_eq : (box5674_8_gram86_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a2919261759021303210)) = box5674_8_gram86_run8 := by decide +kernel

private def box5674_8_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram86_run8.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_8_gram86_run16 : Option (Grid 12) := box5674_8_gram86_run16Rows.map Grid.ofRows
private theorem box5674_8_gram86_run16_eq : (box5674_8_gram86_run8.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_8_gram86_run16 := by decide +kernel

private theorem box5674_8_gram86_run : box5674_8_gram84_right.bind (run row5674Orientation.signs 17 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031) = box5674_8_gram86_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031 box5674_8_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295729395a2a2919261759021303210 box5674_8_gram86_run8_eq (box5674_8_gram86_run16_eq))

def box5674_8_gram86 : Tree 12 := .close 17 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031
private theorem box5674_8_gram86_checked : box5674_8_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram86_run (by decide +kernel)

def box5674_8_gram84 : Tree 12 := .split 10 0x3210a29595a26592a29192612190a17392617190 3 9 (-148023317075183) box5674_8_gram85 box5674_8_gram86
private theorem box5674_8_gram84_checked : box5674_8_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram83_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram84_run box5674_8_gram84_left_eq box5674_8_gram84_right_eq box5674_8_gram85_checked box5674_8_gram86_checked

private theorem box5674_8_gram87_run : box5674_8_gram83_right.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram83_right :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram83_right

private def box5674_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram83_right 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram87_left : Option (Grid 12) := box5674_8_gram87_leftRows.map Grid.ofRows
private theorem box5674_8_gram87_left_eq : splitChild? row5674Orientation.signs box5674_8_gram83_right 0 0 3 9 (-148023317075183) false = box5674_8_gram87_left := by decide +kernel

private def box5674_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram83_right 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram87_right : Option (Grid 12) := box5674_8_gram87_rightRows.map Grid.ofRows
private theorem box5674_8_gram87_right_eq : splitChild? row5674Orientation.signs box5674_8_gram83_right 0 0 3 9 (-148023317075183) true = box5674_8_gram87_right := by decide +kernel

private def box5674_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram87_left.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293a293a193907390638043439140919031))).map Grid.toRows)
private def box5674_8_gram88_run0 : Option (Grid 12) := box5674_8_gram88_run0Rows.map Grid.ofRows
private theorem box5674_8_gram88_run0_eq : (box5674_8_gram87_left.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293a293a193907390638043439140919031)) = box5674_8_gram88_run0 := by decide +kernel

private def box5674_8_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram88_run0.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293))).map Grid.toRows)
private def box5674_8_gram88_run8 : Option (Grid 12) := box5674_8_gram88_run8Rows.map Grid.ofRows
private theorem box5674_8_gram88_run8_eq : (box5674_8_gram88_run0.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293)) = box5674_8_gram88_run8 := by decide +kernel

private def box5674_8_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram88_run8.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a173))).map Grid.toRows)
private def box5674_8_gram88_run16 : Option (Grid 12) := box5674_8_gram88_run16Rows.map Grid.ofRows
private theorem box5674_8_gram88_run16_eq : (box5674_8_gram88_run8.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a173)) = box5674_8_gram88_run16 := by decide +kernel

private def box5674_8_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram88_run16.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a295))).map Grid.toRows)
private def box5674_8_gram88_run24 : Option (Grid 12) := box5674_8_gram88_run24Rows.map Grid.ofRows
private theorem box5674_8_gram88_run24_eq : (box5674_8_gram88_run16.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a295)) = box5674_8_gram88_run24 := by decide +kernel

private def box5674_8_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram88_run24.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8))).map Grid.toRows)
private def box5674_8_gram88_run32 : Option (Grid 12) := box5674_8_gram88_run32Rows.map Grid.ofRows
private theorem box5674_8_gram88_run32_eq : (box5674_8_gram88_run24.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8)) = box5674_8_gram88_run32 := by decide +kernel

private def box5674_8_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram88_run32.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430))).map Grid.toRows)
private def box5674_8_gram88_run40 : Option (Grid 12) := box5674_8_gram88_run40Rows.map Grid.ofRows
private theorem box5674_8_gram88_run40_eq : (box5674_8_gram88_run32.bind (run row5674Orientation.signs 8 0x74b8b796b184b073b062b932b291b430)) = box5674_8_gram88_run40 := by decide +kernel

private theorem box5674_8_gram88_run : box5674_8_gram87_left.bind (run row5674Orientation.signs 48 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293a293a193907390638043439140919031) = box5674_8_gram88_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293a293a193907390638043439140919031 box5674_8_gram88_run0_eq (run_from_eq row5674Orientation.signs 8 32 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293 box5674_8_gram88_run8_eq (run_from_eq row5674Orientation.signs 8 24 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a173 box5674_8_gram88_run16_eq (run_from_eq row5674Orientation.signs 8 16 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a295 box5674_8_gram88_run24_eq (run_from_eq row5674Orientation.signs 8 8 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8 box5674_8_gram88_run32_eq (box5674_8_gram88_run40_eq)))))

private def box5674_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram88_run40 0 0 7 9 (-103116809605574) false).map Grid.toRows)
private def box5674_8_gram88_left : Option (Grid 12) := box5674_8_gram88_leftRows.map Grid.ofRows
private theorem box5674_8_gram88_left_eq : splitChild? row5674Orientation.signs box5674_8_gram88_run40 0 0 7 9 (-103116809605574) false = box5674_8_gram88_left := by decide +kernel

private def box5674_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram88_run40 0 0 7 9 (-103116809605574) true).map Grid.toRows)
private def box5674_8_gram88_right : Option (Grid 12) := box5674_8_gram88_rightRows.map Grid.ofRows
private theorem box5674_8_gram88_right_eq : splitChild? row5674Orientation.signs box5674_8_gram88_run40 0 0 7 9 (-103116809605574) true = box5674_8_gram88_right := by decide +kernel

private def box5674_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram88_left.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b3968194b184817476939173b0739870b430))).map Grid.toRows)
private def box5674_8_gram89_run0 : Option (Grid 12) := box5674_8_gram89_run0Rows.map Grid.ofRows
private theorem box5674_8_gram89_run0_eq : (box5674_8_gram88_left.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b3968194b184817476939173b0739870b430)) = box5674_8_gram89_run0 := by decide +kernel

private def box5674_8_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run0.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b396))).map Grid.toRows)
private def box5674_8_gram89_run8 : Option (Grid 12) := box5674_8_gram89_run8Rows.map Grid.ofRows
private theorem box5674_8_gram89_run8_eq : (box5674_8_gram89_run0.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b396)) = box5674_8_gram89_run8 := by decide +kernel

private def box5674_8_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run8.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261))).map Grid.toRows)
private def box5674_8_gram89_run16 : Option (Grid 12) := box5674_8_gram89_run16Rows.map Grid.ofRows
private theorem box5674_8_gram89_run16_eq : (box5674_8_gram89_run8.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261)) = box5674_8_gram89_run16 := by decide +kernel

private def box5674_8_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run16.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073))).map Grid.toRows)
private def box5674_8_gram89_run24 : Option (Grid 12) := box5674_8_gram89_run24Rows.map Grid.ofRows
private theorem box5674_8_gram89_run24_eq : (box5674_8_gram89_run16.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073)) = box5674_8_gram89_run24 := by decide +kernel

private def box5674_8_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run24.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190))).map Grid.toRows)
private def box5674_8_gram89_run32 : Option (Grid 12) := box5674_8_gram89_run32Rows.map Grid.ofRows
private theorem box5674_8_gram89_run32_eq : (box5674_8_gram89_run24.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190)) = box5674_8_gram89_run32 := by decide +kernel

private def box5674_8_gram89_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run32.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b184))).map Grid.toRows)
private def box5674_8_gram89_run40 : Option (Grid 12) := box5674_8_gram89_run40Rows.map Grid.ofRows
private theorem box5674_8_gram89_run40_eq : (box5674_8_gram89_run32.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b184)) = box5674_8_gram89_run40 := by decide +kernel

private def box5674_8_gram89_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run40.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590))).map Grid.toRows)
private def box5674_8_gram89_run48 : Option (Grid 12) := box5674_8_gram89_run48Rows.map Grid.ofRows
private theorem box5674_8_gram89_run48_eq : (box5674_8_gram89_run40.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590)) = box5674_8_gram89_run48 := by decide +kernel

private def box5674_8_gram89_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run48.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295))).map Grid.toRows)
private def box5674_8_gram89_run56 : Option (Grid 12) := box5674_8_gram89_run56Rows.map Grid.ofRows
private theorem box5674_8_gram89_run56_eq : (box5674_8_gram89_run48.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b231213053a732a7a297b39672a5a295)) = box5674_8_gram89_run56 := by decide +kernel

private def box5674_8_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram89_run56.bind (run row5674Orientation.signs 4 0x72a5759353b2b261))).map Grid.toRows)
private def box5674_8_gram89_run64 : Option (Grid 12) := box5674_8_gram89_run64Rows.map Grid.ofRows
private theorem box5674_8_gram89_run64_eq : (box5674_8_gram89_run56.bind (run row5674Orientation.signs 4 0x72a5759353b2b261)) = box5674_8_gram89_run64 := by decide +kernel

private theorem box5674_8_gram89_run : box5674_8_gram88_left.bind (run row5674Orientation.signs 68 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b3968194b184817476939173b0739870b430) = box5674_8_gram89_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b3968194b184817476939173b0739870b430 box5674_8_gram89_run0_eq (run_from_eq row5674Orientation.signs 8 52 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b396 box5674_8_gram89_run8_eq (run_from_eq row5674Orientation.signs 8 44 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261 box5674_8_gram89_run16_eq (run_from_eq row5674Orientation.signs 8 36 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073 box5674_8_gram89_run24_eq (run_from_eq row5674Orientation.signs 8 28 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190 box5674_8_gram89_run32_eq (run_from_eq row5674Orientation.signs 8 20 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b184 box5674_8_gram89_run40_eq (run_from_eq row5674Orientation.signs 8 12 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590 box5674_8_gram89_run48_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5759353b2b261b231213053a732a7a297b39672a5a295 box5674_8_gram89_run56_eq (box5674_8_gram89_run64_eq))))))))

def box5674_8_gram89 : Tree 12 := .close 68 0x72a5759353b2b261b231213053a732a7a297b39672a5a295b1848174729395a2b162b932b2917590b4305320321074b8b796b396a295b18495a2b0625062b932b291a29132612190b4303210b0a6b396a295b184a1936073716395a2b062b9324391b2914091a261326190312190b430a697a397a097b3968194b184817476939173b0739870b430
private theorem box5674_8_gram89_checked : box5674_8_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram88_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram89_run (by decide +kernel)

private def box5674_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram88_right.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b18481747693b0739073b062b932b291b430))).map Grid.toRows)
private def box5674_8_gram90_run0 : Option (Grid 12) := box5674_8_gram90_run0Rows.map Grid.ofRows
private theorem box5674_8_gram90_run0_eq : (box5674_8_gram88_right.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b18481747693b0739073b062b932b291b430)) = box5674_8_gram90_run0 := by decide +kernel

private def box5674_8_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram90_run0.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b184))).map Grid.toRows)
private def box5674_8_gram90_run8 : Option (Grid 12) := box5674_8_gram90_run8Rows.map Grid.ofRows
private theorem box5674_8_gram90_run8_eq : (box5674_8_gram90_run0.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b184)) = box5674_8_gram90_run8 := by decide +kernel

private def box5674_8_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram90_run8.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190))).map Grid.toRows)
private def box5674_8_gram90_run16 : Option (Grid 12) := box5674_8_gram90_run16Rows.map Grid.ofRows
private theorem box5674_8_gram90_run16_eq : (box5674_8_gram90_run8.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190)) = box5674_8_gram90_run16 := by decide +kernel

private def box5674_8_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram90_run16.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b184))).map Grid.toRows)
private def box5674_8_gram90_run24 : Option (Grid 12) := box5674_8_gram90_run24Rows.map Grid.ofRows
private theorem box5674_8_gram90_run24_eq : (box5674_8_gram90_run16.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b184)) = box5674_8_gram90_run24 := by decide +kernel

private def box5674_8_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram90_run24.bind (run row5674Orientation.signs 6 0xb310b396b184b062b961b261))).map Grid.toRows)
private def box5674_8_gram90_run32 : Option (Grid 12) := box5674_8_gram90_run32Rows.map Grid.ofRows
private theorem box5674_8_gram90_run32_eq : (box5674_8_gram90_run24.bind (run row5674Orientation.signs 6 0xb310b396b184b062b961b261)) = box5674_8_gram90_run32 := by decide +kernel

private theorem box5674_8_gram90_run : box5674_8_gram88_right.bind (run row5674Orientation.signs 38 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b18481747693b0739073b062b932b291b430) = box5674_8_gram90_run32 :=
  run_from_eq row5674Orientation.signs 8 30 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b18481747693b0739073b062b932b291b430 box5674_8_gram90_run0_eq (run_from_eq row5674Orientation.signs 8 22 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b184 box5674_8_gram90_run8_eq (run_from_eq row5674Orientation.signs 8 14 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190 box5674_8_gram90_run16_eq (run_from_eq row5674Orientation.signs 8 6 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b184 box5674_8_gram90_run24_eq (box5674_8_gram90_run32_eq))))

def box5674_8_gram90 : Tree 12 := .close 38 0xb310b396b184b062b961b261b231b031b921b4303210b0a6b396b18481747163b162b932b291409132612190b43074b8a697a0976097b796b396b18481747693b0739073b062b932b291b430
private theorem box5674_8_gram90_checked : box5674_8_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram90_run (by decide +kernel)

def box5674_8_gram88 : Tree 12 := .split 48 0x74b8b796b184b073b062b932b291b430b796b396b1848174b062b932b29174b8b184b430b396b073b796b062b932a2958194b26395a2b396b93298703210a17371634091326180412190a3977693b293a293a193907390638043439140919031 7 9 (-103116809605574) box5674_8_gram89 box5674_8_gram90
private theorem box5674_8_gram88_checked : box5674_8_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram87_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram88_run box5674_8_gram88_left_eq box5674_8_gram88_right_eq box5674_8_gram89_checked box5674_8_gram90_checked

private def box5674_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram87_right.bind (run row5674Orientation.signs 8 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a295a29395a22130a3973296a293))).map Grid.toRows)
private def box5674_8_gram91_run0 : Option (Grid 12) := box5674_8_gram91_run0Rows.map Grid.ofRows
private theorem box5674_8_gram91_run0_eq : (box5674_8_gram87_right.bind (run row5674Orientation.signs 8 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a295a29395a22130a3973296a293)) = box5674_8_gram91_run0 := by decide +kernel

private def box5674_8_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram91_run0.bind (run row5674Orientation.signs 8 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a22130))).map Grid.toRows)
private def box5674_8_gram91_run8 : Option (Grid 12) := box5674_8_gram91_run8Rows.map Grid.ofRows
private theorem box5674_8_gram91_run8_eq : (box5674_8_gram91_run0.bind (run row5674Orientation.signs 8 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a22130)) = box5674_8_gram91_run8 := by decide +kernel

private def box5674_8_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram91_run8.bind (run row5674Orientation.signs 8 0x3210b396a2957293906395a25062b932))).map Grid.toRows)
private def box5674_8_gram91_run16 : Option (Grid 12) := box5674_8_gram91_run16Rows.map Grid.ofRows
private theorem box5674_8_gram91_run16_eq : (box5674_8_gram91_run8.bind (run row5674Orientation.signs 8 0x3210b396a2957293906395a25062b932)) = box5674_8_gram91_run16 := by decide +kernel

private theorem box5674_8_gram91_run : box5674_8_gram87_right.bind (run row5674Orientation.signs 24 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a295a29395a22130a3973296a293) = box5674_8_gram91_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a295a29395a22130a3973296a293 box5674_8_gram91_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a22130 box5674_8_gram91_run8_eq (box5674_8_gram91_run16_eq))

private def box5674_8_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram91_run16 0 0 7 9 (-103116809605574) false).map Grid.toRows)
private def box5674_8_gram91_left : Option (Grid 12) := box5674_8_gram91_leftRows.map Grid.ofRows
private theorem box5674_8_gram91_left_eq : splitChild? row5674Orientation.signs box5674_8_gram91_run16 0 0 7 9 (-103116809605574) false = box5674_8_gram91_left := by decide +kernel

private def box5674_8_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram91_run16 0 0 7 9 (-103116809605574) true).map Grid.toRows)
private def box5674_8_gram91_right : Option (Grid 12) := box5674_8_gram91_rightRows.map Grid.ofRows
private theorem box5674_8_gram91_right_eq : splitChild? row5674Orientation.signs box5674_8_gram91_run16 0 0 7 9 (-103116809605574) true = box5674_8_gram91_right := by decide +kernel

private def box5674_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram91_left.bind (run row5674Orientation.signs 8 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397))).map Grid.toRows)
private def box5674_8_gram92_run0 : Option (Grid 12) := box5674_8_gram92_run0Rows.map Grid.ofRows
private theorem box5674_8_gram92_run0_eq : (box5674_8_gram91_left.bind (run row5674Orientation.signs 8 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397)) = box5674_8_gram92_run0 := by decide +kernel

private def box5674_8_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram92_run0.bind (run row5674Orientation.signs 8 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3))).map Grid.toRows)
private def box5674_8_gram92_run8 : Option (Grid 12) := box5674_8_gram92_run8Rows.map Grid.ofRows
private theorem box5674_8_gram92_run8_eq : (box5674_8_gram92_run0.bind (run row5674Orientation.signs 8 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3)) = box5674_8_gram92_run8 := by decide +kernel

private def box5674_8_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram92_run8.bind (run row5674Orientation.signs 8 0x713221303210329772a5719275902130))).map Grid.toRows)
private def box5674_8_gram92_run16 : Option (Grid 12) := box5674_8_gram92_run16Rows.map Grid.ofRows
private theorem box5674_8_gram92_run16_eq : (box5674_8_gram92_run8.bind (run row5674Orientation.signs 8 0x713221303210329772a5719275902130)) = box5674_8_gram92_run16 := by decide +kernel

private theorem box5674_8_gram92_run : box5674_8_gram91_left.bind (run row5674Orientation.signs 24 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397) = box5674_8_gram92_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397 box5674_8_gram92_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3 box5674_8_gram92_run8_eq (box5674_8_gram92_run16_eq))

def box5674_8_gram92 : Tree 12 := .close 24 0x713221303210329772a5719275902130a297329772a595a27590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a397
private theorem box5674_8_gram92_checked : box5674_8_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram91_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram92_run (by decide +kernel)

private def box5674_8_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram91_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590a697a397a29772a57693729390737590))).map Grid.toRows)
private def box5674_8_gram93_run0 : Option (Grid 12) := box5674_8_gram93_run0Rows.map Grid.ofRows
private theorem box5674_8_gram93_run0_eq : (box5674_8_gram91_right.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590a697a397a29772a57693729390737590)) = box5674_8_gram93_run0 := by decide +kernel

private def box5674_8_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram93_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590))).map Grid.toRows)
private def box5674_8_gram93_run8 : Option (Grid 12) := box5674_8_gram93_run8Rows.map Grid.ofRows
private theorem box5674_8_gram93_run8_eq : (box5674_8_gram93_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590)) = box5674_8_gram93_run8 := by decide +kernel

private def box5674_8_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram93_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a297329772a5a29595a2))).map Grid.toRows)
private def box5674_8_gram93_run16 : Option (Grid 12) := box5674_8_gram93_run16Rows.map Grid.ofRows
private theorem box5674_8_gram93_run16_eq : (box5674_8_gram93_run8.bind (run row5674Orientation.signs 8 0x72a5a295729395a27590a297329772a5a29595a2)) = box5674_8_gram93_run16 := by decide +kernel

private def box5674_8_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram93_run16.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_8_gram93_run24 : Option (Grid 12) := box5674_8_gram93_run24Rows.map Grid.ofRows
private theorem box5674_8_gram93_run24_eq : (box5674_8_gram93_run16.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_8_gram93_run24 := by decide +kernel

private theorem box5674_8_gram93_run : box5674_8_gram91_right.bind (run row5674Orientation.signs 26 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590a697a397a29772a57693729390737590) = box5674_8_gram93_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590a697a397a29772a57693729390737590 box5674_8_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590 box5674_8_gram93_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x72a5a295729395a27590a297329772a5a29595a2 box5674_8_gram93_run16_eq (box5674_8_gram93_run24_eq)))

def box5674_8_gram93 : Tree 12 := .close 26 0x72a5a295729395a27590a297329772a5a29595a250a27590a29772a5a295a06395a27590a697a397a29772a57693729390737590
private theorem box5674_8_gram93_checked : box5674_8_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram91_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram93_run (by decide +kernel)

def box5674_8_gram91 : Tree 12 := .split 24 0x3210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a295a29395a22130a3973296a293 7 9 (-103116809605574) box5674_8_gram92 box5674_8_gram93
private theorem box5674_8_gram91_checked : box5674_8_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram87_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram91_run box5674_8_gram91_left_eq box5674_8_gram91_right_eq box5674_8_gram92_checked box5674_8_gram93_checked

def box5674_8_gram87 : Tree 12 := .split 0 0x0 3 9 (-148023317075183) box5674_8_gram88 box5674_8_gram91
private theorem box5674_8_gram87_checked : box5674_8_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram83_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram87_run box5674_8_gram87_left_eq box5674_8_gram87_right_eq box5674_8_gram88_checked box5674_8_gram91_checked

def box5674_8_gram83 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (43448595549854) box5674_8_gram84 box5674_8_gram87
private theorem box5674_8_gram83_checked : box5674_8_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram82_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram83_run box5674_8_gram83_left_eq box5674_8_gram83_right_eq box5674_8_gram84_checked box5674_8_gram87_checked

private def box5674_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram82_right.bind (run row5674Orientation.signs 6 0xa173b932a397719676939073))).map Grid.toRows)
private def box5674_8_gram94_run0 : Option (Grid 12) := box5674_8_gram94_run0Rows.map Grid.ofRows
private theorem box5674_8_gram94_run0_eq : (box5674_8_gram82_right.bind (run row5674Orientation.signs 6 0xa173b932a397719676939073)) = box5674_8_gram94_run0 := by decide +kernel

private theorem box5674_8_gram94_run : box5674_8_gram82_right.bind (run row5674Orientation.signs 6 0xa173b932a397719676939073) = box5674_8_gram94_run0 :=
  box5674_8_gram94_run0_eq

private def box5674_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram94_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5674_8_gram94_left : Option (Grid 12) := box5674_8_gram94_leftRows.map Grid.ofRows
private theorem box5674_8_gram94_left_eq : splitChild? row5674Orientation.signs box5674_8_gram94_run0 0 0 1 9 (43448595549854) false = box5674_8_gram94_left := by decide +kernel

private def box5674_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram94_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5674_8_gram94_right : Option (Grid 12) := box5674_8_gram94_rightRows.map Grid.ofRows
private theorem box5674_8_gram94_right_eq : splitChild? row5674Orientation.signs box5674_8_gram94_run0 0 0 1 9 (43448595549854) true = box5674_8_gram94_right := by decide +kernel

private def box5674_8_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram94_left.bind (run row5674Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190))).map Grid.toRows)
private def box5674_8_gram95_run0 : Option (Grid 12) := box5674_8_gram95_run0Rows.map Grid.ofRows
private theorem box5674_8_gram95_run0_eq : (box5674_8_gram94_left.bind (run row5674Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190)) = box5674_8_gram95_run0 := by decide +kernel

private def box5674_8_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram95_run0.bind (run row5674Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a1976197))).map Grid.toRows)
private def box5674_8_gram95_run8 : Option (Grid 12) := box5674_8_gram95_run8Rows.map Grid.ofRows
private theorem box5674_8_gram95_run8_eq : (box5674_8_gram95_run0.bind (run row5674Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a1976197)) = box5674_8_gram95_run8 := by decide +kernel

private def box5674_8_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram95_run8.bind (run row5674Orientation.signs 4 0x32103297219772a5))).map Grid.toRows)
private def box5674_8_gram95_run16 : Option (Grid 12) := box5674_8_gram95_run16Rows.map Grid.ofRows
private theorem box5674_8_gram95_run16_eq : (box5674_8_gram95_run8.bind (run row5674Orientation.signs 4 0x32103297219772a5)) = box5674_8_gram95_run16 := by decide +kernel

private theorem box5674_8_gram95_run : box5674_8_gram94_left.bind (run row5674Orientation.signs 20 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190) = box5674_8_gram95_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190 box5674_8_gram95_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x32103297219772a57590729095a25062a2919261a1976197 box5674_8_gram95_run8_eq (box5674_8_gram95_run16_eq))

def box5674_8_gram95 : Tree 12 := .close 20 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190
private theorem box5674_8_gram95_checked : box5674_8_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram94_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram95_run (by decide +kernel)

private def box5674_8_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram94_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_8_gram96_run0 : Option (Grid 12) := box5674_8_gram96_run0Rows.map Grid.ofRows
private theorem box5674_8_gram96_run0_eq : (box5674_8_gram94_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_8_gram96_run0 := by decide +kernel

private theorem box5674_8_gram96_run : box5674_8_gram94_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_8_gram96_run0 :=
  box5674_8_gram96_run0_eq

private def box5674_8_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram96_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5674_8_gram96_left : Option (Grid 12) := box5674_8_gram96_leftRows.map Grid.ofRows
private theorem box5674_8_gram96_left_eq : splitChild? row5674Orientation.signs box5674_8_gram96_run0 0 0 3 9 (-148023317075183) false = box5674_8_gram96_left := by decide +kernel

private def box5674_8_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram96_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5674_8_gram96_right : Option (Grid 12) := box5674_8_gram96_rightRows.map Grid.ofRows
private theorem box5674_8_gram96_right_eq : splitChild? row5674Orientation.signs box5674_8_gram96_run0 0 0 3 9 (-148023317075183) true = box5674_8_gram96_right := by decide +kernel

private def box5674_8_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram96_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796b3967693b29390739063439140919031))).map Grid.toRows)
private def box5674_8_gram97_run0 : Option (Grid 12) := box5674_8_gram97_run0Rows.map Grid.ofRows
private theorem box5674_8_gram97_run0_eq : (box5674_8_gram96_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796b3967693b29390739063439140919031)) = box5674_8_gram97_run0 := by decide +kernel

private def box5674_8_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram97_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796))).map Grid.toRows)
private def box5674_8_gram97_run8 : Option (Grid 12) := box5674_8_gram97_run8Rows.map Grid.ofRows
private theorem box5674_8_gram97_run8_eq : (box5674_8_gram97_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796)) = box5674_8_gram97_run8 := by decide +kernel

private def box5674_8_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram97_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430))).map Grid.toRows)
private def box5674_8_gram97_run16 : Option (Grid 12) := box5674_8_gram97_run16Rows.map Grid.ofRows
private theorem box5674_8_gram97_run16_eq : (box5674_8_gram97_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430)) = box5674_8_gram97_run16 := by decide +kernel

private def box5674_8_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram97_run16.bind (run row5674Orientation.signs 5 0x321021b6b1848174b430))).map Grid.toRows)
private def box5674_8_gram97_run24 : Option (Grid 12) := box5674_8_gram97_run24Rows.map Grid.ofRows
private theorem box5674_8_gram97_run24_eq : (box5674_8_gram97_run16.bind (run row5674Orientation.signs 5 0x321021b6b1848174b430)) = box5674_8_gram97_run24 := by decide +kernel

private theorem box5674_8_gram97_run : box5674_8_gram96_left.bind (run row5674Orientation.signs 29 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796b3967693b29390739063439140919031) = box5674_8_gram97_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796b3967693b29390739063439140919031 box5674_8_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796 box5674_8_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430 box5674_8_gram97_run16_eq (box5674_8_gram97_run24_eq)))

def box5674_8_gram97 : Tree 12 := .close 29 0x321021b6b1848174b43074b8b796b396b243b062b9324290b430b073b243b0624291409142902190b796b3967693b29390739063439140919031
private theorem box5674_8_gram97_checked : box5674_8_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram96_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram97_run (by decide +kernel)

private def box5674_8_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram96_right.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062b93240912190b7967693b2939063b932))).map Grid.toRows)
private def box5674_8_gram98_run0 : Option (Grid 12) := box5674_8_gram98_run0Rows.map Grid.ofRows
private theorem box5674_8_gram98_run0_eq : (box5674_8_gram96_right.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062b93240912190b7967693b2939063b932)) = box5674_8_gram98_run0 := by decide +kernel

private def box5674_8_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram98_run0.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062))).map Grid.toRows)
private def box5674_8_gram98_run8 : Option (Grid 12) := box5674_8_gram98_run8Rows.map Grid.ofRows
private theorem box5674_8_gram98_run8_eq : (box5674_8_gram98_run0.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062)) = box5674_8_gram98_run8 := by decide +kernel

private def box5674_8_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram98_run8.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b43074b84097b796b43074b8b396b293))).map Grid.toRows)
private def box5674_8_gram98_run16 : Option (Grid 12) := box5674_8_gram98_run16Rows.map Grid.ofRows
private theorem box5674_8_gram98_run16_eq : (box5674_8_gram98_run8.bind (run row5674Orientation.signs 8 0x321021b63296b1848174b43074b84097b796b43074b8b396b293)) = box5674_8_gram98_run16 := by decide +kernel

private def box5674_8_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram98_run16.bind (run row5674Orientation.signs 5 0x321021b63296b1848174))).map Grid.toRows)
private def box5674_8_gram98_run24 : Option (Grid 12) := box5674_8_gram98_run24Rows.map Grid.ofRows
private theorem box5674_8_gram98_run24_eq : (box5674_8_gram98_run16.bind (run row5674Orientation.signs 5 0x321021b63296b1848174)) = box5674_8_gram98_run24 := by decide +kernel

private theorem box5674_8_gram98_run : box5674_8_gram96_right.bind (run row5674Orientation.signs 29 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062b93240912190b7967693b2939063b932) = box5674_8_gram98_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062b93240912190b7967693b2939063b932 box5674_8_gram98_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062 box5674_8_gram98_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x321021b63296b1848174b43074b84097b796b43074b8b396b293 box5674_8_gram98_run16_eq (box5674_8_gram98_run24_eq)))

def box5674_8_gram98 : Tree 12 := .close 29 0x321021b63296b1848174b43074b84097b796b43074b8b396b293b073b932b4303210b796b396b073b062b93240912190b7967693b2939063b932
private theorem box5674_8_gram98_checked : box5674_8_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram96_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram98_run (by decide +kernel)

def box5674_8_gram96 : Tree 12 := .split 1 0x4391 3 9 (-148023317075183) box5674_8_gram97 box5674_8_gram98
private theorem box5674_8_gram96_checked : box5674_8_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram94_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram96_run box5674_8_gram96_left_eq box5674_8_gram96_right_eq box5674_8_gram97_checked box5674_8_gram98_checked

def box5674_8_gram94 : Tree 12 := .split 6 0xa173b932a397719676939073 1 9 (43448595549854) box5674_8_gram95 box5674_8_gram96
private theorem box5674_8_gram94_checked : box5674_8_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram94_run box5674_8_gram94_left_eq box5674_8_gram94_right_eq box5674_8_gram95_checked box5674_8_gram96_checked

def box5674_8_gram82 : Tree 12 := .split 1 0x9063 7 9 (-91561698861648) box5674_8_gram83 box5674_8_gram94
private theorem box5674_8_gram82_checked : box5674_8_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram76_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram82_run box5674_8_gram82_left_eq box5674_8_gram82_right_eq box5674_8_gram83_checked box5674_8_gram94_checked

def box5674_8_gram76 : Tree 12 := .split 0 0x0 3 9 (-167719813483758) box5674_8_gram77 box5674_8_gram82
private theorem box5674_8_gram76_checked : box5674_8_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram76_run box5674_8_gram76_left_eq box5674_8_gram76_right_eq box5674_8_gram77_checked box5674_8_gram82_checked

private theorem box5674_8_gram99_run : box5674_8_gram75_right.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram75_right :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram75_right

private def box5674_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram75_right 0 0 3 9 (-157770450968113) false).map Grid.toRows)
private def box5674_8_gram99_left : Option (Grid 12) := box5674_8_gram99_leftRows.map Grid.ofRows
private theorem box5674_8_gram99_left_eq : splitChild? row5674Orientation.signs box5674_8_gram75_right 0 0 3 9 (-157770450968113) false = box5674_8_gram99_left := by decide +kernel

private def box5674_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram75_right 0 0 3 9 (-157770450968113) true).map Grid.toRows)
private def box5674_8_gram99_right : Option (Grid 12) := box5674_8_gram99_rightRows.map Grid.ofRows
private theorem box5674_8_gram99_right_eq : splitChild? row5674Orientation.signs box5674_8_gram75_right 0 0 3 9 (-157770450968113) true = box5674_8_gram99_right := by decide +kernel

private def box5674_8_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram99_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram100_run0 : Option (Grid 12) := box5674_8_gram100_run0Rows.map Grid.ofRows
private theorem box5674_8_gram100_run0_eq : (box5674_8_gram99_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram100_run0 := by decide +kernel

private theorem box5674_8_gram100_run : box5674_8_gram99_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram100_run0 :=
  box5674_8_gram100_run0_eq

def box5674_8_gram100 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram100_checked : box5674_8_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram99_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram100_run (by decide +kernel)

private def box5674_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram99_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063))).map Grid.toRows)
private def box5674_8_gram101_run0 : Option (Grid 12) := box5674_8_gram101_run0Rows.map Grid.ofRows
private theorem box5674_8_gram101_run0_eq : (box5674_8_gram99_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063)) = box5674_8_gram101_run0 := by decide +kernel

private theorem box5674_8_gram101_run : box5674_8_gram99_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063) = box5674_8_gram101_run0 :=
  box5674_8_gram101_run0_eq

private def box5674_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram101_run0 0 0 7 9 (-91561698861648) false).map Grid.toRows)
private def box5674_8_gram101_left : Option (Grid 12) := box5674_8_gram101_leftRows.map Grid.ofRows
private theorem box5674_8_gram101_left_eq : splitChild? row5674Orientation.signs box5674_8_gram101_run0 0 0 7 9 (-91561698861648) false = box5674_8_gram101_left := by decide +kernel

private def box5674_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram101_run0 0 0 7 9 (-91561698861648) true).map Grid.toRows)
private def box5674_8_gram101_right : Option (Grid 12) := box5674_8_gram101_rightRows.map Grid.ofRows
private theorem box5674_8_gram101_right_eq : splitChild? row5674Orientation.signs box5674_8_gram101_run0 0 0 7 9 (-91561698861648) true = box5674_8_gram101_right := by decide +kernel

private def box5674_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram101_left.bind (run row5674Orientation.signs 3 0x7163a3977693))).map Grid.toRows)
private def box5674_8_gram102_run0 : Option (Grid 12) := box5674_8_gram102_run0Rows.map Grid.ofRows
private theorem box5674_8_gram102_run0_eq : (box5674_8_gram101_left.bind (run row5674Orientation.signs 3 0x7163a3977693)) = box5674_8_gram102_run0 := by decide +kernel

private theorem box5674_8_gram102_run : box5674_8_gram101_left.bind (run row5674Orientation.signs 3 0x7163a3977693) = box5674_8_gram102_run0 :=
  box5674_8_gram102_run0_eq

private def box5674_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram102_run0 0 0 3 9 (-143048635817360) false).map Grid.toRows)
private def box5674_8_gram102_left : Option (Grid 12) := box5674_8_gram102_leftRows.map Grid.ofRows
private theorem box5674_8_gram102_left_eq : splitChild? row5674Orientation.signs box5674_8_gram102_run0 0 0 3 9 (-143048635817360) false = box5674_8_gram102_left := by decide +kernel

private def box5674_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram102_run0 0 0 3 9 (-143048635817360) true).map Grid.toRows)
private def box5674_8_gram102_right : Option (Grid 12) := box5674_8_gram102_rightRows.map Grid.ofRows
private theorem box5674_8_gram102_right_eq : splitChild? row5674Orientation.signs box5674_8_gram102_run0 0 0 3 9 (-143048635817360) true = box5674_8_gram102_right := by decide +kernel

private def box5674_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram102_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram103_run0 : Option (Grid 12) := box5674_8_gram103_run0Rows.map Grid.ofRows
private theorem box5674_8_gram103_run0_eq : (box5674_8_gram102_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram103_run0 := by decide +kernel

private theorem box5674_8_gram103_run : box5674_8_gram102_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram103_run0 :=
  box5674_8_gram103_run0_eq

def box5674_8_gram103 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram103_checked : box5674_8_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram103_run (by decide +kernel)

private def box5674_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram102_right.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397b796b39632967693a29391739063b932))).map Grid.toRows)
private def box5674_8_gram104_run0 : Option (Grid 12) := box5674_8_gram104_run0Rows.map Grid.ofRows
private theorem box5674_8_gram104_run0_eq : (box5674_8_gram102_right.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397b796b39632967693a29391739063b932)) = box5674_8_gram104_run0 := by decide +kernel

private def box5674_8_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram104_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397))).map Grid.toRows)
private def box5674_8_gram104_run8 : Option (Grid 12) := box5674_8_gram104_run8Rows.map Grid.ofRows
private theorem box5674_8_gram104_run8_eq : (box5674_8_gram104_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397)) = box5674_8_gram104_run8 := by decide +kernel

private def box5674_8_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram104_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a293))).map Grid.toRows)
private def box5674_8_gram104_run16 : Option (Grid 12) := box5674_8_gram104_run16Rows.map Grid.ofRows
private theorem box5674_8_gram104_run16_eq : (box5674_8_gram104_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a293)) = box5674_8_gram104_run16 := by decide +kernel

private def box5674_8_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram104_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b93260324391))).map Grid.toRows)
private def box5674_8_gram104_run24 : Option (Grid 12) := box5674_8_gram104_run24Rows.map Grid.ofRows
private theorem box5674_8_gram104_run24_eq : (box5674_8_gram104_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b93260324391)) = box5674_8_gram104_run24 := by decide +kernel

private def box5674_8_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram104_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295))).map Grid.toRows)
private def box5674_8_gram104_run32 : Option (Grid 12) := box5674_8_gram104_run32Rows.map Grid.ofRows
private theorem box5674_8_gram104_run32_eq : (box5674_8_gram104_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295)) = box5674_8_gram104_run32 := by decide +kernel

private def box5674_8_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram104_run32.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062))).map Grid.toRows)
private def box5674_8_gram104_run40 : Option (Grid 12) := box5674_8_gram104_run40Rows.map Grid.ofRows
private theorem box5674_8_gram104_run40_eq : (box5674_8_gram104_run32.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062)) = box5674_8_gram104_run40 := by decide +kernel

private def box5674_8_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram104_run40.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297))).map Grid.toRows)
private def box5674_8_gram104_run48 : Option (Grid 12) := box5674_8_gram104_run48Rows.map Grid.ofRows
private theorem box5674_8_gram104_run48_eq : (box5674_8_gram104_run40.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297)) = box5674_8_gram104_run48 := by decide +kernel

private def box5674_8_gram104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram104_run48.bind (run row5674Orientation.signs 7 0x3210329721b672a5a295b1848174))).map Grid.toRows)
private def box5674_8_gram104_run56 : Option (Grid 12) := box5674_8_gram104_run56Rows.map Grid.ofRows
private theorem box5674_8_gram104_run56_eq : (box5674_8_gram104_run48.bind (run row5674Orientation.signs 7 0x3210329721b672a5a295b1848174)) = box5674_8_gram104_run56 := by decide +kernel

private theorem box5674_8_gram104_run : box5674_8_gram102_right.bind (run row5674Orientation.signs 63 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397b796b39632967693a29391739063b932) = box5674_8_gram104_run56 :=
  run_from_eq row5674Orientation.signs 8 55 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397b796b39632967693a29391739063b932 box5674_8_gram104_run0_eq (run_from_eq row5674Orientation.signs 8 47 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397 box5674_8_gram104_run8_eq (run_from_eq row5674Orientation.signs 8 39 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a293 box5674_8_gram104_run16_eq (run_from_eq row5674Orientation.signs 8 31 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b93260324391 box5674_8_gram104_run24_eq (run_from_eq row5674Orientation.signs 8 23 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295 box5674_8_gram104_run32_eq (run_from_eq row5674Orientation.signs 8 15 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062 box5674_8_gram104_run40_eq (run_from_eq row5674Orientation.signs 8 7 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297 box5674_8_gram104_run48_eq (box5674_8_gram104_run56_eq)))))))

def box5674_8_gram104 : Tree 12 := .close 63 0x3210329721b672a5a295b18481747192b2917590b430213074b8a2973297b39672a5b1848174a293729395a2b062b93260327590b430321074b8b396a295b293a29395a2b0625062b9326032439140919031b43021303210a295b293a2939173b073716395a2439140912130a397b796b39632967693a29391739063b932
private theorem box5674_8_gram104_checked : box5674_8_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram102_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram104_run (by decide +kernel)

def box5674_8_gram102 : Tree 12 := .split 3 0x7163a3977693 3 9 (-143048635817360) box5674_8_gram103 box5674_8_gram104
private theorem box5674_8_gram102_checked : box5674_8_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram101_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram102_run box5674_8_gram102_left_eq box5674_8_gram102_right_eq box5674_8_gram103_checked box5674_8_gram104_checked

private def box5674_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram101_right.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073))).map Grid.toRows)
private def box5674_8_gram105_run0 : Option (Grid 12) := box5674_8_gram105_run0Rows.map Grid.ofRows
private theorem box5674_8_gram105_run0_eq : (box5674_8_gram101_right.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073)) = box5674_8_gram105_run0 := by decide +kernel

private def box5674_8_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run0.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430))).map Grid.toRows)
private def box5674_8_gram105_run8 : Option (Grid 12) := box5674_8_gram105_run8Rows.map Grid.ofRows
private theorem box5674_8_gram105_run8_eq : (box5674_8_gram105_run0.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430)) = box5674_8_gram105_run8 := by decide +kernel

private def box5674_8_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run8.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396))).map Grid.toRows)
private def box5674_8_gram105_run16 : Option (Grid 12) := box5674_8_gram105_run16Rows.map Grid.ofRows
private theorem box5674_8_gram105_run16_eq : (box5674_8_gram105_run8.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396)) = box5674_8_gram105_run16 := by decide +kernel

private def box5674_8_gram105_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run16.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b430))).map Grid.toRows)
private def box5674_8_gram105_run24 : Option (Grid 12) := box5674_8_gram105_run24Rows.map Grid.ofRows
private theorem box5674_8_gram105_run24_eq : (box5674_8_gram105_run16.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b430)) = box5674_8_gram105_run24 := by decide +kernel

private def box5674_8_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run24.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291))).map Grid.toRows)
private def box5674_8_gram105_run32 : Option (Grid 12) := box5674_8_gram105_run32Rows.map Grid.ofRows
private theorem box5674_8_gram105_run32_eq : (box5674_8_gram105_run24.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291)) = box5674_8_gram105_run32 := by decide +kernel

private def box5674_8_gram105_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run32.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291))).map Grid.toRows)
private def box5674_8_gram105_run40 : Option (Grid 12) := box5674_8_gram105_run40Rows.map Grid.ofRows
private theorem box5674_8_gram105_run40_eq : (box5674_8_gram105_run32.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291)) = box5674_8_gram105_run40 := by decide +kernel

private def box5674_8_gram105_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run40.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8))).map Grid.toRows)
private def box5674_8_gram105_run48 : Option (Grid 12) := box5674_8_gram105_run48Rows.map Grid.ofRows
private theorem box5674_8_gram105_run48_eq : (box5674_8_gram105_run40.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8)) = box5674_8_gram105_run48 := by decide +kernel

private def box5674_8_gram105_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run48.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396))).map Grid.toRows)
private def box5674_8_gram105_run56 : Option (Grid 12) := box5674_8_gram105_run56Rows.map Grid.ofRows
private theorem box5674_8_gram105_run56_eq : (box5674_8_gram105_run48.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396)) = box5674_8_gram105_run56 := by decide +kernel

private def box5674_8_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run56.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174))).map Grid.toRows)
private def box5674_8_gram105_run64 : Option (Grid 12) := box5674_8_gram105_run64Rows.map Grid.ofRows
private theorem box5674_8_gram105_run64_eq : (box5674_8_gram105_run56.bind (run row5674Orientation.signs 8 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174)) = box5674_8_gram105_run64 := by decide +kernel

private def box5674_8_gram105_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_run64.bind (run row5674Orientation.signs 7 0x74b8b796b396b1848174b073b062))).map Grid.toRows)
private def box5674_8_gram105_run72 : Option (Grid 12) := box5674_8_gram105_run72Rows.map Grid.ofRows
private theorem box5674_8_gram105_run72_eq : (box5674_8_gram105_run64.bind (run row5674Orientation.signs 7 0x74b8b796b396b1848174b073b062)) = box5674_8_gram105_run72 := by decide +kernel

private theorem box5674_8_gram105_run : box5674_8_gram101_right.bind (run row5674Orientation.signs 79 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073) = box5674_8_gram105_run72 :=
  run_from_eq row5674Orientation.signs 8 71 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073 box5674_8_gram105_run0_eq (run_from_eq row5674Orientation.signs 8 63 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430 box5674_8_gram105_run8_eq (run_from_eq row5674Orientation.signs 8 55 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396 box5674_8_gram105_run16_eq (run_from_eq row5674Orientation.signs 8 47 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b430 box5674_8_gram105_run24_eq (run_from_eq row5674Orientation.signs 8 39 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291 box5674_8_gram105_run32_eq (run_from_eq row5674Orientation.signs 8 31 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291 box5674_8_gram105_run40_eq (run_from_eq row5674Orientation.signs 8 23 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8 box5674_8_gram105_run48_eq (run_from_eq row5674Orientation.signs 8 15 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396 box5674_8_gram105_run56_eq (run_from_eq row5674Orientation.signs 8 7 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174 box5674_8_gram105_run64_eq (box5674_8_gram105_run72_eq)))))))))

private def box5674_8_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram105_run72 0 0 1 9 (80751771937723) false).map Grid.toRows)
private def box5674_8_gram105_left : Option (Grid 12) := box5674_8_gram105_leftRows.map Grid.ofRows
private theorem box5674_8_gram105_left_eq : splitChild? row5674Orientation.signs box5674_8_gram105_run72 0 0 1 9 (80751771937723) false = box5674_8_gram105_left := by decide +kernel

private def box5674_8_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram105_run72 0 0 1 9 (80751771937723) true).map Grid.toRows)
private def box5674_8_gram105_right : Option (Grid 12) := box5674_8_gram105_rightRows.map Grid.ofRows
private theorem box5674_8_gram105_right_eq : splitChild? row5674Orientation.signs box5674_8_gram105_run72 0 0 1 9 (80751771937723) true = box5674_8_gram105_right := by decide +kernel

private def box5674_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_left.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b1848174b073b062b9324391b2914091b430))).map Grid.toRows)
private def box5674_8_gram106_run0 : Option (Grid 12) := box5674_8_gram106_run0Rows.map Grid.ofRows
private theorem box5674_8_gram106_run0_eq : (box5674_8_gram105_left.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b1848174b073b062b9324391b2914091b430)) = box5674_8_gram106_run0 := by decide +kernel

private def box5674_8_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram106_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b184))).map Grid.toRows)
private def box5674_8_gram106_run8 : Option (Grid 12) := box5674_8_gram106_run8Rows.map Grid.ofRows
private theorem box5674_8_gram106_run8_eq : (box5674_8_gram106_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b184)) = box5674_8_gram106_run8 := by decide +kernel

private def box5674_8_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram106_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b796b396b073))).map Grid.toRows)
private def box5674_8_gram106_run16 : Option (Grid 12) := box5674_8_gram106_run16Rows.map Grid.ofRows
private theorem box5674_8_gram106_run16_eq : (box5674_8_gram106_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b796b396b073)) = box5674_8_gram106_run16 := by decide +kernel

private def box5674_8_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram106_run16.bind (run row5674Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5674_8_gram106_run24 : Option (Grid 12) := box5674_8_gram106_run24Rows.map Grid.ofRows
private theorem box5674_8_gram106_run24_eq : (box5674_8_gram106_run16.bind (run row5674Orientation.signs 1 0x3120)) = box5674_8_gram106_run24 := by decide +kernel

private theorem box5674_8_gram106_run : box5674_8_gram105_left.bind (run row5674Orientation.signs 25 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b1848174b073b062b9324391b2914091b430) = box5674_8_gram106_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b1848174b073b062b9324391b2914091b430 box5674_8_gram106_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b184 box5674_8_gram106_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x312021b6b1848174b43074b8b796b396b073 box5674_8_gram106_run16_eq (box5674_8_gram106_run24_eq)))

def box5674_8_gram106 : Tree 12 := .close 25 0x312021b6b1848174b43074b8b796b396b073b062b932b2917490b430b796b396b1848174b073b062b9324391b2914091b430
private theorem box5674_8_gram106_checked : box5674_8_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram105_left = true :=
  Tree.checkToFrom_close_eq box5674_8_gram106_run (by decide +kernel)

private def box5674_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram105_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_8_gram107_run0 : Option (Grid 12) := box5674_8_gram107_run0Rows.map Grid.ofRows
private theorem box5674_8_gram107_run0_eq : (box5674_8_gram105_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_8_gram107_run0 := by decide +kernel

private theorem box5674_8_gram107_run : box5674_8_gram105_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_8_gram107_run0 :=
  box5674_8_gram107_run0_eq

def box5674_8_gram107 : Tree 12 := .close 1 0x9031
private theorem box5674_8_gram107_checked : box5674_8_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram105_right = true :=
  Tree.checkToFrom_close_eq box5674_8_gram107_run (by decide +kernel)

def box5674_8_gram105 : Tree 12 := .split 79 0x74b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b184b062b932b291b430b396b1848174b062b932b291b43074b8b1848174b073b43074b8b796b396b062b932b291b184817474b87490b430b073716343914091b796769391739073 1 9 (80751771937723) box5674_8_gram106 box5674_8_gram107
private theorem box5674_8_gram105_checked : box5674_8_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram101_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram105_run box5674_8_gram105_left_eq box5674_8_gram105_right_eq box5674_8_gram106_checked box5674_8_gram107_checked

def box5674_8_gram101 : Tree 12 := .split 5 0xb396b062b932b2939063 7 9 (-91561698861648) box5674_8_gram102 box5674_8_gram105
private theorem box5674_8_gram101_checked : box5674_8_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram99_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram101_run box5674_8_gram101_left_eq box5674_8_gram101_right_eq box5674_8_gram102_checked box5674_8_gram105_checked

def box5674_8_gram99 : Tree 12 := .split 0 0x0 3 9 (-157770450968113) box5674_8_gram100 box5674_8_gram101
private theorem box5674_8_gram99_checked : box5674_8_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box5674_8_gram99_run box5674_8_gram99_left_eq box5674_8_gram99_right_eq box5674_8_gram100_checked box5674_8_gram101_checked

def box5674_8_gram75 : Tree 12 := .split 0 0x0 1 9 (64666156701617) box5674_8_gram76 box5674_8_gram99
theorem box5674_8_gram75_checked : box5674_8_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_8_gram74_left = true :=
  Tree.checkToFrom_split_eq box5674_8_gram75_run box5674_8_gram75_left_eq box5674_8_gram75_right_eq box5674_8_gram76_checked box5674_8_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

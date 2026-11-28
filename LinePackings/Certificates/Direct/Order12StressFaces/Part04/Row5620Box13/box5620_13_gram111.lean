module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_13_gram111_run : box5620_13_gram110_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram110_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram110_left

private def box5620_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram110_left 0 0 1 9 (47645956276586) false).map Grid.toRows)
private def box5620_13_gram111_left : Option (Grid 12) := box5620_13_gram111_leftRows.map Grid.ofRows
private theorem box5620_13_gram111_left_eq : splitChild? row5620Orientation.signs box5620_13_gram110_left 0 0 1 9 (47645956276586) false = box5620_13_gram111_left := by decide +kernel

private def box5620_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram110_left 0 0 1 9 (47645956276586) true).map Grid.toRows)
private def box5620_13_gram111_right : Option (Grid 12) := box5620_13_gram111_rightRows.map Grid.ofRows
private theorem box5620_13_gram111_right_eq : splitChild? row5620Orientation.signs box5620_13_gram110_left 0 0 1 9 (47645956276586) true = box5620_13_gram111_right := by decide +kernel

private theorem box5620_13_gram112_run : box5620_13_gram111_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram111_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram111_left

private def box5620_13_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram111_left 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram112_left : Option (Grid 12) := box5620_13_gram112_leftRows.map Grid.ofRows
private theorem box5620_13_gram112_left_eq : splitChild? row5620Orientation.signs box5620_13_gram111_left 0 0 3 9 (-149621422520732) false = box5620_13_gram112_left := by decide +kernel

private def box5620_13_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram111_left 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram112_right : Option (Grid 12) := box5620_13_gram112_rightRows.map Grid.ofRows
private theorem box5620_13_gram112_right_eq : splitChild? row5620Orientation.signs box5620_13_gram111_left 0 0 3 9 (-149621422520732) true = box5620_13_gram112_right := by decide +kernel

private def box5620_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram112_left.bind (run row5620Orientation.signs 8 0x2190a29595a2a291a1737163a063a397a693769390739063))).map Grid.toRows)
private def box5620_13_gram113_run0 : Option (Grid 12) := box5620_13_gram113_run0Rows.map Grid.ofRows
private theorem box5620_13_gram113_run0_eq : (box5620_13_gram112_left.bind (run row5620Orientation.signs 8 0x2190a29595a2a291a1737163a063a397a693769390739063)) = box5620_13_gram113_run0 := by decide +kernel

private def box5620_13_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram113_run0.bind (run row5620Orientation.signs 4 0x2190a29595a2a291))).map Grid.toRows)
private def box5620_13_gram113_run8 : Option (Grid 12) := box5620_13_gram113_run8Rows.map Grid.ofRows
private theorem box5620_13_gram113_run8_eq : (box5620_13_gram113_run0.bind (run row5620Orientation.signs 4 0x2190a29595a2a291)) = box5620_13_gram113_run8 := by decide +kernel

private theorem box5620_13_gram113_run : box5620_13_gram112_left.bind (run row5620Orientation.signs 12 0x2190a29595a2a291a1737163a063a397a693769390739063) = box5620_13_gram113_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x2190a29595a2a291a1737163a063a397a693769390739063 box5620_13_gram113_run0_eq (box5620_13_gram113_run8_eq)

private def box5620_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram113_run8 0 0 7 9 (-106991283110624) false).map Grid.toRows)
private def box5620_13_gram113_left : Option (Grid 12) := box5620_13_gram113_leftRows.map Grid.ofRows
private theorem box5620_13_gram113_left_eq : splitChild? row5620Orientation.signs box5620_13_gram113_run8 0 0 7 9 (-106991283110624) false = box5620_13_gram113_left := by decide +kernel

private def box5620_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram113_run8 0 0 7 9 (-106991283110624) true).map Grid.toRows)
private def box5620_13_gram113_right : Option (Grid 12) := box5620_13_gram113_rightRows.map Grid.ofRows
private theorem box5620_13_gram113_right_eq : splitChild? row5620Orientation.signs box5620_13_gram113_run8 0 0 7 9 (-106991283110624) true = box5620_13_gram113_right := by decide +kernel

private def box5620_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram113_left.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a063a697a397a0977693))).map Grid.toRows)
private def box5620_13_gram114_run0 : Option (Grid 12) := box5620_13_gram114_run0Rows.map Grid.ofRows
private theorem box5620_13_gram114_run0_eq : (box5620_13_gram113_left.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a063a697a397a0977693)) = box5620_13_gram114_run0 := by decide +kernel

private def box5620_13_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram114_run0.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_13_gram114_run8 : Option (Grid 12) := box5620_13_gram114_run8Rows.map Grid.ofRows
private theorem box5620_13_gram114_run8_eq : (box5620_13_gram114_run0.bind (run row5620Orientation.signs 1 0xa295)) = box5620_13_gram114_run8 := by decide +kernel

private theorem box5620_13_gram114_run : box5620_13_gram113_left.bind (run row5620Orientation.signs 9 0xa29595a2a291a173a063a697a397a0977693) = box5620_13_gram114_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0xa29595a2a291a173a063a697a397a0977693 box5620_13_gram114_run0_eq (box5620_13_gram114_run8_eq)

private def box5620_13_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram114_run8 0 0 1 9 (37664124189457) false).map Grid.toRows)
private def box5620_13_gram114_left : Option (Grid 12) := box5620_13_gram114_leftRows.map Grid.ofRows
private theorem box5620_13_gram114_left_eq : splitChild? row5620Orientation.signs box5620_13_gram114_run8 0 0 1 9 (37664124189457) false = box5620_13_gram114_left := by decide +kernel

private def box5620_13_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram114_run8 0 0 1 9 (37664124189457) true).map Grid.toRows)
private def box5620_13_gram114_right : Option (Grid 12) := box5620_13_gram114_rightRows.map Grid.ofRows
private theorem box5620_13_gram114_right_eq : splitChild? row5620Orientation.signs box5620_13_gram114_run8 0 0 1 9 (37664124189457) true = box5620_13_gram114_right := by decide +kernel

private def box5620_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram114_left.bind (run row5620Orientation.signs 8 0x72a5a2957293a29175902190321095a250a2a29192612190))).map Grid.toRows)
private def box5620_13_gram115_run0 : Option (Grid 12) := box5620_13_gram115_run0Rows.map Grid.ofRows
private theorem box5620_13_gram115_run0_eq : (box5620_13_gram114_left.bind (run row5620Orientation.signs 8 0x72a5a2957293a29175902190321095a250a2a29192612190)) = box5620_13_gram115_run0 := by decide +kernel

private def box5620_13_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram115_run0.bind (run row5620Orientation.signs 4 0x72a5a2957293a291))).map Grid.toRows)
private def box5620_13_gram115_run8 : Option (Grid 12) := box5620_13_gram115_run8Rows.map Grid.ofRows
private theorem box5620_13_gram115_run8_eq : (box5620_13_gram115_run0.bind (run row5620Orientation.signs 4 0x72a5a2957293a291)) = box5620_13_gram115_run8 := by decide +kernel

private theorem box5620_13_gram115_run : box5620_13_gram114_left.bind (run row5620Orientation.signs 12 0x72a5a2957293a29175902190321095a250a2a29192612190) = box5620_13_gram115_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x72a5a2957293a29175902190321095a250a2a29192612190 box5620_13_gram115_run0_eq (box5620_13_gram115_run8_eq)

def box5620_13_gram115 : Tree 12 := .close 12 0x72a5a2957293a29175902190321095a250a2a29192612190
private theorem box5620_13_gram115_checked : box5620_13_gram115.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram114_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram115_run (by decide +kernel)

private def box5620_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram114_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a29192612190a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_13_gram116_run0 : Option (Grid 12) := box5620_13_gram116_run0Rows.map Grid.ofRows
private theorem box5620_13_gram116_run0_eq : (box5620_13_gram114_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a29192612190a295a19395a2a29192619031)) = box5620_13_gram116_run0 := by decide +kernel

private def box5620_13_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram116_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a291))).map Grid.toRows)
private def box5620_13_gram116_run8 : Option (Grid 12) := box5620_13_gram116_run8Rows.map Grid.ofRows
private theorem box5620_13_gram116_run8_eq : (box5620_13_gram116_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a291)) = box5620_13_gram116_run8 := by decide +kernel

private def box5620_13_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram116_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a2))).map Grid.toRows)
private def box5620_13_gram116_run16 : Option (Grid 12) := box5620_13_gram116_run16Rows.map Grid.ofRows
private theorem box5620_13_gram116_run16_eq : (box5620_13_gram116_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a2)) = box5620_13_gram116_run16 := by decide +kernel

private def box5620_13_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram116_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a260729261))).map Grid.toRows)
private def box5620_13_gram116_run24 : Option (Grid 12) := box5620_13_gram116_run24Rows.map Grid.ofRows
private theorem box5620_13_gram116_run24_eq : (box5620_13_gram116_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a5a295906395a250a260729261)) = box5620_13_gram116_run24 := by decide +kernel

private def box5620_13_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram116_run24.bind (run row5620Orientation.signs 6 0x72a5a295729395a275903210))).map Grid.toRows)
private def box5620_13_gram116_run32 : Option (Grid 12) := box5620_13_gram116_run32Rows.map Grid.ofRows
private theorem box5620_13_gram116_run32_eq : (box5620_13_gram116_run24.bind (run row5620Orientation.signs 6 0x72a5a295729395a275903210)) = box5620_13_gram116_run32 := by decide +kernel

private theorem box5620_13_gram116_run : box5620_13_gram114_right.bind (run row5620Orientation.signs 38 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a29192612190a295a19395a2a29192619031) = box5620_13_gram116_run32 :=
  run_from_eq row5620Orientation.signs 8 30 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a29192612190a295a19395a2a29192619031 box5620_13_gram116_run0_eq (run_from_eq row5620Orientation.signs 8 22 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a291 box5620_13_gram116_run8_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a2 box5620_13_gram116_run16_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a295729395a275903210a29772a5a295906395a250a260729261 box5620_13_gram116_run24_eq (box5620_13_gram116_run32_eq))))

def box5620_13_gram116 : Tree 12 := .close 38 0x72a5a295729395a275903210a29772a5a295906395a250a26072926175902130a297329772a5a295729395a250a2326175903210a29595a250a2a29192612190a295a19395a2a29192619031
private theorem box5620_13_gram116_checked : box5620_13_gram116.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram114_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram116_run (by decide +kernel)

def box5620_13_gram114 : Tree 12 := .split 9 0xa29595a2a291a173a063a697a397a0977693 1 9 (37664124189457) box5620_13_gram115 box5620_13_gram116
private theorem box5620_13_gram114_checked : box5620_13_gram114.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram113_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram114_run box5620_13_gram114_left_eq box5620_13_gram114_right_eq box5620_13_gram115_checked box5620_13_gram116_checked

private def box5620_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram113_right.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190a697a397a197a0976097719676939073))).map Grid.toRows)
private def box5620_13_gram117_run0 : Option (Grid 12) := box5620_13_gram117_run0Rows.map Grid.ofRows
private theorem box5620_13_gram117_run0_eq : (box5620_13_gram113_right.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190a697a397a197a0976097719676939073)) = box5620_13_gram117_run0 := by decide +kernel

private def box5620_13_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run0.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190))).map Grid.toRows)
private def box5620_13_gram117_run8 : Option (Grid 12) := box5620_13_gram117_run8Rows.map Grid.ofRows
private theorem box5620_13_gram117_run8_eq : (box5620_13_gram117_run0.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190)) = box5620_13_gram117_run8 := by decide +kernel

private def box5620_13_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run8.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190))).map Grid.toRows)
private def box5620_13_gram117_run16 : Option (Grid 12) := box5620_13_gram117_run16Rows.map Grid.ofRows
private theorem box5620_13_gram117_run16_eq : (box5620_13_gram117_run8.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190)) = box5620_13_gram117_run16 := by decide +kernel

private def box5620_13_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run16.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a291926175907290))).map Grid.toRows)
private def box5620_13_gram117_run24 : Option (Grid 12) := box5620_13_gram117_run24Rows.map Grid.ofRows
private theorem box5620_13_gram117_run24_eq : (box5620_13_gram117_run16.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a291926175907290)) = box5620_13_gram117_run24 := by decide +kernel

private def box5620_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run24.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a297))).map Grid.toRows)
private def box5620_13_gram117_run32 : Option (Grid 12) := box5620_13_gram117_run32Rows.map Grid.ofRows
private theorem box5620_13_gram117_run32_eq : (box5620_13_gram117_run24.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a297)) = box5620_13_gram117_run32 := by decide +kernel

private def box5620_13_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run32.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a295))).map Grid.toRows)
private def box5620_13_gram117_run40 : Option (Grid 12) := box5620_13_gram117_run40Rows.map Grid.ofRows
private theorem box5620_13_gram117_run40_eq : (box5620_13_gram117_run32.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a295)) = box5620_13_gram117_run40 := by decide +kernel

private def box5620_13_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run40.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291))).map Grid.toRows)
private def box5620_13_gram117_run48 : Option (Grid 12) := box5620_13_gram117_run48Rows.map Grid.ofRows
private theorem box5620_13_gram117_run48_eq : (box5620_13_gram117_run40.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291)) = box5620_13_gram117_run48 := by decide +kernel

private def box5620_13_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run48.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a27192607292617590729021303210))).map Grid.toRows)
private def box5620_13_gram117_run56 : Option (Grid 12) := box5620_13_gram117_run56Rows.map Grid.ofRows
private theorem box5620_13_gram117_run56_eq : (box5620_13_gram117_run48.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a295906395a27192607292617590729021303210)) = box5620_13_gram117_run56 := by decide +kernel

private def box5620_13_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run56.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a2959063))).map Grid.toRows)
private def box5620_13_gram117_run64 : Option (Grid 12) := box5620_13_gram117_run64Rows.map Grid.ofRows
private theorem box5620_13_gram117_run64_eq : (box5620_13_gram117_run56.bind (run row5620Orientation.signs 8 0x71327290213032103297927672a5a2959063)) = box5620_13_gram117_run64 := by decide +kernel

private def box5620_13_gram117_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram117_run64.bind (run row5620Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5620_13_gram117_run72 : Option (Grid 12) := box5620_13_gram117_run72Rows.map Grid.ofRows
private theorem box5620_13_gram117_run72_eq : (box5620_13_gram117_run64.bind (run row5620Orientation.signs 1 0x7132)) = box5620_13_gram117_run72 := by decide +kernel

private theorem box5620_13_gram117_run : box5620_13_gram113_right.bind (run row5620Orientation.signs 73 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190a697a397a197a0976097719676939073) = box5620_13_gram117_run72 :=
  run_from_eq row5620Orientation.signs 8 65 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190a697a397a197a0976097719676939073 box5620_13_gram117_run0_eq (run_from_eq row5620Orientation.signs 8 57 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190 box5620_13_gram117_run8_eq (run_from_eq row5620Orientation.signs 8 49 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190 box5620_13_gram117_run16_eq (run_from_eq row5620Orientation.signs 8 41 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a291926175907290 box5620_13_gram117_run24_eq (run_from_eq row5620Orientation.signs 8 33 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a297 box5620_13_gram117_run32_eq (run_from_eq row5620Orientation.signs 8 25 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a295 box5620_13_gram117_run40_eq (run_from_eq row5620Orientation.signs 8 17 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291 box5620_13_gram117_run48_eq (run_from_eq row5620Orientation.signs 8 9 0x71327290213032103297927672a5a295906395a27192607292617590729021303210 box5620_13_gram117_run56_eq (run_from_eq row5620Orientation.signs 8 1 0x71327290213032103297927672a5a2959063 box5620_13_gram117_run64_eq (box5620_13_gram117_run72_eq)))))))))

def box5620_13_gram117 : Tree 12 := .close 73 0x71327290213032103297927672a5a295906395a2719260729261759072902130321032a7a29772a5a29595a250a29072a291926175902130321032a7a29772a5a29595a250a2926175902130321032a7a29772a5a29595a25062a2919261759072902190a29595a265925062a29192612190a295a173a06395a26592a29192612190a697a397a197a0976097719676939073
private theorem box5620_13_gram117_checked : box5620_13_gram117.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram113_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram117_run (by decide +kernel)

def box5620_13_gram113 : Tree 12 := .split 12 0x2190a29595a2a291a1737163a063a397a693769390739063 7 9 (-106991283110624) box5620_13_gram114 box5620_13_gram117
private theorem box5620_13_gram113_checked : box5620_13_gram113.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram112_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram113_run box5620_13_gram113_left_eq box5620_13_gram113_right_eq box5620_13_gram114_checked box5620_13_gram117_checked

private def box5620_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram112_right.bind (run row5620Orientation.signs 8 0x213032103296a295a29395a2659292612130321032969261213032103296a29392612130a3973296))).map Grid.toRows)
private def box5620_13_gram118_run0 : Option (Grid 12) := box5620_13_gram118_run0Rows.map Grid.ofRows
private theorem box5620_13_gram118_run0_eq : (box5620_13_gram112_right.bind (run row5620Orientation.signs 8 0x213032103296a295a29395a2659292612130321032969261213032103296a29392612130a3973296)) = box5620_13_gram118_run0 := by decide +kernel

private def box5620_13_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram118_run0.bind (run row5620Orientation.signs 8 0x213032103296a295a29395a2659292612130321032969261))).map Grid.toRows)
private def box5620_13_gram118_run8 : Option (Grid 12) := box5620_13_gram118_run8Rows.map Grid.ofRows
private theorem box5620_13_gram118_run8_eq : (box5620_13_gram118_run0.bind (run row5620Orientation.signs 8 0x213032103296a295a29395a2659292612130321032969261)) = box5620_13_gram118_run8 := by decide +kernel

private def box5620_13_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram118_run8.bind (run row5620Orientation.signs 4 0x213032103296a295))).map Grid.toRows)
private def box5620_13_gram118_run16 : Option (Grid 12) := box5620_13_gram118_run16Rows.map Grid.ofRows
private theorem box5620_13_gram118_run16_eq : (box5620_13_gram118_run8.bind (run row5620Orientation.signs 4 0x213032103296a295)) = box5620_13_gram118_run16 := by decide +kernel

private theorem box5620_13_gram118_run : box5620_13_gram112_right.bind (run row5620Orientation.signs 20 0x213032103296a295a29395a2659292612130321032969261213032103296a29392612130a3973296) = box5620_13_gram118_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x213032103296a295a29395a2659292612130321032969261213032103296a29392612130a3973296 box5620_13_gram118_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x213032103296a295a29395a2659292612130321032969261 box5620_13_gram118_run8_eq (box5620_13_gram118_run16_eq))

private def box5620_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram118_run16 0 0 7 9 (-106991283110624) false).map Grid.toRows)
private def box5620_13_gram118_left : Option (Grid 12) := box5620_13_gram118_leftRows.map Grid.ofRows
private theorem box5620_13_gram118_left_eq : splitChild? row5620Orientation.signs box5620_13_gram118_run16 0 0 7 9 (-106991283110624) false = box5620_13_gram118_left := by decide +kernel

private def box5620_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram118_run16 0 0 7 9 (-106991283110624) true).map Grid.toRows)
private def box5620_13_gram118_right : Option (Grid 12) := box5620_13_gram118_rightRows.map Grid.ofRows
private theorem box5620_13_gram118_right_eq : splitChild? row5620Orientation.signs box5620_13_gram118_run16 0 0 7 9 (-106991283110624) true = box5620_13_gram118_right := by decide +kernel

private def box5620_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram118_left.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a2957693a29395a250626032926121303210))).map Grid.toRows)
private def box5620_13_gram119_run0 : Option (Grid 12) := box5620_13_gram119_run0Rows.map Grid.ofRows
private theorem box5620_13_gram119_run0_eq : (box5620_13_gram118_left.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a2957693a29395a250626032926121303210)) = box5620_13_gram119_run0 := by decide +kernel

private def box5620_13_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram119_run0.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a295))).map Grid.toRows)
private def box5620_13_gram119_run8 : Option (Grid 12) := box5620_13_gram119_run8Rows.map Grid.ofRows
private theorem box5620_13_gram119_run8_eq : (box5620_13_gram119_run0.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a295)) = box5620_13_gram119_run8 := by decide +kernel

private def box5620_13_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram119_run8.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173))).map Grid.toRows)
private def box5620_13_gram119_run16 : Option (Grid 12) := box5620_13_gram119_run16Rows.map Grid.ofRows
private theorem box5620_13_gram119_run16_eq : (box5620_13_gram119_run8.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173)) = box5620_13_gram119_run16 := by decide +kernel

private def box5620_13_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram119_run16.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293))).map Grid.toRows)
private def box5620_13_gram119_run24 : Option (Grid 12) := box5620_13_gram119_run24Rows.map Grid.ofRows
private theorem box5620_13_gram119_run24_eq : (box5620_13_gram119_run16.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293)) = box5620_13_gram119_run24 := by decide +kernel

private def box5620_13_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram119_run24.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297))).map Grid.toRows)
private def box5620_13_gram119_run32 : Option (Grid 12) := box5620_13_gram119_run32Rows.map Grid.ofRows
private theorem box5620_13_gram119_run32_eq : (box5620_13_gram119_run24.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297)) = box5620_13_gram119_run32 := by decide +kernel

private def box5620_13_gram119_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram119_run32.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293))).map Grid.toRows)
private def box5620_13_gram119_run40 : Option (Grid 12) := box5620_13_gram119_run40Rows.map Grid.ofRows
private theorem box5620_13_gram119_run40_eq : (box5620_13_gram119_run32.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293)) = box5620_13_gram119_run40 := by decide +kernel

private def box5620_13_gram119_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram119_run40.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2))).map Grid.toRows)
private def box5620_13_gram119_run48 : Option (Grid 12) := box5620_13_gram119_run48Rows.map Grid.ofRows
private theorem box5620_13_gram119_run48_eq : (box5620_13_gram119_run40.bind (run row5620Orientation.signs 8 0x9732926121303210329772a5a295729395a2)) = box5620_13_gram119_run48 := by decide +kernel

private def box5620_13_gram119_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram119_run48.bind (run row5620Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5620_13_gram119_run56 : Option (Grid 12) := box5620_13_gram119_run56Rows.map Grid.ofRows
private theorem box5620_13_gram119_run56_eq : (box5620_13_gram119_run48.bind (run row5620Orientation.signs 1 0x9732)) = box5620_13_gram119_run56 := by decide +kernel

private theorem box5620_13_gram119_run : box5620_13_gram118_left.bind (run row5620Orientation.signs 57 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a2957693a29395a250626032926121303210) = box5620_13_gram119_run56 :=
  run_from_eq row5620Orientation.signs 8 49 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a2957693a29395a250626032926121303210 box5620_13_gram119_run0_eq (run_from_eq row5620Orientation.signs 8 41 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a295 box5620_13_gram119_run8_eq (run_from_eq row5620Orientation.signs 8 33 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173 box5620_13_gram119_run16_eq (run_from_eq row5620Orientation.signs 8 25 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293 box5620_13_gram119_run24_eq (run_from_eq row5620Orientation.signs 8 17 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297 box5620_13_gram119_run32_eq (run_from_eq row5620Orientation.signs 8 9 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293 box5620_13_gram119_run40_eq (run_from_eq row5620Orientation.signs 8 1 0x9732926121303210329772a5a295729395a2 box5620_13_gram119_run48_eq (box5620_13_gram119_run56_eq)))))))

def box5620_13_gram119 : Tree 12 := .close 57 0x9732926121303210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032926175902130a297329772a5a29595a2a2917590a2957293906395a2a1326032a2913210a295a173a06395a22130a697a39732967196a2957693a29395a250626032926121303210
private theorem box5620_13_gram119_checked : box5620_13_gram119.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram118_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram119_run (by decide +kernel)

private def box5620_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram118_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a3977196a29576939073906395a250626032))).map Grid.toRows)
private def box5620_13_gram120_run0 : Option (Grid 12) := box5620_13_gram120_run0Rows.map Grid.ofRows
private theorem box5620_13_gram120_run0_eq : (box5620_13_gram118_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a3977196a29576939073906395a250626032)) = box5620_13_gram120_run0 := by decide +kernel

private def box5620_13_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram120_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a397))).map Grid.toRows)
private def box5620_13_gram120_run8 : Option (Grid 12) := box5620_13_gram120_run8Rows.map Grid.ofRows
private theorem box5620_13_gram120_run8_eq : (box5620_13_gram120_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a397)) = box5620_13_gram120_run8 := by decide +kernel

private def box5620_13_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram120_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295))).map Grid.toRows)
private def box5620_13_gram120_run16 : Option (Grid 12) := box5620_13_gram120_run16Rows.map Grid.ofRows
private theorem box5620_13_gram120_run16_eq : (box5620_13_gram120_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295)) = box5620_13_gram120_run16 := by decide +kernel

private def box5620_13_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram120_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a292617590))).map Grid.toRows)
private def box5620_13_gram120_run24 : Option (Grid 12) := box5620_13_gram120_run24Rows.map Grid.ofRows
private theorem box5620_13_gram120_run24_eq : (box5620_13_gram120_run16.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a297329772a5a295729395a250a292617590)) = box5620_13_gram120_run24 := by decide +kernel

private def box5620_13_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram120_run24.bind (run row5620Orientation.signs 7 0x72a5a295729395a275903210a297))).map Grid.toRows)
private def box5620_13_gram120_run32 : Option (Grid 12) := box5620_13_gram120_run32Rows.map Grid.ofRows
private theorem box5620_13_gram120_run32_eq : (box5620_13_gram120_run24.bind (run row5620Orientation.signs 7 0x72a5a295729395a275903210a297)) = box5620_13_gram120_run32 := by decide +kernel

private theorem box5620_13_gram120_run : box5620_13_gram118_right.bind (run row5620Orientation.signs 39 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a3977196a29576939073906395a250626032) = box5620_13_gram120_run32 :=
  run_from_eq row5620Orientation.signs 8 31 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a3977196a29576939073906395a250626032 box5620_13_gram120_run0_eq (run_from_eq row5620Orientation.signs 8 23 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a397 box5620_13_gram120_run8_eq (run_from_eq row5620Orientation.signs 8 15 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295 box5620_13_gram120_run16_eq (run_from_eq row5620Orientation.signs 8 7 0x72a5a295729395a275903210a297329772a5a295729395a250a292617590 box5620_13_gram120_run24_eq (box5620_13_gram120_run32_eq))))

def box5620_13_gram120 : Tree 12 := .close 39 0x72a5a295729395a275903210a297329772a5a295729395a250a2926175902130a297329772a5a29595a27590a295729395a2a291a173a0633210a697a3977196a29576939073906395a250626032
private theorem box5620_13_gram120_checked : box5620_13_gram120.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram118_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram120_run (by decide +kernel)

def box5620_13_gram118 : Tree 12 := .split 20 0x213032103296a295a29395a2659292612130321032969261213032103296a29392612130a3973296 7 9 (-106991283110624) box5620_13_gram119 box5620_13_gram120
private theorem box5620_13_gram118_checked : box5620_13_gram118.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram112_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram118_run box5620_13_gram118_left_eq box5620_13_gram118_right_eq box5620_13_gram119_checked box5620_13_gram120_checked

def box5620_13_gram112 : Tree 12 := .split 0 0x0 3 9 (-149621422520732) box5620_13_gram113 box5620_13_gram118
private theorem box5620_13_gram112_checked : box5620_13_gram112.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram111_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram112_run box5620_13_gram112_left_eq box5620_13_gram112_right_eq box5620_13_gram113_checked box5620_13_gram118_checked

private def box5620_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram111_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_13_gram121_run0 : Option (Grid 12) := box5620_13_gram121_run0Rows.map Grid.ofRows
private theorem box5620_13_gram121_run0_eq : (box5620_13_gram111_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_13_gram121_run0 := by decide +kernel

private theorem box5620_13_gram121_run : box5620_13_gram111_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_13_gram121_run0 :=
  box5620_13_gram121_run0_eq

private def box5620_13_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram121_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram121_left : Option (Grid 12) := box5620_13_gram121_leftRows.map Grid.ofRows
private theorem box5620_13_gram121_left_eq : splitChild? row5620Orientation.signs box5620_13_gram121_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram121_left := by decide +kernel

private def box5620_13_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram121_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram121_right : Option (Grid 12) := box5620_13_gram121_rightRows.map Grid.ofRows
private theorem box5620_13_gram121_right_eq : splitChild? row5620Orientation.signs box5620_13_gram121_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram121_right := by decide +kernel

private def box5620_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram121_left.bind (run row5620Orientation.signs 8 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294428340839173824380438062439182914291409132619031429021908396819471936193609391739063984340919031))).map Grid.toRows)
private def box5620_13_gram122_run0 : Option (Grid 12) := box5620_13_gram122_run0Rows.map Grid.ofRows
private theorem box5620_13_gram122_run0_eq : (box5620_13_gram121_left.bind (run row5620Orientation.signs 8 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294428340839173824380438062439182914291409132619031429021908396819471936193609391739063984340919031)) = box5620_13_gram122_run0 := by decide +kernel

private def box5620_13_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram122_run0.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421946193428382438043806243914291409132619841903121903240813082944283408391738243804380624391829142914091326190314290219083968194))).map Grid.toRows)
private def box5620_13_gram122_run8 : Option (Grid 12) := box5620_13_gram122_run8Rows.map Grid.ofRows
private theorem box5620_13_gram122_run8_eq : (box5620_13_gram122_run0.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421946193428382438043806243914291409132619841903121903240813082944283408391738243804380624391829142914091326190314290219083968194)) = box5620_13_gram122_run8 := by decide +kernel

private def box5620_13_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram122_run8.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194219461934283824380438062439142914091326198419031219032408130829442834083917382438043806243918291))).map Grid.toRows)
private def box5620_13_gram122_run16 : Option (Grid 12) := box5620_13_gram122_run16Rows.map Grid.ofRows
private theorem box5620_13_gram122_run16_eq : (box5620_13_gram122_run8.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194219461934283824380438062439142914091326198419031219032408130829442834083917382438043806243918291)) = box5620_13_gram122_run16 := by decide +kernel

private def box5620_13_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram122_run16.bind (run row5620Orientation.signs 8 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294))).map Grid.toRows)
private def box5620_13_gram122_run24 : Option (Grid 12) := box5620_13_gram122_run24Rows.map Grid.ofRows
private theorem box5620_13_gram122_run24_eq : (box5620_13_gram122_run16.bind (run row5620Orientation.signs 8 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294)) = box5620_13_gram122_run24 := by decide +kernel

private def box5620_13_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram122_run24.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421946193428382438043806243914291))).map Grid.toRows)
private def box5620_13_gram122_run32 : Option (Grid 12) := box5620_13_gram122_run32Rows.map Grid.ofRows
private theorem box5620_13_gram122_run32_eq : (box5620_13_gram122_run24.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421946193428382438043806243914291)) = box5620_13_gram122_run32 := by decide +kernel

private def box5620_13_gram122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram122_run32.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194))).map Grid.toRows)
private def box5620_13_gram122_run40 : Option (Grid 12) := box5620_13_gram122_run40Rows.map Grid.ofRows
private theorem box5620_13_gram122_run40_eq : (box5620_13_gram122_run32.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194)) = box5620_13_gram122_run40 := by decide +kernel

private def box5620_13_gram122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram122_run40.bind (run row5620Orientation.signs 1 0x6281))).map Grid.toRows)
private def box5620_13_gram122_run48 : Option (Grid 12) := box5620_13_gram122_run48Rows.map Grid.ofRows
private theorem box5620_13_gram122_run48_eq : (box5620_13_gram122_run40.bind (run row5620Orientation.signs 1 0x6281)) = box5620_13_gram122_run48 := by decide +kernel

private theorem box5620_13_gram122_run : box5620_13_gram121_left.bind (run row5620Orientation.signs 49 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294428340839173824380438062439182914291409132619031429021908396819471936193609391739063984340919031) = box5620_13_gram122_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294428340839173824380438062439182914291409132619031429021908396819471936193609391739063984340919031 box5620_13_gram122_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x62818261813021303210839632969286819421946193428382438043806243914291409132619841903121903240813082944283408391738243804380624391829142914091326190314290219083968194 box5620_13_gram122_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x628182618130213032108396329692868194219461934283824380438062439142914091326198419031219032408130829442834083917382438043806243918291 box5620_13_gram122_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294 box5620_13_gram122_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x62818261813021303210839632969286819421946193428382438043806243914291 box5620_13_gram122_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x628182618130213032108396329692868194 box5620_13_gram122_run40_eq (box5620_13_gram122_run48_eq))))))

def box5620_13_gram122 : Tree 12 := .close 49 0x6281826181302130321083963296928681942194619342838243804380624391429140913261984190312190324081308294428340839173824380438062439182914291409132619031429021908396819471936193609391739063984340919031
private theorem box5620_13_gram122_checked : box5620_13_gram122.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram121_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram122_run (by decide +kernel)

private def box5620_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram121_right.bind (run row5620Orientation.signs 8 0x8162506260323210829390638031213032102130321021303210429021303296))).map Grid.toRows)
private def box5620_13_gram123_run0 : Option (Grid 12) := box5620_13_gram123_run0Rows.map Grid.ofRows
private theorem box5620_13_gram123_run0_eq : (box5620_13_gram121_right.bind (run row5620Orientation.signs 8 0x8162506260323210829390638031213032102130321021303210429021303296)) = box5620_13_gram123_run0 := by decide +kernel

private def box5620_13_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram123_run0.bind (run row5620Orientation.signs 8 0x81625062603232108293906380312130))).map Grid.toRows)
private def box5620_13_gram123_run8 : Option (Grid 12) := box5620_13_gram123_run8Rows.map Grid.ofRows
private theorem box5620_13_gram123_run8_eq : (box5620_13_gram123_run0.bind (run row5620Orientation.signs 8 0x81625062603232108293906380312130)) = box5620_13_gram123_run8 := by decide +kernel

private theorem box5620_13_gram123_run : box5620_13_gram121_right.bind (run row5620Orientation.signs 16 0x8162506260323210829390638031213032102130321021303210429021303296) = box5620_13_gram123_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x8162506260323210829390638031213032102130321021303210429021303296 box5620_13_gram123_run0_eq (box5620_13_gram123_run8_eq)

private def box5620_13_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram123_run8 0 0 7 9 (-106991283110624) false).map Grid.toRows)
private def box5620_13_gram123_left : Option (Grid 12) := box5620_13_gram123_leftRows.map Grid.ofRows
private theorem box5620_13_gram123_left_eq : splitChild? row5620Orientation.signs box5620_13_gram123_run8 0 0 7 9 (-106991283110624) false = box5620_13_gram123_left := by decide +kernel

private def box5620_13_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram123_run8 0 0 7 9 (-106991283110624) true).map Grid.toRows)
private def box5620_13_gram123_right : Option (Grid 12) := box5620_13_gram123_rightRows.map Grid.ofRows
private theorem box5620_13_gram123_right_eq : splitChild? row5620Orientation.signs box5620_13_gram123_run8 0 0 7 9 (-106991283110624) true = box5620_13_gram123_right := by decide +kernel

private def box5620_13_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram123_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a293a163a697a3977693))).map Grid.toRows)
private def box5620_13_gram124_run0 : Option (Grid 12) := box5620_13_gram124_run0Rows.map Grid.ofRows
private theorem box5620_13_gram124_run0_eq : (box5620_13_gram123_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a293a163a697a3977693)) = box5620_13_gram124_run0 := by decide +kernel

private theorem box5620_13_gram124_run : box5620_13_gram123_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a293a163a697a3977693) = box5620_13_gram124_run0 :=
  box5620_13_gram124_run0_eq

private def box5620_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram124_run0 0 0 1 9 (57627788363715) false).map Grid.toRows)
private def box5620_13_gram124_left : Option (Grid 12) := box5620_13_gram124_leftRows.map Grid.ofRows
private theorem box5620_13_gram124_left_eq : splitChild? row5620Orientation.signs box5620_13_gram124_run0 0 0 1 9 (57627788363715) false = box5620_13_gram124_left := by decide +kernel

private def box5620_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram124_run0 0 0 1 9 (57627788363715) true).map Grid.toRows)
private def box5620_13_gram124_right : Option (Grid 12) := box5620_13_gram124_rightRows.map Grid.ofRows
private theorem box5620_13_gram124_right_eq : splitChild? row5620Orientation.signs box5620_13_gram124_run0 0 0 1 9 (57627788363715) true = box5620_13_gram124_right := by decide +kernel

private def box5620_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram124_left.bind (run row5620Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5620_13_gram125_run0 : Option (Grid 12) := box5620_13_gram125_run0Rows.map Grid.ofRows
private theorem box5620_13_gram125_run0_eq : (box5620_13_gram124_left.bind (run row5620Orientation.signs 1 0x4391)) = box5620_13_gram125_run0 := by decide +kernel

private theorem box5620_13_gram125_run : box5620_13_gram124_left.bind (run row5620Orientation.signs 1 0x4391) = box5620_13_gram125_run0 :=
  box5620_13_gram125_run0_eq

private def box5620_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram125_run0 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram125_left : Option (Grid 12) := box5620_13_gram125_leftRows.map Grid.ofRows
private theorem box5620_13_gram125_left_eq : splitChild? row5620Orientation.signs box5620_13_gram125_run0 0 0 3 9 (-139731661968258) false = box5620_13_gram125_left := by decide +kernel

private def box5620_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram125_run0 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram125_right : Option (Grid 12) := box5620_13_gram125_rightRows.map Grid.ofRows
private theorem box5620_13_gram125_right_eq : splitChild? row5620Orientation.signs box5620_13_gram125_run0 0 0 3 9 (-139731661968258) true = box5620_13_gram125_right := by decide +kernel

private def box5620_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram125_left.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a2918291429140914290219083968194a19390639843439140919031))).map Grid.toRows)
private def box5620_13_gram126_run0 : Option (Grid 12) := box5620_13_gram126_run0Rows.map Grid.ofRows
private theorem box5620_13_gram126_run0_eq : (box5620_13_gram125_left.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a2918291429140914290219083968194a19390639843439140919031)) = box5620_13_gram126_run0 := by decide +kernel

private def box5620_13_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram126_run0.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a29182914291409142902190))).map Grid.toRows)
private def box5620_13_gram126_run8 : Option (Grid 12) := box5620_13_gram126_run8Rows.map Grid.ofRows
private theorem box5620_13_gram126_run8_eq : (box5620_13_gram126_run0.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a29182914291409142902190)) = box5620_13_gram126_run8 := by decide +kernel

private def box5620_13_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram126_run8.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a295829442838043))).map Grid.toRows)
private def box5620_13_gram126_run16 : Option (Grid 12) := box5620_13_gram126_run16Rows.map Grid.ofRows
private theorem box5620_13_gram126_run16_eq : (box5620_13_gram126_run8.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a295829442838043)) = box5620_13_gram126_run16 := by decide +kernel

private def box5620_13_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram126_run16.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a28062))).map Grid.toRows)
private def box5620_13_gram126_run24 : Option (Grid 12) := box5620_13_gram126_run24Rows.map Grid.ofRows
private theorem box5620_13_gram126_run24_eq : (box5620_13_gram126_run16.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a28062)) = box5620_13_gram126_run24 := by decide +kernel

private def box5620_13_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram126_run24.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396))).map Grid.toRows)
private def box5620_13_gram126_run32 : Option (Grid 12) := box5620_13_gram126_run32Rows.map Grid.ofRows
private theorem box5620_13_gram126_run32_eq : (box5620_13_gram126_run24.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032978396)) = box5620_13_gram126_run32 := by decide +kernel

private def box5620_13_gram126_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram126_run32.bind (run row5620Orientation.signs 3 0x834282914291))).map Grid.toRows)
private def box5620_13_gram126_run40 : Option (Grid 12) := box5620_13_gram126_run40Rows.map Grid.ofRows
private theorem box5620_13_gram126_run40_eq : (box5620_13_gram126_run32.bind (run row5620Orientation.signs 3 0x834282914291)) = box5620_13_gram126_run40 := by decide +kernel

private theorem box5620_13_gram126_run : box5620_13_gram125_left.bind (run row5620Orientation.signs 43 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a2918291429140914290219083968194a19390639843439140919031) = box5620_13_gram126_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a2918291429140914290219083968194a19390639843439140919031 box5620_13_gram126_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a29182914291409142902190 box5620_13_gram126_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a295829442838043 box5620_13_gram126_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a28062 box5620_13_gram126_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x83428291429198419241982143218130213032978396 box5620_13_gram126_run32_eq (box5620_13_gram126_run40_eq)))))

def box5620_13_gram126 : Tree 12 := .close 43 0x83428291429198419241982143218130213032978396928672a5a29581947293428395a280629841759081303210a29582944283804395a28062a2918291429140914290219083968194a19390639843439140919031
private theorem box5620_13_gram126_checked : box5620_13_gram126.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram126_run (by decide +kernel)

private def box5620_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram125_right.bind (run row5620Orientation.signs 8 0x31203284428382434291432121303210329772a5a295a29372934283824342919261759042902130a397839632966193906398329031))).map Grid.toRows)
private def box5620_13_gram127_run0 : Option (Grid 12) := box5620_13_gram127_run0Rows.map Grid.ofRows
private theorem box5620_13_gram127_run0_eq : (box5620_13_gram125_right.bind (run row5620Orientation.signs 8 0x31203284428382434291432121303210329772a5a295a29372934283824342919261759042902130a397839632966193906398329031)) = box5620_13_gram127_run0 := by decide +kernel

private def box5620_13_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram127_run0.bind (run row5620Orientation.signs 8 0x31203284428382434291432121303210329772a5a295a2937293428382434291926175904290))).map Grid.toRows)
private def box5620_13_gram127_run8 : Option (Grid 12) := box5620_13_gram127_run8Rows.map Grid.ofRows
private theorem box5620_13_gram127_run8_eq : (box5620_13_gram127_run0.bind (run row5620Orientation.signs 8 0x31203284428382434291432121303210329772a5a295a2937293428382434291926175904290)) = box5620_13_gram127_run8 := by decide +kernel

private def box5620_13_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram127_run8.bind (run row5620Orientation.signs 8 0x31203284428382434291432121303210329772a5a295))).map Grid.toRows)
private def box5620_13_gram127_run16 : Option (Grid 12) := box5620_13_gram127_run16Rows.map Grid.ofRows
private theorem box5620_13_gram127_run16_eq : (box5620_13_gram127_run8.bind (run row5620Orientation.signs 8 0x31203284428382434291432121303210329772a5a295)) = box5620_13_gram127_run16 := by decide +kernel

private def box5620_13_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram127_run16.bind (run row5620Orientation.signs 3 0x312032844283))).map Grid.toRows)
private def box5620_13_gram127_run24 : Option (Grid 12) := box5620_13_gram127_run24Rows.map Grid.ofRows
private theorem box5620_13_gram127_run24_eq : (box5620_13_gram127_run16.bind (run row5620Orientation.signs 3 0x312032844283)) = box5620_13_gram127_run24 := by decide +kernel

private theorem box5620_13_gram127_run : box5620_13_gram125_right.bind (run row5620Orientation.signs 27 0x31203284428382434291432121303210329772a5a295a29372934283824342919261759042902130a397839632966193906398329031) = box5620_13_gram127_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x31203284428382434291432121303210329772a5a295a29372934283824342919261759042902130a397839632966193906398329031 box5620_13_gram127_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x31203284428382434291432121303210329772a5a295a2937293428382434291926175904290 box5620_13_gram127_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x31203284428382434291432121303210329772a5a295 box5620_13_gram127_run16_eq (box5620_13_gram127_run24_eq)))

def box5620_13_gram127 : Tree 12 := .close 27 0x31203284428382434291432121303210329772a5a295a29372934283824342919261759042902130a397839632966193906398329031
private theorem box5620_13_gram127_checked : box5620_13_gram127.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram125_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram127_run (by decide +kernel)

def box5620_13_gram125 : Tree 12 := .split 1 0x4391 3 9 (-139731661968258) box5620_13_gram126 box5620_13_gram127
private theorem box5620_13_gram125_checked : box5620_13_gram125.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram125_run box5620_13_gram125_left_eq box5620_13_gram125_right_eq box5620_13_gram126_checked box5620_13_gram127_checked

private def box5620_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram124_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram128_run0 : Option (Grid 12) := box5620_13_gram128_run0Rows.map Grid.ofRows
private theorem box5620_13_gram128_run0_eq : (box5620_13_gram124_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031)) = box5620_13_gram128_run0 := by decide +kernel

private def box5620_13_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram128_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291984181302130839632969286806282919841423081308194))).map Grid.toRows)
private def box5620_13_gram128_run8 : Option (Grid 12) := box5620_13_gram128_run8Rows.map Grid.ofRows
private theorem box5620_13_gram128_run8_eq : (box5620_13_gram128_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291984181302130839632969286806282919841423081308194)) = box5620_13_gram128_run8 := by decide +kernel

private def box5620_13_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram128_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839832829142919841813021308396))).map Grid.toRows)
private def box5620_13_gram128_run16 : Option (Grid 12) := box5620_13_gram128_run16Rows.map Grid.ofRows
private theorem box5620_13_gram128_run16_eq : (box5620_13_gram128_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839832829142919841813021308396)) = box5620_13_gram128_run16 := by decide +kernel

private def box5620_13_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram128_run16.bind (run row5620Orientation.signs 4 0x3120329692862194))).map Grid.toRows)
private def box5620_13_gram128_run24 : Option (Grid 12) := box5620_13_gram128_run24Rows.map Grid.ofRows
private theorem box5620_13_gram128_run24_eq : (box5620_13_gram128_run16.bind (run row5620Orientation.signs 4 0x3120329692862194)) = box5620_13_gram128_run24 := by decide +kernel

private theorem box5620_13_gram128_run : box5620_13_gram124_right.bind (run row5620Orientation.signs 28 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031) = box5620_13_gram128_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031 box5620_13_gram128_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x31203296928621944283983282914291984181302130839632969286806282919841423081308194 box5620_13_gram128_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x312032969286219442839832829142919841813021308396 box5620_13_gram128_run16_eq (box5620_13_gram128_run24_eq)))

def box5620_13_gram128 : Tree 12 := .close 28 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031
private theorem box5620_13_gram128_checked : box5620_13_gram128.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram128_run (by decide +kernel)

def box5620_13_gram124 : Tree 12 := .split 8 0x95a2a29595a2a293a163a697a3977693 1 9 (57627788363715) box5620_13_gram125 box5620_13_gram128
private theorem box5620_13_gram124_checked : box5620_13_gram124.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram123_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram124_run box5620_13_gram124_left_eq box5620_13_gram124_right_eq box5620_13_gram125_checked box5620_13_gram128_checked

private def box5620_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram123_right.bind (run row5620Orientation.signs 5 0xa1737163a39776939073))).map Grid.toRows)
private def box5620_13_gram129_run0 : Option (Grid 12) := box5620_13_gram129_run0Rows.map Grid.ofRows
private theorem box5620_13_gram129_run0_eq : (box5620_13_gram123_right.bind (run row5620Orientation.signs 5 0xa1737163a39776939073)) = box5620_13_gram129_run0 := by decide +kernel

private theorem box5620_13_gram129_run : box5620_13_gram123_right.bind (run row5620Orientation.signs 5 0xa1737163a39776939073) = box5620_13_gram129_run0 :=
  box5620_13_gram129_run0_eq

private def box5620_13_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram129_run0 0 0 1 9 (57627788363715) false).map Grid.toRows)
private def box5620_13_gram129_left : Option (Grid 12) := box5620_13_gram129_leftRows.map Grid.ofRows
private theorem box5620_13_gram129_left_eq : splitChild? row5620Orientation.signs box5620_13_gram129_run0 0 0 1 9 (57627788363715) false = box5620_13_gram129_left := by decide +kernel

private def box5620_13_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram129_run0 0 0 1 9 (57627788363715) true).map Grid.toRows)
private def box5620_13_gram129_right : Option (Grid 12) := box5620_13_gram129_rightRows.map Grid.ofRows
private theorem box5620_13_gram129_right_eq : splitChild? row5620Orientation.signs box5620_13_gram129_run0 0 0 1 9 (57627788363715) true = box5620_13_gram129_right := by decide +kernel

private def box5620_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram129_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a29595a2a29595a2a29595a24391a291))).map Grid.toRows)
private def box5620_13_gram130_run0 : Option (Grid 12) := box5620_13_gram130_run0Rows.map Grid.ofRows
private theorem box5620_13_gram130_run0_eq : (box5620_13_gram129_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a29595a2a29595a2a29595a24391a291)) = box5620_13_gram130_run0 := by decide +kernel

private def box5620_13_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram130_run0.bind (run row5620Orientation.signs 3 0x95a2a29595a2))).map Grid.toRows)
private def box5620_13_gram130_run8 : Option (Grid 12) := box5620_13_gram130_run8Rows.map Grid.ofRows
private theorem box5620_13_gram130_run8_eq : (box5620_13_gram130_run0.bind (run row5620Orientation.signs 3 0x95a2a29595a2)) = box5620_13_gram130_run8 := by decide +kernel

private theorem box5620_13_gram130_run : box5620_13_gram129_left.bind (run row5620Orientation.signs 11 0x95a2a29595a2a29595a2a29595a2a29595a24391a291) = box5620_13_gram130_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x95a2a29595a2a29595a2a29595a2a29595a24391a291 box5620_13_gram130_run0_eq (box5620_13_gram130_run8_eq)

private def box5620_13_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram130_run8 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram130_left : Option (Grid 12) := box5620_13_gram130_leftRows.map Grid.ofRows
private theorem box5620_13_gram130_left_eq : splitChild? row5620Orientation.signs box5620_13_gram130_run8 0 0 3 9 (-139731661968258) false = box5620_13_gram130_left := by decide +kernel

private def box5620_13_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram130_run8 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram130_right : Option (Grid 12) := box5620_13_gram130_rightRows.map Grid.ofRows
private theorem box5620_13_gram130_right_eq : splitChild? row5620Orientation.signs box5620_13_gram130_run8 0 0 3 9 (-139731661968258) true = box5620_13_gram130_right := by decide +kernel

private def box5620_13_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram130_left.bind (run row5620Orientation.signs 8 0x8342429143212130321083963296928682944283429198418130213083963296928680629841813032108294428380438062829142914091429021908396819490639843439140919031))).map Grid.toRows)
private def box5620_13_gram131_run0 : Option (Grid 12) := box5620_13_gram131_run0Rows.map Grid.ofRows
private theorem box5620_13_gram131_run0_eq : (box5620_13_gram130_left.bind (run row5620Orientation.signs 8 0x8342429143212130321083963296928682944283429198418130213083963296928680629841813032108294428380438062829142914091429021908396819490639843439140919031)) = box5620_13_gram131_run0 := by decide +kernel

private def box5620_13_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram131_run0.bind (run row5620Orientation.signs 8 0x83424291432121303210839632969286829442834291984181302130839632969286806298418130321082944283804380628291429140914290))).map Grid.toRows)
private def box5620_13_gram131_run8 : Option (Grid 12) := box5620_13_gram131_run8Rows.map Grid.ofRows
private theorem box5620_13_gram131_run8_eq : (box5620_13_gram131_run0.bind (run row5620Orientation.signs 8 0x83424291432121303210839632969286829442834291984181302130839632969286806298418130321082944283804380628291429140914290)) = box5620_13_gram131_run8 := by decide +kernel

private def box5620_13_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram131_run8.bind (run row5620Orientation.signs 8 0x834242914321213032108396329692868294428342919841813021308396329692868062984181303210))).map Grid.toRows)
private def box5620_13_gram131_run16 : Option (Grid 12) := box5620_13_gram131_run16Rows.map Grid.ofRows
private theorem box5620_13_gram131_run16_eq : (box5620_13_gram131_run8.bind (run row5620Orientation.signs 8 0x834242914321213032108396329692868294428342919841813021308396329692868062984181303210)) = box5620_13_gram131_run16 := by decide +kernel

private def box5620_13_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram131_run16.bind (run row5620Orientation.signs 8 0x8342429143212130321083963296928682944283429198418130))).map Grid.toRows)
private def box5620_13_gram131_run24 : Option (Grid 12) := box5620_13_gram131_run24Rows.map Grid.ofRows
private theorem box5620_13_gram131_run24_eq : (box5620_13_gram131_run16.bind (run row5620Orientation.signs 8 0x8342429143212130321083963296928682944283429198418130)) = box5620_13_gram131_run24 := by decide +kernel

private def box5620_13_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram131_run24.bind (run row5620Orientation.signs 5 0x83424291432121303210))).map Grid.toRows)
private def box5620_13_gram131_run32 : Option (Grid 12) := box5620_13_gram131_run32Rows.map Grid.ofRows
private theorem box5620_13_gram131_run32_eq : (box5620_13_gram131_run24.bind (run row5620Orientation.signs 5 0x83424291432121303210)) = box5620_13_gram131_run32 := by decide +kernel

private theorem box5620_13_gram131_run : box5620_13_gram130_left.bind (run row5620Orientation.signs 37 0x8342429143212130321083963296928682944283429198418130213083963296928680629841813032108294428380438062829142914091429021908396819490639843439140919031) = box5620_13_gram131_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x8342429143212130321083963296928682944283429198418130213083963296928680629841813032108294428380438062829142914091429021908396819490639843439140919031 box5620_13_gram131_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x83424291432121303210839632969286829442834291984181302130839632969286806298418130321082944283804380628291429140914290 box5620_13_gram131_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x834242914321213032108396329692868294428342919841813021308396329692868062984181303210 box5620_13_gram131_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x8342429143212130321083963296928682944283429198418130 box5620_13_gram131_run24_eq (box5620_13_gram131_run32_eq))))

def box5620_13_gram131 : Tree 12 := .close 37 0x8342429143212130321083963296928682944283429198418130213083963296928680629841813032108294428380438062829142914091429021908396819490639843439140919031
private theorem box5620_13_gram131_checked : box5620_13_gram131.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram130_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram131_run (by decide +kernel)

private def box5620_13_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram130_right.bind (run row5620Orientation.signs 8 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130a39783963296a2938293619398329031))).map Grid.toRows)
private def box5620_13_gram132_run0 : Option (Grid 12) := box5620_13_gram132_run0Rows.map Grid.ofRows
private theorem box5620_13_gram132_run0_eq : (box5620_13_gram130_right.bind (run row5620Orientation.signs 8 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130a39783963296a2938293619398329031)) = box5620_13_gram132_run0 := by decide +kernel

private def box5620_13_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram132_run0.bind (run row5620Orientation.signs 8 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130))).map Grid.toRows)
private def box5620_13_gram132_run8 : Option (Grid 12) := box5620_13_gram132_run8Rows.map Grid.ofRows
private theorem box5620_13_gram132_run8_eq : (box5620_13_gram132_run0.bind (run row5620Orientation.signs 8 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130)) = box5620_13_gram132_run8 := by decide +kernel

private def box5620_13_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram132_run8.bind (run row5620Orientation.signs 8 0x3120328442838243429192614321213032103297839672a5a295a29372934283))).map Grid.toRows)
private def box5620_13_gram132_run16 : Option (Grid 12) := box5620_13_gram132_run16Rows.map Grid.ofRows
private theorem box5620_13_gram132_run16_eq : (box5620_13_gram132_run8.bind (run row5620Orientation.signs 8 0x3120328442838243429192614321213032103297839672a5a295a29372934283)) = box5620_13_gram132_run16 := by decide +kernel

private def box5620_13_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram132_run16.bind (run row5620Orientation.signs 8 0x31203284428382434291926143212130))).map Grid.toRows)
private def box5620_13_gram132_run24 : Option (Grid 12) := box5620_13_gram132_run24Rows.map Grid.ofRows
private theorem box5620_13_gram132_run24_eq : (box5620_13_gram132_run16.bind (run row5620Orientation.signs 8 0x31203284428382434291926143212130)) = box5620_13_gram132_run24 := by decide +kernel

private theorem box5620_13_gram132_run : box5620_13_gram130_right.bind (run row5620Orientation.signs 32 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130a39783963296a2938293619398329031) = box5620_13_gram132_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130a39783963296a2938293619398329031 box5620_13_gram132_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130 box5620_13_gram132_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x3120328442838243429192614321213032103297839672a5a295a29372934283 box5620_13_gram132_run16_eq (box5620_13_gram132_run24_eq)))

def box5620_13_gram132 : Tree 12 := .close 32 0x3120328442838243429192614321213032103297839672a5a295a29372934283824395a2983242919261759042902130a39783963296a2938293619398329031
private theorem box5620_13_gram132_checked : box5620_13_gram132.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram130_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram132_run (by decide +kernel)

def box5620_13_gram130 : Tree 12 := .split 11 0x95a2a29595a2a29595a2a29595a2a29595a24391a291 3 9 (-139731661968258) box5620_13_gram131 box5620_13_gram132
private theorem box5620_13_gram130_checked : box5620_13_gram130.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram129_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram130_run box5620_13_gram130_left_eq box5620_13_gram130_right_eq box5620_13_gram131_checked box5620_13_gram132_checked

private def box5620_13_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram129_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram133_run0 : Option (Grid 12) := box5620_13_gram133_run0Rows.map Grid.ofRows
private theorem box5620_13_gram133_run0_eq : (box5620_13_gram129_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031)) = box5620_13_gram133_run0 := by decide +kernel

private def box5620_13_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram133_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291984181302130839632969286806282919841423081308194))).map Grid.toRows)
private def box5620_13_gram133_run8 : Option (Grid 12) := box5620_13_gram133_run8Rows.map Grid.ofRows
private theorem box5620_13_gram133_run8_eq : (box5620_13_gram133_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283983282914291984181302130839632969286806282919841423081308194)) = box5620_13_gram133_run8 := by decide +kernel

private def box5620_13_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram133_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839832829142919841813021308396))).map Grid.toRows)
private def box5620_13_gram133_run16 : Option (Grid 12) := box5620_13_gram133_run16Rows.map Grid.ofRows
private theorem box5620_13_gram133_run16_eq : (box5620_13_gram133_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839832829142919841813021308396)) = box5620_13_gram133_run16 := by decide +kernel

private def box5620_13_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram133_run16.bind (run row5620Orientation.signs 4 0x3120329692862194))).map Grid.toRows)
private def box5620_13_gram133_run24 : Option (Grid 12) := box5620_13_gram133_run24Rows.map Grid.ofRows
private theorem box5620_13_gram133_run24_eq : (box5620_13_gram133_run16.bind (run row5620Orientation.signs 4 0x3120329692862194)) = box5620_13_gram133_run24 := by decide +kernel

private theorem box5620_13_gram133_run : box5620_13_gram129_right.bind (run row5620Orientation.signs 28 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031) = box5620_13_gram133_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031 box5620_13_gram133_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x31203296928621944283983282914291984181302130839632969286806282919841423081308194 box5620_13_gram133_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x312032969286219442839832829142919841813021308396 box5620_13_gram133_run16_eq (box5620_13_gram133_run24_eq)))

def box5620_13_gram133 : Tree 12 := .close 28 0x3120329692862194428398328291429198418130213083963296928680628291984142308130819480438062439182918091409198419031
private theorem box5620_13_gram133_checked : box5620_13_gram133.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram129_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram133_run (by decide +kernel)

def box5620_13_gram129 : Tree 12 := .split 5 0xa1737163a39776939073 1 9 (57627788363715) box5620_13_gram130 box5620_13_gram133
private theorem box5620_13_gram129_checked : box5620_13_gram129.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram123_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram129_run box5620_13_gram129_left_eq box5620_13_gram129_right_eq box5620_13_gram130_checked box5620_13_gram133_checked

def box5620_13_gram123 : Tree 12 := .split 16 0x8162506260323210829390638031213032102130321021303210429021303296 7 9 (-106991283110624) box5620_13_gram124 box5620_13_gram129
private theorem box5620_13_gram123_checked : box5620_13_gram123.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram121_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram123_run box5620_13_gram123_left_eq box5620_13_gram123_right_eq box5620_13_gram124_checked box5620_13_gram129_checked

def box5620_13_gram121 : Tree 12 := .split 3 0x403181944391 3 9 (-149621422520732) box5620_13_gram122 box5620_13_gram123
private theorem box5620_13_gram121_checked : box5620_13_gram121.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram111_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram121_run box5620_13_gram121_left_eq box5620_13_gram121_right_eq box5620_13_gram122_checked box5620_13_gram123_checked

def box5620_13_gram111 : Tree 12 := .split 0 0x0 1 9 (47645956276586) box5620_13_gram112 box5620_13_gram121
theorem box5620_13_gram111_checked : box5620_13_gram111.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram111_run box5620_13_gram111_left_eq box5620_13_gram111_right_eq box5620_13_gram112_checked box5620_13_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

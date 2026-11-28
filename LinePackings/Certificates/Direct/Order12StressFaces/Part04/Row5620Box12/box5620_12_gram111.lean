module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box12.Bounds

/-! # Gram checks for row 5620 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram110_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_12_gram111_run0 : Option (Grid 12) := box5620_12_gram111_run0Rows.map Grid.ofRows
private theorem box5620_12_gram111_run0_eq : (box5620_12_gram110_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_12_gram111_run0 := by decide +kernel

private theorem box5620_12_gram111_run : box5620_12_gram110_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_12_gram111_run0 :=
  box5620_12_gram111_run0_eq

private def box5620_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram111_run0 0 0 1 9 (47069595765130) false).map Grid.toRows)
private def box5620_12_gram111_left : Option (Grid 12) := box5620_12_gram111_leftRows.map Grid.ofRows
private theorem box5620_12_gram111_left_eq : splitChild? row5620Orientation.signs box5620_12_gram111_run0 0 0 1 9 (47069595765130) false = box5620_12_gram111_left := by decide +kernel

private def box5620_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram111_run0 0 0 1 9 (47069595765130) true).map Grid.toRows)
private def box5620_12_gram111_right : Option (Grid 12) := box5620_12_gram111_rightRows.map Grid.ofRows
private theorem box5620_12_gram111_right_eq : splitChild? row5620Orientation.signs box5620_12_gram111_run0 0 0 1 9 (47069595765130) true = box5620_12_gram111_right := by decide +kernel

private theorem box5620_12_gram112_run : box5620_12_gram111_left.bind (run row5620Orientation.signs 0 0x0) = box5620_12_gram111_left :=
  run_from_zero row5620Orientation.signs 0 box5620_12_gram111_left

private def box5620_12_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram111_left 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram112_left : Option (Grid 12) := box5620_12_gram112_leftRows.map Grid.ofRows
private theorem box5620_12_gram112_left_eq : splitChild? row5620Orientation.signs box5620_12_gram111_left 0 0 3 9 (-149302714259704) false = box5620_12_gram112_left := by decide +kernel

private def box5620_12_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram111_left 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram112_right : Option (Grid 12) := box5620_12_gram112_rightRows.map Grid.ofRows
private theorem box5620_12_gram112_right_eq : splitChild? row5620Orientation.signs box5620_12_gram111_left 0 0 3 9 (-149302714259704) true = box5620_12_gram112_right := by decide +kernel

private def box5620_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram112_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a23210a29192612190a295a1737163a06392612190a697a397769390739063))).map Grid.toRows)
private def box5620_12_gram113_run0 : Option (Grid 12) := box5620_12_gram113_run0Rows.map Grid.ofRows
private theorem box5620_12_gram113_run0_eq : (box5620_12_gram112_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a23210a29192612190a295a1737163a06392612190a697a397769390739063)) = box5620_12_gram113_run0 := by decide +kernel

private def box5620_12_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram113_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a23210a29192612190a295a1737163))).map Grid.toRows)
private def box5620_12_gram113_run8 : Option (Grid 12) := box5620_12_gram113_run8Rows.map Grid.ofRows
private theorem box5620_12_gram113_run8_eq : (box5620_12_gram113_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a23210a29192612190a295a1737163)) = box5620_12_gram113_run8 := by decide +kernel

private def box5620_12_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram113_run8.bind (run row5620Orientation.signs 3 0xa29595a2a295))).map Grid.toRows)
private def box5620_12_gram113_run16 : Option (Grid 12) := box5620_12_gram113_run16Rows.map Grid.ofRows
private theorem box5620_12_gram113_run16_eq : (box5620_12_gram113_run8.bind (run row5620Orientation.signs 3 0xa29595a2a295)) = box5620_12_gram113_run16 := by decide +kernel

private theorem box5620_12_gram113_run : box5620_12_gram112_left.bind (run row5620Orientation.signs 19 0xa29595a2a29595a23210a29192612190a295a1737163a06392612190a697a397769390739063) = box5620_12_gram113_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0xa29595a2a29595a23210a29192612190a295a1737163a06392612190a697a397769390739063 box5620_12_gram113_run0_eq (run_from_eq row5620Orientation.signs 8 3 0xa29595a2a29595a23210a29192612190a295a1737163 box5620_12_gram113_run8_eq (box5620_12_gram113_run16_eq))

private def box5620_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram113_run16 0 0 7 9 (-106214206428788) false).map Grid.toRows)
private def box5620_12_gram113_left : Option (Grid 12) := box5620_12_gram113_leftRows.map Grid.ofRows
private theorem box5620_12_gram113_left_eq : splitChild? row5620Orientation.signs box5620_12_gram113_run16 0 0 7 9 (-106214206428788) false = box5620_12_gram113_left := by decide +kernel

private def box5620_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram113_run16 0 0 7 9 (-106214206428788) true).map Grid.toRows)
private def box5620_12_gram113_right : Option (Grid 12) := box5620_12_gram113_rightRows.map Grid.ofRows
private theorem box5620_12_gram113_right_eq : splitChild? row5620Orientation.signs box5620_12_gram113_run16 0 0 7 9 (-106214206428788) true = box5620_12_gram113_right := by decide +kernel

private def box5620_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram113_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a29595a250a2a291a173a063a397a0977293))).map Grid.toRows)
private def box5620_12_gram114_run0 : Option (Grid 12) := box5620_12_gram114_run0Rows.map Grid.ofRows
private theorem box5620_12_gram114_run0_eq : (box5620_12_gram113_left.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a29595a250a2a291a173a063a397a0977293)) = box5620_12_gram114_run0 := by decide +kernel

private def box5620_12_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram114_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a295))).map Grid.toRows)
private def box5620_12_gram114_run8 : Option (Grid 12) := box5620_12_gram114_run8Rows.map Grid.ofRows
private theorem box5620_12_gram114_run8_eq : (box5620_12_gram114_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a295)) = box5620_12_gram114_run8 := by decide +kernel

private def box5620_12_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram114_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a595a250a29072926175902130))).map Grid.toRows)
private def box5620_12_gram114_run16 : Option (Grid 12) := box5620_12_gram114_run16Rows.map Grid.ofRows
private theorem box5620_12_gram114_run16_eq : (box5620_12_gram114_run8.bind (run row5620Orientation.signs 8 0x72a5a295729395a275903210a29772a595a250a29072926175902130)) = box5620_12_gram114_run16 := by decide +kernel

private def box5620_12_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram114_run16.bind (run row5620Orientation.signs 6 0x72a5a295729395a275903210))).map Grid.toRows)
private def box5620_12_gram114_run24 : Option (Grid 12) := box5620_12_gram114_run24Rows.map Grid.ofRows
private theorem box5620_12_gram114_run24_eq : (box5620_12_gram114_run16.bind (run row5620Orientation.signs 6 0x72a5a295729395a275903210)) = box5620_12_gram114_run24 := by decide +kernel

private theorem box5620_12_gram114_run : box5620_12_gram113_left.bind (run row5620Orientation.signs 30 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a29595a250a2a291a173a063a397a0977293) = box5620_12_gram114_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a29595a250a2a291a173a063a397a0977293 box5620_12_gram114_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a295 box5620_12_gram114_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a295729395a275903210a29772a595a250a29072926175902130 box5620_12_gram114_run16_eq (box5620_12_gram114_run24_eq)))

def box5620_12_gram114 : Tree 12 := .close 30 0x72a5a295729395a275903210a29772a595a250a2907292617590213032a7a29772a5a29595a250a27590a29595a250a2a291a173a063a397a0977293
private theorem box5620_12_gram114_checked : box5620_12_gram114.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram113_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram114_run (by decide +kernel)

private def box5620_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram113_right.bind (run row5620Orientation.signs 8 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190a697a397a197a0976097719676939073))).map Grid.toRows)
private def box5620_12_gram115_run0 : Option (Grid 12) := box5620_12_gram115_run0Rows.map Grid.ofRows
private theorem box5620_12_gram115_run0_eq : (box5620_12_gram113_right.bind (run row5620Orientation.signs 8 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190a697a397a197a0976097719676939073)) = box5620_12_gram115_run0 := by decide +kernel

private def box5620_12_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram115_run0.bind (run row5620Orientation.signs 8 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190))).map Grid.toRows)
private def box5620_12_gram115_run8 : Option (Grid 12) := box5620_12_gram115_run8Rows.map Grid.ofRows
private theorem box5620_12_gram115_run8_eq : (box5620_12_gram115_run0.bind (run row5620Orientation.signs 8 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190)) = box5620_12_gram115_run8 := by decide +kernel

private def box5620_12_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram115_run8.bind (run row5620Orientation.signs 8 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a29192617590))).map Grid.toRows)
private def box5620_12_gram115_run16 : Option (Grid 12) := box5620_12_gram115_run16Rows.map Grid.ofRows
private theorem box5620_12_gram115_run16_eq : (box5620_12_gram115_run8.bind (run row5620Orientation.signs 8 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a29192617590)) = box5620_12_gram115_run16 := by decide +kernel

private def box5620_12_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram115_run16.bind (run row5620Orientation.signs 8 0x9720927672a5a295a291926175902130))).map Grid.toRows)
private def box5620_12_gram115_run24 : Option (Grid 12) := box5620_12_gram115_run24Rows.map Grid.ofRows
private theorem box5620_12_gram115_run24_eq : (box5620_12_gram115_run16.bind (run row5620Orientation.signs 8 0x9720927672a5a295a291926175902130)) = box5620_12_gram115_run24 := by decide +kernel

private theorem box5620_12_gram115_run : box5620_12_gram113_right.bind (run row5620Orientation.signs 32 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190a697a397a197a0976097719676939073) = box5620_12_gram115_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190a697a397a197a0976097719676939073 box5620_12_gram115_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190 box5620_12_gram115_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a29192617590 box5620_12_gram115_run16_eq (box5620_12_gram115_run24_eq)))

def box5620_12_gram115 : Tree 12 := .close 32 0x9720927672a5a295a29192617590213032a7a29772a595a250a2a291926175907290a295a173a06395a25062a2912190a697a397a197a0976097719676939073
private theorem box5620_12_gram115_checked : box5620_12_gram115.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram113_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram115_run (by decide +kernel)

def box5620_12_gram113 : Tree 12 := .split 19 0xa29595a2a29595a23210a29192612190a295a1737163a06392612190a697a397769390739063 7 9 (-106214206428788) box5620_12_gram114 box5620_12_gram115
private theorem box5620_12_gram113_checked : box5620_12_gram113.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram112_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram113_run box5620_12_gram113_left_eq box5620_12_gram113_right_eq box5620_12_gram114_checked box5620_12_gram115_checked

private def box5620_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram112_right.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173926190312130a3973296719676939063))).map Grid.toRows)
private def box5620_12_gram116_run0 : Option (Grid 12) := box5620_12_gram116_run0Rows.map Grid.ofRows
private theorem box5620_12_gram116_run0_eq : (box5620_12_gram112_right.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173926190312130a3973296719676939063)) = box5620_12_gram116_run0 := by decide +kernel

private def box5620_12_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run0.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173))).map Grid.toRows)
private def box5620_12_gram116_run8 : Option (Grid 12) := box5620_12_gram116_run8Rows.map Grid.ofRows
private theorem box5620_12_gram116_run8_eq : (box5620_12_gram116_run0.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173)) = box5620_12_gram116_run8 := by decide +kernel

private def box5620_12_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run8.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a2))).map Grid.toRows)
private def box5620_12_gram116_run16 : Option (Grid 12) := box5620_12_gram116_run16Rows.map Grid.ofRows
private theorem box5620_12_gram116_run16_eq : (box5620_12_gram116_run8.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a2)) = box5620_12_gram116_run16 := by decide +kernel

private def box5620_12_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run16.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a265925062))).map Grid.toRows)
private def box5620_12_gram116_run24 : Option (Grid 12) := box5620_12_gram116_run24Rows.map Grid.ofRows
private theorem box5620_12_gram116_run24_eq : (box5620_12_gram116_run16.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a265925062)) = box5620_12_gram116_run24 := by decide +kernel

private def box5620_12_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run24.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032))).map Grid.toRows)
private def box5620_12_gram116_run32 : Option (Grid 12) := box5620_12_gram116_run32Rows.map Grid.ofRows
private theorem box5620_12_gram116_run32_eq : (box5620_12_gram116_run24.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032)) = box5620_12_gram116_run32 := by decide +kernel

private def box5620_12_gram116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run32.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297))).map Grid.toRows)
private def box5620_12_gram116_run40 : Option (Grid 12) := box5620_12_gram116_run40Rows.map Grid.ofRows
private theorem box5620_12_gram116_run40_eq : (box5620_12_gram116_run32.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297)) = box5620_12_gram116_run40 := by decide +kernel

private def box5620_12_gram116_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run40.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5))).map Grid.toRows)
private def box5620_12_gram116_run48 : Option (Grid 12) := box5620_12_gram116_run48Rows.map Grid.ofRows
private theorem box5620_12_gram116_run48_eq : (box5620_12_gram116_run40.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5)) = box5620_12_gram116_run48 := by decide +kernel

private def box5620_12_gram116_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run48.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a29572939063))).map Grid.toRows)
private def box5620_12_gram116_run56 : Option (Grid 12) := box5620_12_gram116_run56Rows.map Grid.ofRows
private theorem box5620_12_gram116_run56_eq : (box5620_12_gram116_run48.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a29261759021303210a297329772a5a29572939063)) = box5620_12_gram116_run56 := by decide +kernel

private def box5620_12_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run56.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a292617590))).map Grid.toRows)
private def box5620_12_gram116_run64 : Option (Grid 12) := box5620_12_gram116_run64Rows.map Grid.ofRows
private theorem box5620_12_gram116_run64_eq : (box5620_12_gram116_run56.bind (run row5620Orientation.signs 8 0x97323210329772a5a295729395a292617590)) = box5620_12_gram116_run64 := by decide +kernel

private def box5620_12_gram116_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram116_run64.bind (run row5620Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5620_12_gram116_run72 : Option (Grid 12) := box5620_12_gram116_run72Rows.map Grid.ofRows
private theorem box5620_12_gram116_run72_eq : (box5620_12_gram116_run64.bind (run row5620Orientation.signs 1 0x9732)) = box5620_12_gram116_run72 := by decide +kernel

private theorem box5620_12_gram116_run : box5620_12_gram112_right.bind (run row5620Orientation.signs 73 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173926190312130a3973296719676939063) = box5620_12_gram116_run72 :=
  run_from_eq row5620Orientation.signs 8 65 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173926190312130a3973296719676939063 box5620_12_gram116_run0_eq (run_from_eq row5620Orientation.signs 8 57 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173 box5620_12_gram116_run8_eq (run_from_eq row5620Orientation.signs 8 49 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a2 box5620_12_gram116_run16_eq (run_from_eq row5620Orientation.signs 8 41 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a265925062 box5620_12_gram116_run24_eq (run_from_eq row5620Orientation.signs 8 33 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032 box5620_12_gram116_run32_eq (run_from_eq row5620Orientation.signs 8 25 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297 box5620_12_gram116_run40_eq (run_from_eq row5620Orientation.signs 8 17 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5 box5620_12_gram116_run48_eq (run_from_eq row5620Orientation.signs 8 9 0x97323210329772a5a295729395a29261759021303210a297329772a5a29572939063 box5620_12_gram116_run56_eq (run_from_eq row5620Orientation.signs 8 1 0x97323210329772a5a295729395a292617590 box5620_12_gram116_run64_eq (box5620_12_gram116_run72_eq)))))))))

def box5620_12_gram116 : Tree 12 := .close 73 0x97323210329772a5a295729395a29261759021303210a297329772a5a2957293906395a26032759021303210a297329772a5a295729395a29261759021303210a297329672a5a2957293906395a250626032759021303210a295906395a2659250626032a2919261213032103296a29595a26592a2919261213032103296a295a173926190312130a3973296719676939063
private theorem box5620_12_gram116_checked : box5620_12_gram116.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram112_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram116_run (by decide +kernel)

def box5620_12_gram112 : Tree 12 := .split 0 0x0 3 9 (-149302714259704) box5620_12_gram113 box5620_12_gram116
private theorem box5620_12_gram112_checked : box5620_12_gram112.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram111_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram112_run box5620_12_gram112_left_eq box5620_12_gram112_right_eq box5620_12_gram113_checked box5620_12_gram116_checked

private def box5620_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram111_right.bind (run row5620Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5620_12_gram117_run0 : Option (Grid 12) := box5620_12_gram117_run0Rows.map Grid.ofRows
private theorem box5620_12_gram117_run0_eq : (box5620_12_gram111_right.bind (run row5620Orientation.signs 2 0x40314391)) = box5620_12_gram117_run0 := by decide +kernel

private theorem box5620_12_gram117_run : box5620_12_gram111_right.bind (run row5620Orientation.signs 2 0x40314391) = box5620_12_gram117_run0 :=
  box5620_12_gram117_run0_eq

private def box5620_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram117_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram117_left : Option (Grid 12) := box5620_12_gram117_leftRows.map Grid.ofRows
private theorem box5620_12_gram117_left_eq : splitChild? row5620Orientation.signs box5620_12_gram117_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram117_left := by decide +kernel

private def box5620_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram117_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram117_right : Option (Grid 12) := box5620_12_gram117_rightRows.map Grid.ofRows
private theorem box5620_12_gram117_right_eq : splitChild? row5620Orientation.signs box5620_12_gram117_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram117_right := by decide +kernel

private def box5620_12_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram117_left.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062439182914291409190314290219083968194a193609391739063984340919031))).map Grid.toRows)
private def box5620_12_gram118_run0 : Option (Grid 12) := box5620_12_gram118_run0Rows.map Grid.ofRows
private theorem box5620_12_gram118_run0_eq : (box5620_12_gram117_left.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062439182914291409190314290219083968194a193609391739063984340919031)) = box5620_12_gram118_run0 := by decide +kernel

private def box5620_12_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram118_run0.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a295819421948793428380623261984121903240813082944283408380438062506243918291429140919031429021908396))).map Grid.toRows)
private def box5620_12_gram118_run8 : Option (Grid 12) := box5620_12_gram118_run8Rows.map Grid.ofRows
private theorem box5620_12_gram118_run8_eq : (box5620_12_gram118_run0.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a295819421948793428380623261984121903240813082944283408380438062506243918291429140919031429021908396)) = box5620_12_gram118_run8 := by decide +kernel

private def box5620_12_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram118_run8.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062))).map Grid.toRows)
private def box5620_12_gram118_run16 : Option (Grid 12) := box5620_12_gram118_run16Rows.map Grid.ofRows
private theorem box5620_12_gram118_run16_eq : (box5620_12_gram118_run8.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062)) = box5620_12_gram118_run16 := by decide +kernel

private def box5620_12_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram118_run16.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a29581942194879342838062326198412190))).map Grid.toRows)
private def box5620_12_gram118_run24 : Option (Grid 12) := box5620_12_gram118_run24Rows.map Grid.ofRows
private theorem box5620_12_gram118_run24_eq : (box5620_12_gram118_run16.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a29581942194879342838062326198412190)) = box5620_12_gram118_run24 := by decide +kernel

private def box5620_12_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram118_run24.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a295))).map Grid.toRows)
private def box5620_12_gram118_run32 : Option (Grid 12) := box5620_12_gram118_run32Rows.map Grid.ofRows
private theorem box5620_12_gram118_run32_eq : (box5620_12_gram118_run24.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a295)) = box5620_12_gram118_run32 := by decide +kernel

private def box5620_12_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram118_run32.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320))).map Grid.toRows)
private def box5620_12_gram118_run40 : Option (Grid 12) := box5620_12_gram118_run40Rows.map Grid.ofRows
private theorem box5620_12_gram118_run40_eq : (box5620_12_gram118_run32.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a2918291928198417290813021305320)) = box5620_12_gram118_run40 := by decide +kernel

private def box5620_12_gram118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram118_run40.bind (run row5620Orientation.signs 6 0x72a5a295759395a253828562))).map Grid.toRows)
private def box5620_12_gram118_run48 : Option (Grid 12) := box5620_12_gram118_run48Rows.map Grid.ofRows
private theorem box5620_12_gram118_run48_eq : (box5620_12_gram118_run40.bind (run row5620Orientation.signs 6 0x72a5a295759395a253828562)) = box5620_12_gram118_run48 := by decide +kernel

private theorem box5620_12_gram118_run : box5620_12_gram117_left.bind (run row5620Orientation.signs 54 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062439182914291409190314290219083968194a193609391739063984340919031) = box5620_12_gram118_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062439182914291409190314290219083968194a193609391739063984340919031 box5620_12_gram118_run0_eq (run_from_eq row5620Orientation.signs 8 38 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a295819421948793428380623261984121903240813082944283408380438062506243918291429140919031429021908396 box5620_12_gram118_run8_eq (run_from_eq row5620Orientation.signs 8 30 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062 box5620_12_gram118_run16_eq (run_from_eq row5620Orientation.signs 8 22 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a29581942194879342838062326198412190 box5620_12_gram118_run24_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a295 box5620_12_gram118_run32_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a295759395a253828562a2918291928198417290813021305320 box5620_12_gram118_run40_eq (box5620_12_gram118_run48_eq))))))

def box5620_12_gram118 : Tree 12 := .close 54 0x72a5a295759395a253828562a2918291928198417290813021305320321053b7b3878796839632969286a2958194219487934283806232619841219032408130829442834083804380625062439182914291409190314290219083968194a193609391739063984340919031
private theorem box5620_12_gram118_checked : box5620_12_gram118.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram117_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram118_run (by decide +kernel)

private def box5620_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram117_right.bind (run row5620Orientation.signs 8 0x5062603280313210839681949063816221303210829321303210429021303296))).map Grid.toRows)
private def box5620_12_gram119_run0 : Option (Grid 12) := box5620_12_gram119_run0Rows.map Grid.ofRows
private theorem box5620_12_gram119_run0_eq : (box5620_12_gram117_right.bind (run row5620Orientation.signs 8 0x5062603280313210839681949063816221303210829321303210429021303296)) = box5620_12_gram119_run0 := by decide +kernel

private def box5620_12_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram119_run0.bind (run row5620Orientation.signs 8 0x50626032803132108396819490638162))).map Grid.toRows)
private def box5620_12_gram119_run8 : Option (Grid 12) := box5620_12_gram119_run8Rows.map Grid.ofRows
private theorem box5620_12_gram119_run8_eq : (box5620_12_gram119_run0.bind (run row5620Orientation.signs 8 0x50626032803132108396819490638162)) = box5620_12_gram119_run8 := by decide +kernel

private theorem box5620_12_gram119_run : box5620_12_gram117_right.bind (run row5620Orientation.signs 16 0x5062603280313210839681949063816221303210829321303210429021303296) = box5620_12_gram119_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x5062603280313210839681949063816221303210829321303210429021303296 box5620_12_gram119_run0_eq (box5620_12_gram119_run8_eq)

private def box5620_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram119_run8 0 0 7 9 (-106214206428788) false).map Grid.toRows)
private def box5620_12_gram119_left : Option (Grid 12) := box5620_12_gram119_leftRows.map Grid.ofRows
private theorem box5620_12_gram119_left_eq : splitChild? row5620Orientation.signs box5620_12_gram119_run8 0 0 7 9 (-106214206428788) false = box5620_12_gram119_left := by decide +kernel

private def box5620_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram119_run8 0 0 7 9 (-106214206428788) true).map Grid.toRows)
private def box5620_12_gram119_right : Option (Grid 12) := box5620_12_gram119_rightRows.map Grid.ofRows
private theorem box5620_12_gram119_right_eq : splitChild? row5620Orientation.signs box5620_12_gram119_run8 0 0 7 9 (-106214206428788) true = box5620_12_gram119_right := by decide +kernel

private def box5620_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram119_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a295a293a163a697a3977693))).map Grid.toRows)
private def box5620_12_gram120_run0 : Option (Grid 12) := box5620_12_gram120_run0Rows.map Grid.ofRows
private theorem box5620_12_gram120_run0_eq : (box5620_12_gram119_left.bind (run row5620Orientation.signs 8 0x95a2a29595a2a295a293a163a697a3977693)) = box5620_12_gram120_run0 := by decide +kernel

private def box5620_12_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram120_run0.bind (run row5620Orientation.signs 1 0x95a2))).map Grid.toRows)
private def box5620_12_gram120_run8 : Option (Grid 12) := box5620_12_gram120_run8Rows.map Grid.ofRows
private theorem box5620_12_gram120_run8_eq : (box5620_12_gram120_run0.bind (run row5620Orientation.signs 1 0x95a2)) = box5620_12_gram120_run8 := by decide +kernel

private theorem box5620_12_gram120_run : box5620_12_gram119_left.bind (run row5620Orientation.signs 9 0x95a2a29595a2a295a293a163a697a3977693) = box5620_12_gram120_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x95a2a29595a2a295a293a163a697a3977693 box5620_12_gram120_run0_eq (box5620_12_gram120_run8_eq)

private def box5620_12_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram120_run8 0 0 1 9 (57310312905466) false).map Grid.toRows)
private def box5620_12_gram120_left : Option (Grid 12) := box5620_12_gram120_leftRows.map Grid.ofRows
private theorem box5620_12_gram120_left_eq : splitChild? row5620Orientation.signs box5620_12_gram120_run8 0 0 1 9 (57310312905466) false = box5620_12_gram120_left := by decide +kernel

private def box5620_12_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram120_run8 0 0 1 9 (57310312905466) true).map Grid.toRows)
private def box5620_12_gram120_right : Option (Grid 12) := box5620_12_gram120_rightRows.map Grid.ofRows
private theorem box5620_12_gram120_right_eq : splitChild? row5620Orientation.signs box5620_12_gram120_run8 0 0 1 9 (57310312905466) true = box5620_12_gram120_right := by decide +kernel

private def box5620_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram120_left.bind (run row5620Orientation.signs 3 0x806243918291))).map Grid.toRows)
private def box5620_12_gram121_run0 : Option (Grid 12) := box5620_12_gram121_run0Rows.map Grid.ofRows
private theorem box5620_12_gram121_run0_eq : (box5620_12_gram120_left.bind (run row5620Orientation.signs 3 0x806243918291)) = box5620_12_gram121_run0 := by decide +kernel

private theorem box5620_12_gram121_run : box5620_12_gram120_left.bind (run row5620Orientation.signs 3 0x806243918291) = box5620_12_gram121_run0 :=
  box5620_12_gram121_run0_eq

private def box5620_12_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram121_run0 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram121_left : Option (Grid 12) := box5620_12_gram121_leftRows.map Grid.ofRows
private theorem box5620_12_gram121_left_eq : splitChild? row5620Orientation.signs box5620_12_gram121_run0 0 0 3 9 (-139421408314881) false = box5620_12_gram121_left := by decide +kernel

private def box5620_12_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram121_run0 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram121_right : Option (Grid 12) := box5620_12_gram121_rightRows.map Grid.ofRows
private theorem box5620_12_gram121_right_eq : splitChild? row5620Orientation.signs box5620_12_gram121_run0 0 0 3 9 (-139421408314881) true = box5620_12_gram121_right := by decide +kernel

private def box5620_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram121_left.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291984175904290219081308396819476937293a193906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram122_run0 : Option (Grid 12) := box5620_12_gram122_run0Rows.map Grid.ofRows
private theorem box5620_12_gram122_run0_eq : (box5620_12_gram121_left.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291984175904290219081308396819476937293a193906398438043439140919031)) = box5620_12_gram122_run0 := by decide +kernel

private def box5620_12_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram122_run0.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a2918291429198417590429021908130839681947693))).map Grid.toRows)
private def box5620_12_gram122_run8 : Option (Grid 12) := box5620_12_gram122_run8Rows.map Grid.ofRows
private theorem box5620_12_gram122_run8_eq : (box5620_12_gram122_run0.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a2918291429198417590429021908130839681947693)) = box5620_12_gram122_run8 := by decide +kernel

private def box5620_12_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram122_run8.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291))).map Grid.toRows)
private def box5620_12_gram122_run16 : Option (Grid 12) := box5620_12_gram122_run16Rows.map Grid.ofRows
private theorem box5620_12_gram122_run16_eq : (box5620_12_gram122_run8.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291)) = box5620_12_gram122_run16 := by decide +kernel

private def box5620_12_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram122_run16.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5))).map Grid.toRows)
private def box5620_12_gram122_run24 : Option (Grid 12) := box5620_12_gram122_run24Rows.map Grid.ofRows
private theorem box5620_12_gram122_run24_eq : (box5620_12_gram122_run16.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5)) = box5620_12_gram122_run24 := by decide +kernel

private def box5620_12_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram122_run24.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590))).map Grid.toRows)
private def box5620_12_gram122_run32 : Option (Grid 12) := box5620_12_gram122_run32Rows.map Grid.ofRows
private theorem box5620_12_gram122_run32_eq : (box5620_12_gram122_run24.bind (run row5620Orientation.signs 8 0x97323281924181302130321032978396927672a58294819472934283806298417590)) = box5620_12_gram122_run32 := by decide +kernel

private def box5620_12_gram122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram122_run32.bind (run row5620Orientation.signs 8 0x973232819241813021303210329783969276))).map Grid.toRows)
private def box5620_12_gram122_run40 : Option (Grid 12) := box5620_12_gram122_run40Rows.map Grid.ofRows
private theorem box5620_12_gram122_run40_eq : (box5620_12_gram122_run32.bind (run row5620Orientation.signs 8 0x973232819241813021303210329783969276)) = box5620_12_gram122_run40 := by decide +kernel

private def box5620_12_gram122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram122_run40.bind (run row5620Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5620_12_gram122_run48 : Option (Grid 12) := box5620_12_gram122_run48Rows.map Grid.ofRows
private theorem box5620_12_gram122_run48_eq : (box5620_12_gram122_run40.bind (run row5620Orientation.signs 1 0x9732)) = box5620_12_gram122_run48 := by decide +kernel

private theorem box5620_12_gram122_run : box5620_12_gram121_left.bind (run row5620Orientation.signs 49 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291984175904290219081308396819476937293a193906398438043439140919031) = box5620_12_gram122_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291984175904290219081308396819476937293a193906398438043439140919031 box5620_12_gram122_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a2918291429198417590429021908130839681947693 box5620_12_gram122_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291 box5620_12_gram122_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5 box5620_12_gram122_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x97323281924181302130321032978396927672a58294819472934283806298417590 box5620_12_gram122_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x973232819241813021303210329783969276 box5620_12_gram122_run40_eq (box5620_12_gram122_run48_eq))))))

def box5620_12_gram122 : Tree 12 := .close 49 0x97323281924181302130321032978396927672a58294819472934283806298417590813021303210a29732978396928672a5a2958294819495a28062a29182914291984175904290219081308396819476937293a193906398438043439140919031
private theorem box5620_12_gram122_checked : box5620_12_gram122.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram121_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram122_run (by decide +kernel)

private def box5620_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram121_right.bind (run row5620Orientation.signs 8 0x834242919241432121303210329772a5a2958294a29372934283824342919261759042902130a397839632966193906398329031))).map Grid.toRows)
private def box5620_12_gram123_run0 : Option (Grid 12) := box5620_12_gram123_run0Rows.map Grid.ofRows
private theorem box5620_12_gram123_run0_eq : (box5620_12_gram121_right.bind (run row5620Orientation.signs 8 0x834242919241432121303210329772a5a2958294a29372934283824342919261759042902130a397839632966193906398329031)) = box5620_12_gram123_run0 := by decide +kernel

private def box5620_12_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram123_run0.bind (run row5620Orientation.signs 8 0x834242919241432121303210329772a5a2958294a2937293428382434291926175904290))).map Grid.toRows)
private def box5620_12_gram123_run8 : Option (Grid 12) := box5620_12_gram123_run8Rows.map Grid.ofRows
private theorem box5620_12_gram123_run8_eq : (box5620_12_gram123_run0.bind (run row5620Orientation.signs 8 0x834242919241432121303210329772a5a2958294a2937293428382434291926175904290)) = box5620_12_gram123_run8 := by decide +kernel

private def box5620_12_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram123_run8.bind (run row5620Orientation.signs 8 0x834242919241432121303210329772a5a2958294))).map Grid.toRows)
private def box5620_12_gram123_run16 : Option (Grid 12) := box5620_12_gram123_run16Rows.map Grid.ofRows
private theorem box5620_12_gram123_run16_eq : (box5620_12_gram123_run8.bind (run row5620Orientation.signs 8 0x834242919241432121303210329772a5a2958294)) = box5620_12_gram123_run16 := by decide +kernel

private def box5620_12_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram123_run16.bind (run row5620Orientation.signs 2 0x83424291))).map Grid.toRows)
private def box5620_12_gram123_run24 : Option (Grid 12) := box5620_12_gram123_run24Rows.map Grid.ofRows
private theorem box5620_12_gram123_run24_eq : (box5620_12_gram123_run16.bind (run row5620Orientation.signs 2 0x83424291)) = box5620_12_gram123_run24 := by decide +kernel

private theorem box5620_12_gram123_run : box5620_12_gram121_right.bind (run row5620Orientation.signs 26 0x834242919241432121303210329772a5a2958294a29372934283824342919261759042902130a397839632966193906398329031) = box5620_12_gram123_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x834242919241432121303210329772a5a2958294a29372934283824342919261759042902130a397839632966193906398329031 box5620_12_gram123_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x834242919241432121303210329772a5a2958294a2937293428382434291926175904290 box5620_12_gram123_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x834242919241432121303210329772a5a2958294 box5620_12_gram123_run16_eq (box5620_12_gram123_run24_eq)))

def box5620_12_gram123 : Tree 12 := .close 26 0x834242919241432121303210329772a5a2958294a29372934283824342919261759042902130a397839632966193906398329031
private theorem box5620_12_gram123_checked : box5620_12_gram123.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram121_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram123_run (by decide +kernel)

def box5620_12_gram121 : Tree 12 := .split 3 0x806243918291 3 9 (-139421408314881) box5620_12_gram122 box5620_12_gram123
private theorem box5620_12_gram121_checked : box5620_12_gram121.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram120_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram121_run box5620_12_gram121_left_eq box5620_12_gram121_right_eq box5620_12_gram122_checked box5620_12_gram123_checked

private def box5620_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram120_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram124_run0 : Option (Grid 12) := box5620_12_gram124_run0Rows.map Grid.ofRows
private theorem box5620_12_gram124_run0_eq : (box5620_12_gram120_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031)) = box5620_12_gram124_run0 := by decide +kernel

private def box5620_12_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram124_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043))).map Grid.toRows)
private def box5620_12_gram124_run8 : Option (Grid 12) := box5620_12_gram124_run8Rows.map Grid.ofRows
private theorem box5620_12_gram124_run8_eq : (box5620_12_gram124_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043)) = box5620_12_gram124_run8 := by decide +kernel

private def box5620_12_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram124_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031))).map Grid.toRows)
private def box5620_12_gram124_run16 : Option (Grid 12) := box5620_12_gram124_run16Rows.map Grid.ofRows
private theorem box5620_12_gram124_run16_eq : (box5620_12_gram124_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031)) = box5620_12_gram124_run16 := by decide +kernel

private def box5620_12_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram124_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194))).map Grid.toRows)
private def box5620_12_gram124_run24 : Option (Grid 12) := box5620_12_gram124_run24Rows.map Grid.ofRows
private theorem box5620_12_gram124_run24_eq : (box5620_12_gram124_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194)) = box5620_12_gram124_run24 := by decide +kernel

private def box5620_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram124_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram124_run32 : Option (Grid 12) := box5620_12_gram124_run32Rows.map Grid.ofRows
private theorem box5620_12_gram124_run32_eq : (box5620_12_gram124_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram124_run32 := by decide +kernel

private theorem box5620_12_gram124_run : box5620_12_gram120_right.bind (run row5620Orientation.signs 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031) = box5620_12_gram124_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031 box5620_12_gram124_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043 box5620_12_gram124_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841813021303210839632969286819421944283806298328291429198418031 box5620_12_gram124_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198418130213032108396329692868194 box5620_12_gram124_run24_eq (box5620_12_gram124_run32_eq))))

def box5620_12_gram124 : Tree 12 := .close 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram124_checked : box5620_12_gram124.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram120_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram124_run (by decide +kernel)

def box5620_12_gram120 : Tree 12 := .split 9 0x95a2a29595a2a295a293a163a697a3977693 1 9 (57310312905466) box5620_12_gram121 box5620_12_gram124
private theorem box5620_12_gram120_checked : box5620_12_gram120.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram119_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram120_run box5620_12_gram120_left_eq box5620_12_gram120_right_eq box5620_12_gram121_checked box5620_12_gram124_checked

private def box5620_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram119_right.bind (run row5620Orientation.signs 5 0xa1737163a39776939073))).map Grid.toRows)
private def box5620_12_gram125_run0 : Option (Grid 12) := box5620_12_gram125_run0Rows.map Grid.ofRows
private theorem box5620_12_gram125_run0_eq : (box5620_12_gram119_right.bind (run row5620Orientation.signs 5 0xa1737163a39776939073)) = box5620_12_gram125_run0 := by decide +kernel

private theorem box5620_12_gram125_run : box5620_12_gram119_right.bind (run row5620Orientation.signs 5 0xa1737163a39776939073) = box5620_12_gram125_run0 :=
  box5620_12_gram125_run0_eq

private def box5620_12_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram125_run0 0 0 1 9 (57310312905466) false).map Grid.toRows)
private def box5620_12_gram125_left : Option (Grid 12) := box5620_12_gram125_leftRows.map Grid.ofRows
private theorem box5620_12_gram125_left_eq : splitChild? row5620Orientation.signs box5620_12_gram125_run0 0 0 1 9 (57310312905466) false = box5620_12_gram125_left := by decide +kernel

private def box5620_12_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram125_run0 0 0 1 9 (57310312905466) true).map Grid.toRows)
private def box5620_12_gram125_right : Option (Grid 12) := box5620_12_gram125_rightRows.map Grid.ofRows
private theorem box5620_12_gram125_right_eq : splitChild? row5620Orientation.signs box5620_12_gram125_run0 0 0 1 9 (57310312905466) true = box5620_12_gram125_right := by decide +kernel

private def box5620_12_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram125_left.bind (run row5620Orientation.signs 8 0xa29595a280628291a295819495a29832a295a2918291))).map Grid.toRows)
private def box5620_12_gram126_run0 : Option (Grid 12) := box5620_12_gram126_run0Rows.map Grid.ofRows
private theorem box5620_12_gram126_run0_eq : (box5620_12_gram125_left.bind (run row5620Orientation.signs 8 0xa29595a280628291a295819495a29832a295a2918291)) = box5620_12_gram126_run0 := by decide +kernel

private def box5620_12_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram126_run0.bind (run row5620Orientation.signs 3 0xa29595a28062))).map Grid.toRows)
private def box5620_12_gram126_run8 : Option (Grid 12) := box5620_12_gram126_run8Rows.map Grid.ofRows
private theorem box5620_12_gram126_run8_eq : (box5620_12_gram126_run0.bind (run row5620Orientation.signs 3 0xa29595a28062)) = box5620_12_gram126_run8 := by decide +kernel

private theorem box5620_12_gram126_run : box5620_12_gram125_left.bind (run row5620Orientation.signs 11 0xa29595a280628291a295819495a29832a295a2918291) = box5620_12_gram126_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a280628291a295819495a29832a295a2918291 box5620_12_gram126_run0_eq (box5620_12_gram126_run8_eq)

private def box5620_12_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram126_run8 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram126_left : Option (Grid 12) := box5620_12_gram126_leftRows.map Grid.ofRows
private theorem box5620_12_gram126_left_eq : splitChild? row5620Orientation.signs box5620_12_gram126_run8 0 0 3 9 (-139421408314881) false = box5620_12_gram126_left := by decide +kernel

private def box5620_12_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram126_run8 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram126_right : Option (Grid 12) := box5620_12_gram126_rightRows.map Grid.ofRows
private theorem box5620_12_gram126_right_eq : splitChild? row5620Orientation.signs box5620_12_gram126_run8 0 0 3 9 (-139421408314881) true = box5620_12_gram126_right := by decide +kernel

private def box5620_12_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram126_left.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a29372939073906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram127_run0 : Option (Grid 12) := box5620_12_gram127_run0Rows.map Grid.ofRows
private theorem box5620_12_gram127_run0_eq : (box5620_12_gram126_left.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a29372939073906398438043439140919031)) = box5620_12_gram127_run0 := by decide +kernel

private def box5620_12_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram127_run0.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a293))).map Grid.toRows)
private def box5620_12_gram127_run8 : Option (Grid 12) := box5620_12_gram127_run8Rows.map Grid.ofRows
private theorem box5620_12_gram127_run8_eq : (box5620_12_gram127_run0.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a293)) = box5620_12_gram127_run8 := by decide +kernel

private def box5620_12_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram127_run8.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a280628291429140919841))).map Grid.toRows)
private def box5620_12_gram127_run16 : Option (Grid 12) := box5620_12_gram127_run16Rows.map Grid.ofRows
private theorem box5620_12_gram127_run16_eq : (box5620_12_gram127_run8.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a280628291429140919841)) = box5620_12_gram127_run16 := by decide +kernel

private def box5620_12_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram127_run16.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a293))).map Grid.toRows)
private def box5620_12_gram127_run24 : Option (Grid 12) := box5620_12_gram127_run24Rows.map Grid.ofRows
private theorem box5620_12_gram127_run24_eq : (box5620_12_gram127_run16.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a293)) = box5620_12_gram127_run24 := by decide +kernel

private def box5620_12_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram127_run24.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210))).map Grid.toRows)
private def box5620_12_gram127_run32 : Option (Grid 12) := box5620_12_gram127_run32Rows.map Grid.ofRows
private theorem box5620_12_gram127_run32_eq : (box5620_12_gram127_run24.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210)) = box5620_12_gram127_run32 := by decide +kernel

private def box5620_12_gram127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram127_run32.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283))).map Grid.toRows)
private def box5620_12_gram127_run40 : Option (Grid 12) := box5620_12_gram127_run40Rows.map Grid.ofRows
private theorem box5620_12_gram127_run40_eq : (box5620_12_gram127_run32.bind (run row5620Orientation.signs 8 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283)) = box5620_12_gram127_run40 := by decide +kernel

private def box5620_12_gram127_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram127_run40.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032103297))).map Grid.toRows)
private def box5620_12_gram127_run48 : Option (Grid 12) := box5620_12_gram127_run48Rows.map Grid.ofRows
private theorem box5620_12_gram127_run48_eq : (box5620_12_gram127_run40.bind (run row5620Orientation.signs 8 0x83428291429198419241982143218130213032103297)) = box5620_12_gram127_run48 := by decide +kernel

private def box5620_12_gram127_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram127_run48.bind (run row5620Orientation.signs 3 0x834282914291))).map Grid.toRows)
private def box5620_12_gram127_run56 : Option (Grid 12) := box5620_12_gram127_run56Rows.map Grid.ofRows
private theorem box5620_12_gram127_run56_eq : (box5620_12_gram127_run48.bind (run row5620Orientation.signs 3 0x834282914291)) = box5620_12_gram127_run56 := by decide +kernel

private theorem box5620_12_gram127_run : box5620_12_gram126_left.bind (run row5620Orientation.signs 59 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a29372939073906398438043439140919031) = box5620_12_gram127_run56 :=
  run_from_eq row5620Orientation.signs 8 51 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a29372939073906398438043439140919031 box5620_12_gram127_run0_eq (run_from_eq row5620Orientation.signs 8 43 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a293 box5620_12_gram127_run8_eq (run_from_eq row5620Orientation.signs 8 35 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a280628291429140919841 box5620_12_gram127_run16_eq (run_from_eq row5620Orientation.signs 8 27 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a293 box5620_12_gram127_run24_eq (run_from_eq row5620Orientation.signs 8 19 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210 box5620_12_gram127_run32_eq (run_from_eq row5620Orientation.signs 8 11 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283 box5620_12_gram127_run40_eq (run_from_eq row5620Orientation.signs 8 3 0x83428291429198419241982143218130213032103297 box5620_12_gram127_run48_eq (box5620_12_gram127_run56_eq)))))))

def box5620_12_gram127 : Tree 12 := .close 59 0x834282914291984192419821432181302130321032978396928672a5a2958294819472934283804395a2806298417590219081303210a29783963296928672a5a2958294a2934283804395a2806282914291409198417590429021908130a39783968194a29372939073906398438043439140919031
private theorem box5620_12_gram127_checked : box5620_12_gram127.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram126_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram127_run (by decide +kernel)

private def box5620_12_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram126_right.bind (run row5620Orientation.signs 8 0x97323210329772a5a293926175902130a3973296729361939031))).map Grid.toRows)
private def box5620_12_gram128_run0 : Option (Grid 12) := box5620_12_gram128_run0Rows.map Grid.ofRows
private theorem box5620_12_gram128_run0_eq : (box5620_12_gram126_right.bind (run row5620Orientation.signs 8 0x97323210329772a5a293926175902130a3973296729361939031)) = box5620_12_gram128_run0 := by decide +kernel

private def box5620_12_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram128_run0.bind (run row5620Orientation.signs 5 0x97323210329772a5a293))).map Grid.toRows)
private def box5620_12_gram128_run8 : Option (Grid 12) := box5620_12_gram128_run8Rows.map Grid.ofRows
private theorem box5620_12_gram128_run8_eq : (box5620_12_gram128_run0.bind (run row5620Orientation.signs 5 0x97323210329772a5a293)) = box5620_12_gram128_run8 := by decide +kernel

private theorem box5620_12_gram128_run : box5620_12_gram126_right.bind (run row5620Orientation.signs 13 0x97323210329772a5a293926175902130a3973296729361939031) = box5620_12_gram128_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x97323210329772a5a293926175902130a3973296729361939031 box5620_12_gram128_run0_eq (box5620_12_gram128_run8_eq)

def box5620_12_gram128 : Tree 12 := .close 13 0x97323210329772a5a293926175902130a3973296729361939031
private theorem box5620_12_gram128_checked : box5620_12_gram128.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram126_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram128_run (by decide +kernel)

def box5620_12_gram126 : Tree 12 := .split 11 0xa29595a280628291a295819495a29832a295a2918291 3 9 (-139421408314881) box5620_12_gram127 box5620_12_gram128
private theorem box5620_12_gram126_checked : box5620_12_gram126.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram125_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram126_run box5620_12_gram126_left_eq box5620_12_gram126_right_eq box5620_12_gram127_checked box5620_12_gram128_checked

private def box5620_12_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram125_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram129_run0 : Option (Grid 12) := box5620_12_gram129_run0Rows.map Grid.ofRows
private theorem box5620_12_gram129_run0_eq : (box5620_12_gram125_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031)) = box5620_12_gram129_run0 := by decide +kernel

private def box5620_12_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram129_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043))).map Grid.toRows)
private def box5620_12_gram129_run8 : Option (Grid 12) := box5620_12_gram129_run8Rows.map Grid.ofRows
private theorem box5620_12_gram129_run8_eq : (box5620_12_gram129_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043)) = box5620_12_gram129_run8 := by decide +kernel

private def box5620_12_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram129_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031))).map Grid.toRows)
private def box5620_12_gram129_run16 : Option (Grid 12) := box5620_12_gram129_run16Rows.map Grid.ofRows
private theorem box5620_12_gram129_run16_eq : (box5620_12_gram129_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031)) = box5620_12_gram129_run16 := by decide +kernel

private def box5620_12_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram129_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194))).map Grid.toRows)
private def box5620_12_gram129_run24 : Option (Grid 12) := box5620_12_gram129_run24Rows.map Grid.ofRows
private theorem box5620_12_gram129_run24_eq : (box5620_12_gram129_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194)) = box5620_12_gram129_run24 := by decide +kernel

private def box5620_12_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram129_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram129_run32 : Option (Grid 12) := box5620_12_gram129_run32Rows.map Grid.ofRows
private theorem box5620_12_gram129_run32_eq : (box5620_12_gram129_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram129_run32 := by decide +kernel

private theorem box5620_12_gram129_run : box5620_12_gram125_right.bind (run row5620Orientation.signs 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031) = box5620_12_gram129_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031 box5620_12_gram129_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043 box5620_12_gram129_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841813021303210839632969286819421944283806298328291429198418031 box5620_12_gram129_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198418130213032108396329692868194 box5620_12_gram129_run24_eq (box5620_12_gram129_run32_eq))))

def box5620_12_gram129 : Tree 12 := .close 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram129_checked : box5620_12_gram129.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram125_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram129_run (by decide +kernel)

def box5620_12_gram125 : Tree 12 := .split 5 0xa1737163a39776939073 1 9 (57310312905466) box5620_12_gram126 box5620_12_gram129
private theorem box5620_12_gram125_checked : box5620_12_gram125.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram119_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram125_run box5620_12_gram125_left_eq box5620_12_gram125_right_eq box5620_12_gram126_checked box5620_12_gram129_checked

def box5620_12_gram119 : Tree 12 := .split 16 0x5062603280313210839681949063816221303210829321303210429021303296 7 9 (-106214206428788) box5620_12_gram120 box5620_12_gram125
private theorem box5620_12_gram119_checked : box5620_12_gram119.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram119_run box5620_12_gram119_left_eq box5620_12_gram119_right_eq box5620_12_gram120_checked box5620_12_gram125_checked

def box5620_12_gram117 : Tree 12 := .split 2 0x40314391 3 9 (-149302714259704) box5620_12_gram118 box5620_12_gram119
private theorem box5620_12_gram117_checked : box5620_12_gram117.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram111_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram117_run box5620_12_gram117_left_eq box5620_12_gram117_right_eq box5620_12_gram118_checked box5620_12_gram119_checked

def box5620_12_gram111 : Tree 12 := .split 1 0xa397 1 9 (47069595765130) box5620_12_gram112 box5620_12_gram117
theorem box5620_12_gram111_checked : box5620_12_gram111.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram110_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram111_run box5620_12_gram111_left_eq box5620_12_gram111_right_eq box5620_12_gram112_checked box5620_12_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

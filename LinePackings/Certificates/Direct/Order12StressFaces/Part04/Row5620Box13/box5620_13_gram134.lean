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
private def box5620_13_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram110_right.bind (run row5620Orientation.signs 2 0x76939073))).map Grid.toRows)
private def box5620_13_gram134_run0 : Option (Grid 12) := box5620_13_gram134_run0Rows.map Grid.ofRows
private theorem box5620_13_gram134_run0_eq : (box5620_13_gram110_right.bind (run row5620Orientation.signs 2 0x76939073)) = box5620_13_gram134_run0 := by decide +kernel

private theorem box5620_13_gram134_run : box5620_13_gram110_right.bind (run row5620Orientation.signs 2 0x76939073) = box5620_13_gram134_run0 :=
  box5620_13_gram134_run0_eq

private def box5620_13_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram134_run0 0 0 1 9 (47645956276586) false).map Grid.toRows)
private def box5620_13_gram134_left : Option (Grid 12) := box5620_13_gram134_leftRows.map Grid.ofRows
private theorem box5620_13_gram134_left_eq : splitChild? row5620Orientation.signs box5620_13_gram134_run0 0 0 1 9 (47645956276586) false = box5620_13_gram134_left := by decide +kernel

private def box5620_13_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram134_run0 0 0 1 9 (47645956276586) true).map Grid.toRows)
private def box5620_13_gram134_right : Option (Grid 12) := box5620_13_gram134_rightRows.map Grid.ofRows
private theorem box5620_13_gram134_right_eq : splitChild? row5620Orientation.signs box5620_13_gram134_run0 0 0 1 9 (47645956276586) true = box5620_13_gram134_right := by decide +kernel

private def box5620_13_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram134_left.bind (run row5620Orientation.signs 1 0x7196))).map Grid.toRows)
private def box5620_13_gram135_run0 : Option (Grid 12) := box5620_13_gram135_run0Rows.map Grid.ofRows
private theorem box5620_13_gram135_run0_eq : (box5620_13_gram134_left.bind (run row5620Orientation.signs 1 0x7196)) = box5620_13_gram135_run0 := by decide +kernel

private theorem box5620_13_gram135_run : box5620_13_gram134_left.bind (run row5620Orientation.signs 1 0x7196) = box5620_13_gram135_run0 :=
  box5620_13_gram135_run0_eq

private def box5620_13_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram135_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram135_left : Option (Grid 12) := box5620_13_gram135_leftRows.map Grid.ofRows
private theorem box5620_13_gram135_left_eq : splitChild? row5620Orientation.signs box5620_13_gram135_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram135_left := by decide +kernel

private def box5620_13_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram135_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram135_right : Option (Grid 12) := box5620_13_gram135_rightRows.map Grid.ofRows
private theorem box5620_13_gram135_right_eq : splitChild? row5620Orientation.signs box5620_13_gram135_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram135_right := by decide +kernel

private def box5620_13_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram135_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291926172902190a173a06392612190a697a39790739063))).map Grid.toRows)
private def box5620_13_gram136_run0 : Option (Grid 12) := box5620_13_gram136_run0Rows.map Grid.ofRows
private theorem box5620_13_gram136_run0_eq : (box5620_13_gram135_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291926172902190a173a06392612190a697a39790739063)) = box5620_13_gram136_run0 := by decide +kernel

private def box5620_13_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram136_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291926172902190))).map Grid.toRows)
private def box5620_13_gram136_run8 : Option (Grid 12) := box5620_13_gram136_run8Rows.map Grid.ofRows
private theorem box5620_13_gram136_run8_eq : (box5620_13_gram136_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291926172902190)) = box5620_13_gram136_run8 := by decide +kernel

private def box5620_13_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram136_run8.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_13_gram136_run16 : Option (Grid 12) := box5620_13_gram136_run16Rows.map Grid.ofRows
private theorem box5620_13_gram136_run16_eq : (box5620_13_gram136_run8.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_13_gram136_run16 := by decide +kernel

private theorem box5620_13_gram136_run : box5620_13_gram135_left.bind (run row5620Orientation.signs 18 0xa29595a2a29595a2a29595a2a291926172902190a173a06392612190a697a39790739063) = box5620_13_gram136_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0xa29595a2a29595a2a29595a2a291926172902190a173a06392612190a697a39790739063 box5620_13_gram136_run0_eq (run_from_eq row5620Orientation.signs 8 2 0xa29595a2a29595a2a29595a2a291926172902190 box5620_13_gram136_run8_eq (box5620_13_gram136_run16_eq))

private def box5620_13_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram136_run16 0 0 7 9 (-84331571393968) false).map Grid.toRows)
private def box5620_13_gram136_left : Option (Grid 12) := box5620_13_gram136_leftRows.map Grid.ofRows
private theorem box5620_13_gram136_left_eq : splitChild? row5620Orientation.signs box5620_13_gram136_run16 0 0 7 9 (-84331571393968) false = box5620_13_gram136_left := by decide +kernel

private def box5620_13_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram136_run16 0 0 7 9 (-84331571393968) true).map Grid.toRows)
private def box5620_13_gram136_right : Option (Grid 12) := box5620_13_gram136_rightRows.map Grid.ofRows
private theorem box5620_13_gram136_right_eq : splitChild? row5620Orientation.signs box5620_13_gram136_run16 0 0 7 9 (-84331571393968) true = box5620_13_gram136_right := by decide +kernel

private def box5620_13_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram136_left.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693))).map Grid.toRows)
private def box5620_13_gram137_run0 : Option (Grid 12) := box5620_13_gram137_run0Rows.map Grid.ofRows
private theorem box5620_13_gram137_run0_eq : (box5620_13_gram136_left.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693)) = box5620_13_gram137_run0 := by decide +kernel

private def box5620_13_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram137_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062))).map Grid.toRows)
private def box5620_13_gram137_run8 : Option (Grid 12) := box5620_13_gram137_run8Rows.map Grid.ofRows
private theorem box5620_13_gram137_run8_eq : (box5620_13_gram137_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062)) = box5620_13_gram137_run8 := by decide +kernel

private def box5620_13_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram137_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a2))).map Grid.toRows)
private def box5620_13_gram137_run16 : Option (Grid 12) := box5620_13_gram137_run16Rows.map Grid.ofRows
private theorem box5620_13_gram137_run16_eq : (box5620_13_gram137_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a2)) = box5620_13_gram137_run16 := by decide +kernel

private def box5620_13_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram137_run16.bind (run row5620Orientation.signs 6 0x72a5a29595a275909270a297))).map Grid.toRows)
private def box5620_13_gram137_run24 : Option (Grid 12) := box5620_13_gram137_run24Rows.map Grid.ofRows
private theorem box5620_13_gram137_run24_eq : (box5620_13_gram137_run16.bind (run row5620Orientation.signs 6 0x72a5a29595a275909270a297)) = box5620_13_gram137_run24 := by decide +kernel

private theorem box5620_13_gram137_run : box5620_13_gram136_left.bind (run row5620Orientation.signs 30 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693) = box5620_13_gram137_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693 box5620_13_gram137_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062 box5620_13_gram137_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a2 box5620_13_gram137_run16_eq (box5620_13_gram137_run24_eq)))

def box5620_13_gram137 : Tree 12 := .close 30 0x72a5a29595a275909270a29772a595a250a27590a29772a5a29595a250a2a2917590a295a173a06395a25062a29165a7a697a397a197a09760977693
private theorem box5620_13_gram137_checked : box5620_13_gram137.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram136_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram137_run (by decide +kernel)

private def box5620_13_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram136_right.bind (run row5620Orientation.signs 8 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073))).map Grid.toRows)
private def box5620_13_gram138_run0 : Option (Grid 12) := box5620_13_gram138_run0Rows.map Grid.ofRows
private theorem box5620_13_gram138_run0_eq : (box5620_13_gram136_right.bind (run row5620Orientation.signs 8 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073)) = box5620_13_gram138_run0 := by decide +kernel

private def box5620_13_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram138_run0.bind (run row5620Orientation.signs 8 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397))).map Grid.toRows)
private def box5620_13_gram138_run8 : Option (Grid 12) := box5620_13_gram138_run8Rows.map Grid.ofRows
private theorem box5620_13_gram138_run8_eq : (box5620_13_gram138_run0.bind (run row5620Orientation.signs 8 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397)) = box5620_13_gram138_run8 := by decide +kernel

private def box5620_13_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram138_run8.bind (run row5620Orientation.signs 8 0x976376929261729092702130321032a772a5a295a29195a07590a173a063))).map Grid.toRows)
private def box5620_13_gram138_run16 : Option (Grid 12) := box5620_13_gram138_run16Rows.map Grid.ofRows
private theorem box5620_13_gram138_run16_eq : (box5620_13_gram138_run8.bind (run row5620Orientation.signs 8 0x976376929261729092702130321032a772a5a295a29195a07590a173a063)) = box5620_13_gram138_run16 := by decide +kernel

private def box5620_13_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram138_run16.bind (run row5620Orientation.signs 7 0x9763769292617290927021303210))).map Grid.toRows)
private def box5620_13_gram138_run24 : Option (Grid 12) := box5620_13_gram138_run24Rows.map Grid.ofRows
private theorem box5620_13_gram138_run24_eq : (box5620_13_gram138_run16.bind (run row5620Orientation.signs 7 0x9763769292617290927021303210)) = box5620_13_gram138_run24 := by decide +kernel

private theorem box5620_13_gram138_run : box5620_13_gram136_right.bind (run row5620Orientation.signs 31 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073) = box5620_13_gram138_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073 box5620_13_gram138_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397 box5620_13_gram138_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x976376929261729092702130321032a772a5a295a29195a07590a173a063 box5620_13_gram138_run16_eq (box5620_13_gram138_run24_eq)))

def box5620_13_gram138 : Tree 12 := .close 31 0x976376929261729092702130321032a772a5a295a29195a07590a173a06395a25062a2919261219065a7a697a397a1976197a09760977196769370939073
private theorem box5620_13_gram138_checked : box5620_13_gram138.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram136_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram138_run (by decide +kernel)

def box5620_13_gram136 : Tree 12 := .split 18 0xa29595a2a29595a2a29595a2a291926172902190a173a06392612190a697a39790739063 7 9 (-84331571393968) box5620_13_gram137 box5620_13_gram138
private theorem box5620_13_gram136_checked : box5620_13_gram136.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram135_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram136_run box5620_13_gram136_left_eq box5620_13_gram136_right_eq box5620_13_gram137_checked box5620_13_gram138_checked

private def box5620_13_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram135_right.bind (run row5620Orientation.signs 8 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2a2919261a173a0632190a697a3979063))).map Grid.toRows)
private def box5620_13_gram139_run0 : Option (Grid 12) := box5620_13_gram139_run0Rows.map Grid.ofRows
private theorem box5620_13_gram139_run0_eq : (box5620_13_gram135_right.bind (run row5620Orientation.signs 8 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2a2919261a173a0632190a697a3979063)) = box5620_13_gram139_run0 := by decide +kernel

private def box5620_13_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram139_run0.bind (run row5620Orientation.signs 8 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2))).map Grid.toRows)
private def box5620_13_gram139_run8 : Option (Grid 12) := box5620_13_gram139_run8Rows.map Grid.ofRows
private theorem box5620_13_gram139_run8_eq : (box5620_13_gram139_run0.bind (run row5620Orientation.signs 8 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2)) = box5620_13_gram139_run8 := by decide +kernel

private def box5620_13_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram139_run8.bind (run row5620Orientation.signs 8 0x213032103296a29595a250626032a2919261213032103296a29595a2))).map Grid.toRows)
private def box5620_13_gram139_run16 : Option (Grid 12) := box5620_13_gram139_run16Rows.map Grid.ofRows
private theorem box5620_13_gram139_run16_eq : (box5620_13_gram139_run8.bind (run row5620Orientation.signs 8 0x213032103296a29595a250626032a2919261213032103296a29595a2)) = box5620_13_gram139_run16 := by decide +kernel

private def box5620_13_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram139_run16.bind (run row5620Orientation.signs 6 0x213032103296a29595a25062))).map Grid.toRows)
private def box5620_13_gram139_run24 : Option (Grid 12) := box5620_13_gram139_run24Rows.map Grid.ofRows
private theorem box5620_13_gram139_run24_eq : (box5620_13_gram139_run16.bind (run row5620Orientation.signs 6 0x213032103296a29595a25062)) = box5620_13_gram139_run24 := by decide +kernel

private theorem box5620_13_gram139_run : box5620_13_gram135_right.bind (run row5620Orientation.signs 30 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2a2919261a173a0632190a697a3979063) = box5620_13_gram139_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2a2919261a173a0632190a697a3979063 box5620_13_gram139_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2 box5620_13_gram139_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x213032103296a29595a250626032a2919261213032103296a29595a2 box5620_13_gram139_run16_eq (box5620_13_gram139_run24_eq)))

private def box5620_13_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram139_run24 0 0 7 9 (-84331571393968) false).map Grid.toRows)
private def box5620_13_gram139_left : Option (Grid 12) := box5620_13_gram139_leftRows.map Grid.ofRows
private theorem box5620_13_gram139_left_eq : splitChild? row5620Orientation.signs box5620_13_gram139_run24 0 0 7 9 (-84331571393968) false = box5620_13_gram139_left := by decide +kernel

private def box5620_13_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram139_run24 0 0 7 9 (-84331571393968) true).map Grid.toRows)
private def box5620_13_gram139_right : Option (Grid 12) := box5620_13_gram139_rightRows.map Grid.ofRows
private theorem box5620_13_gram139_right_eq : splitChild? row5620Orientation.signs box5620_13_gram139_run24 0 0 7 9 (-84331571393968) true = box5620_13_gram139_right := by decide +kernel

private def box5620_13_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram139_left.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210a697a397a197a0977693917321303210))).map Grid.toRows)
private def box5620_13_gram140_run0 : Option (Grid 12) := box5620_13_gram140_run0Rows.map Grid.ofRows
private theorem box5620_13_gram140_run0_eq : (box5620_13_gram139_left.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210a697a397a197a0977693917321303210)) = box5620_13_gram140_run0 := by decide +kernel

private def box5620_13_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram140_run0.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210))).map Grid.toRows)
private def box5620_13_gram140_run8 : Option (Grid 12) := box5620_13_gram140_run8Rows.map Grid.ofRows
private theorem box5620_13_gram140_run8_eq : (box5620_13_gram140_run0.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210)) = box5620_13_gram140_run8 := by decide +kernel

private def box5620_13_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram140_run8.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130))).map Grid.toRows)
private def box5620_13_gram140_run16 : Option (Grid 12) := box5620_13_gram140_run16Rows.map Grid.ofRows
private theorem box5620_13_gram140_run16_eq : (box5620_13_gram140_run8.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130)) = box5620_13_gram140_run16 := by decide +kernel

private def box5620_13_gram140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram140_run16.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5))).map Grid.toRows)
private def box5620_13_gram140_run24 : Option (Grid 12) := box5620_13_gram140_run24Rows.map Grid.ofRows
private theorem box5620_13_gram140_run24_eq : (box5620_13_gram140_run16.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5)) = box5620_13_gram140_run24 := by decide +kernel

private def box5620_13_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram140_run24.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a2))).map Grid.toRows)
private def box5620_13_gram140_run32 : Option (Grid 12) := box5620_13_gram140_run32Rows.map Grid.ofRows
private theorem box5620_13_gram140_run32_eq : (box5620_13_gram140_run24.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a2)) = box5620_13_gram140_run32 := by decide +kernel

private def box5620_13_gram140_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram140_run32.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a29192617590))).map Grid.toRows)
private def box5620_13_gram140_run40 : Option (Grid 12) := box5620_13_gram140_run40Rows.map Grid.ofRows
private theorem box5620_13_gram140_run40_eq : (box5620_13_gram140_run32.bind (run row5620Orientation.signs 8 0x321032972197927672a5a295729395a2a29192617590)) = box5620_13_gram140_run40 := by decide +kernel

private def box5620_13_gram140_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram140_run40.bind (run row5620Orientation.signs 3 0x321032972197))).map Grid.toRows)
private def box5620_13_gram140_run48 : Option (Grid 12) := box5620_13_gram140_run48Rows.map Grid.ofRows
private theorem box5620_13_gram140_run48_eq : (box5620_13_gram140_run40.bind (run row5620Orientation.signs 3 0x321032972197)) = box5620_13_gram140_run48 := by decide +kernel

private theorem box5620_13_gram140_run : box5620_13_gram139_left.bind (run row5620Orientation.signs 51 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210a697a397a197a0977693917321303210) = box5620_13_gram140_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210a697a397a197a0977693917321303210 box5620_13_gram140_run0_eq (run_from_eq row5620Orientation.signs 8 35 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210 box5620_13_gram140_run8_eq (run_from_eq row5620Orientation.signs 8 27 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a291926175902130 box5620_13_gram140_run16_eq (run_from_eq row5620Orientation.signs 8 19 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5 box5620_13_gram140_run24_eq (run_from_eq row5620Orientation.signs 8 11 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a2 box5620_13_gram140_run32_eq (run_from_eq row5620Orientation.signs 8 3 0x321032972197927672a5a295729395a2a29192617590 box5620_13_gram140_run40_eq (box5620_13_gram140_run48_eq))))))

def box5620_13_gram140 : Tree 12 := .close 51 0x321032972197927672a5a295729395a2a2919261759021303210329772a5a295917395a250a27192a2919261759021303210329772a5a295729395a250a2a2919261759021303296a295a173a06395a2a29192613210a697a397a197a0977693917321303210
private theorem box5620_13_gram140_checked : box5620_13_gram140.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram139_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram140_run (by decide +kernel)

private def box5620_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram139_right.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2a2919261a697a397a197619771967693))).map Grid.toRows)
private def box5620_13_gram141_run0 : Option (Grid 12) := box5620_13_gram141_run0Rows.map Grid.ofRows
private theorem box5620_13_gram141_run0_eq : (box5620_13_gram139_right.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2a2919261a697a397a197619771967693)) = box5620_13_gram141_run0 := by decide +kernel

private def box5620_13_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram141_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2))).map Grid.toRows)
private def box5620_13_gram141_run8 : Option (Grid 12) := box5620_13_gram141_run8Rows.map Grid.ofRows
private theorem box5620_13_gram141_run8_eq : (box5620_13_gram141_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2)) = box5620_13_gram141_run8 := by decide +kernel

private def box5620_13_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram141_run8.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a29192617590213032a772a595a250a2a291926175907290))).map Grid.toRows)
private def box5620_13_gram141_run16 : Option (Grid 12) := box5620_13_gram141_run16Rows.map Grid.ofRows
private theorem box5620_13_gram141_run16_eq : (box5620_13_gram141_run8.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a29192617590213032a772a595a250a2a291926175907290)) = box5620_13_gram141_run16 := by decide +kernel

private def box5620_13_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram141_run16.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a291926175902130))).map Grid.toRows)
private def box5620_13_gram141_run24 : Option (Grid 12) := box5620_13_gram141_run24Rows.map Grid.ofRows
private theorem box5620_13_gram141_run24_eq : (box5620_13_gram141_run16.bind (run row5620Orientation.signs 8 0x32103297219772a5a295a291926175902130)) = box5620_13_gram141_run24 := by decide +kernel

private def box5620_13_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram141_run24.bind (run row5620Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5620_13_gram141_run32 : Option (Grid 12) := box5620_13_gram141_run32Rows.map Grid.ofRows
private theorem box5620_13_gram141_run32_eq : (box5620_13_gram141_run24.bind (run row5620Orientation.signs 1 0x3210)) = box5620_13_gram141_run32 := by decide +kernel

private theorem box5620_13_gram141_run : box5620_13_gram139_right.bind (run row5620Orientation.signs 33 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2a2919261a697a397a197619771967693) = box5620_13_gram141_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2a2919261a697a397a197619771967693 box5620_13_gram141_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2 box5620_13_gram141_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x32103297219772a5a295a29192617590213032a772a595a250a2a291926175907290 box5620_13_gram141_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x32103297219772a5a295a291926175902130 box5620_13_gram141_run24_eq (box5620_13_gram141_run32_eq))))

def box5620_13_gram141 : Tree 12 := .close 33 0x32103297219772a5a295a29192617590213032a772a595a250a2a2919261759072902130a0973296a295a1739173a06395a2a2919261a697a397a197619771967693
private theorem box5620_13_gram141_checked : box5620_13_gram141.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram139_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram141_run (by decide +kernel)

def box5620_13_gram139 : Tree 12 := .split 30 0x213032103296a29595a250626032a2919261213032103296a29595a26592a2919261213032103296a29595a2a2919261a173a0632190a697a3979063 7 9 (-84331571393968) box5620_13_gram140 box5620_13_gram141
private theorem box5620_13_gram139_checked : box5620_13_gram139.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram135_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram139_run box5620_13_gram139_left_eq box5620_13_gram139_right_eq box5620_13_gram140_checked box5620_13_gram141_checked

def box5620_13_gram135 : Tree 12 := .split 1 0x7196 3 9 (-149621422520732) box5620_13_gram136 box5620_13_gram139
private theorem box5620_13_gram135_checked : box5620_13_gram135.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram134_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram135_run box5620_13_gram135_left_eq box5620_13_gram135_right_eq box5620_13_gram136_checked box5620_13_gram139_checked

private def box5620_13_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram134_right.bind (run row5620Orientation.signs 3 0x819443914091))).map Grid.toRows)
private def box5620_13_gram142_run0 : Option (Grid 12) := box5620_13_gram142_run0Rows.map Grid.ofRows
private theorem box5620_13_gram142_run0_eq : (box5620_13_gram134_right.bind (run row5620Orientation.signs 3 0x819443914091)) = box5620_13_gram142_run0 := by decide +kernel

private theorem box5620_13_gram142_run : box5620_13_gram134_right.bind (run row5620Orientation.signs 3 0x819443914091) = box5620_13_gram142_run0 :=
  box5620_13_gram142_run0_eq

private def box5620_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram142_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram142_left : Option (Grid 12) := box5620_13_gram142_leftRows.map Grid.ofRows
private theorem box5620_13_gram142_left_eq : splitChild? row5620Orientation.signs box5620_13_gram142_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram142_left := by decide +kernel

private def box5620_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram142_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram142_right : Option (Grid 12) := box5620_13_gram142_rightRows.map Grid.ofRows
private theorem box5620_13_gram142_right_eq : splitChild? row5620Orientation.signs box5620_13_gram142_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram142_right := by decide +kernel

private def box5620_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram142_left.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b387879683968194769390639843439140919031))).map Grid.toRows)
private def box5620_13_gram143_run0 : Option (Grid 12) := box5620_13_gram143_run0Rows.map Grid.ofRows
private theorem box5620_13_gram143_run0_eq : (box5620_13_gram142_left.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b387879683968194769390639843439140919031)) = box5620_13_gram143_run0 := by decide +kernel

private def box5620_13_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram143_run0.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b3878796))).map Grid.toRows)
private def box5620_13_gram143_run8 : Option (Grid 12) := box5620_13_gram143_run8Rows.map Grid.ofRows
private theorem box5620_13_gram143_run8_eq : (box5620_13_gram143_run0.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b3878796)) = box5620_13_gram143_run8 := by decide +kernel

private def box5620_13_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram143_run8.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062))).map Grid.toRows)
private def box5620_13_gram143_run16 : Option (Grid 12) := box5620_13_gram143_run16Rows.map Grid.ofRows
private theorem box5620_13_gram143_run16_eq : (box5620_13_gram143_run8.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062)) = box5620_13_gram143_run16 := by decide +kernel

private def box5620_13_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram143_run16.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b1928062984132408130))).map Grid.toRows)
private def box5620_13_gram143_run24 : Option (Grid 12) := box5620_13_gram143_run24Rows.map Grid.ofRows
private theorem box5620_13_gram143_run24_eq : (box5620_13_gram143_run16.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b1928062984132408130)) = box5620_13_gram143_run24 := by decide +kernel

private def box5620_13_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram143_run24.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286))).map Grid.toRows)
private def box5620_13_gram143_run32 : Option (Grid 12) := box5620_13_gram143_run32Rows.map Grid.ofRows
private theorem box5620_13_gram143_run32_eq : (box5620_13_gram143_run24.bind (run row5620Orientation.signs 8 0x80b7b0978796b043b092b98198419041813083969286)) = box5620_13_gram143_run32 := by decide +kernel

private def box5620_13_gram143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram143_run32.bind (run row5620Orientation.signs 3 0x80b7b0978796))).map Grid.toRows)
private def box5620_13_gram143_run40 : Option (Grid 12) := box5620_13_gram143_run40Rows.map Grid.ofRows
private theorem box5620_13_gram143_run40_eq : (box5620_13_gram143_run32.bind (run row5620Orientation.signs 3 0x80b7b0978796)) = box5620_13_gram143_run40 := by decide +kernel

private theorem box5620_13_gram143_run : box5620_13_gram142_left.bind (run row5620Orientation.signs 43 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b387879683968194769390639843439140919031) = box5620_13_gram143_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b387879683968194769390639843439140919031 box5620_13_gram143_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b3878796 box5620_13_gram143_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062 box5620_13_gram143_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b1928062984132408130 box5620_13_gram143_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x80b7b0978796b043b092b98198419041813083969286 box5620_13_gram143_run32_eq (box5620_13_gram143_run40_eq)))))

def box5620_13_gram143 : Tree 12 := .close 43 0x80b7b0978796b043b092b98198419041813083969286b0834083b243b19280629841324081308294b984b4834283b183b97380438062829142914091429021906097b387879683968194769390639843439140919031
private theorem box5620_13_gram143_checked : box5620_13_gram143.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram143_run (by decide +kernel)

private def box5620_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram142_right.bind (run row5620Orientation.signs 8 0x816282935062603280312130321021303210213032104290213032969063))).map Grid.toRows)
private def box5620_13_gram144_run0 : Option (Grid 12) := box5620_13_gram144_run0Rows.map Grid.ofRows
private theorem box5620_13_gram144_run0_eq : (box5620_13_gram142_right.bind (run row5620Orientation.signs 8 0x816282935062603280312130321021303210213032104290213032969063)) = box5620_13_gram144_run0 := by decide +kernel

private def box5620_13_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram144_run0.bind (run row5620Orientation.signs 7 0x8162829350626032803121303210))).map Grid.toRows)
private def box5620_13_gram144_run8 : Option (Grid 12) := box5620_13_gram144_run8Rows.map Grid.ofRows
private theorem box5620_13_gram144_run8_eq : (box5620_13_gram144_run0.bind (run row5620Orientation.signs 7 0x8162829350626032803121303210)) = box5620_13_gram144_run8 := by decide +kernel

private theorem box5620_13_gram144_run : box5620_13_gram142_right.bind (run row5620Orientation.signs 15 0x816282935062603280312130321021303210213032104290213032969063) = box5620_13_gram144_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x816282935062603280312130321021303210213032104290213032969063 box5620_13_gram144_run0_eq (box5620_13_gram144_run8_eq)

private def box5620_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram144_run8 0 0 7 9 (-84331571393968) false).map Grid.toRows)
private def box5620_13_gram144_left : Option (Grid 12) := box5620_13_gram144_leftRows.map Grid.ofRows
private theorem box5620_13_gram144_left_eq : splitChild? row5620Orientation.signs box5620_13_gram144_run8 0 0 7 9 (-84331571393968) false = box5620_13_gram144_left := by decide +kernel

private def box5620_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram144_run8 0 0 7 9 (-84331571393968) true).map Grid.toRows)
private def box5620_13_gram144_right : Option (Grid 12) := box5620_13_gram144_rightRows.map Grid.ofRows
private theorem box5620_13_gram144_right_eq : splitChild? row5620Orientation.signs box5620_13_gram144_run8 0 0 7 9 (-84331571393968) true = box5620_13_gram144_right := by decide +kernel

private def box5620_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram144_left.bind (run row5620Orientation.signs 3 0xa1737163a397))).map Grid.toRows)
private def box5620_13_gram145_run0 : Option (Grid 12) := box5620_13_gram145_run0Rows.map Grid.ofRows
private theorem box5620_13_gram145_run0_eq : (box5620_13_gram144_left.bind (run row5620Orientation.signs 3 0xa1737163a397)) = box5620_13_gram145_run0 := by decide +kernel

private theorem box5620_13_gram145_run : box5620_13_gram144_left.bind (run row5620Orientation.signs 3 0xa1737163a397) = box5620_13_gram145_run0 :=
  box5620_13_gram145_run0_eq

private def box5620_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram145_run0 0 0 1 9 (57627788363715) false).map Grid.toRows)
private def box5620_13_gram145_left : Option (Grid 12) := box5620_13_gram145_leftRows.map Grid.ofRows
private theorem box5620_13_gram145_left_eq : splitChild? row5620Orientation.signs box5620_13_gram145_run0 0 0 1 9 (57627788363715) false = box5620_13_gram145_left := by decide +kernel

private def box5620_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram145_run0 0 0 1 9 (57627788363715) true).map Grid.toRows)
private def box5620_13_gram145_right : Option (Grid 12) := box5620_13_gram145_rightRows.map Grid.ofRows
private theorem box5620_13_gram145_right_eq : splitChild? row5620Orientation.signs box5620_13_gram145_run0 0 0 1 9 (57627788363715) true = box5620_13_gram145_right := by decide +kernel

private def box5620_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram145_left.bind (run row5620Orientation.signs 7 0x95a2a29595a2a29595a24391a291))).map Grid.toRows)
private def box5620_13_gram146_run0 : Option (Grid 12) := box5620_13_gram146_run0Rows.map Grid.ofRows
private theorem box5620_13_gram146_run0_eq : (box5620_13_gram145_left.bind (run row5620Orientation.signs 7 0x95a2a29595a2a29595a24391a291)) = box5620_13_gram146_run0 := by decide +kernel

private theorem box5620_13_gram146_run : box5620_13_gram145_left.bind (run row5620Orientation.signs 7 0x95a2a29595a2a29595a24391a291) = box5620_13_gram146_run0 :=
  box5620_13_gram146_run0_eq

private def box5620_13_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram146_run0 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram146_left : Option (Grid 12) := box5620_13_gram146_leftRows.map Grid.ofRows
private theorem box5620_13_gram146_left_eq : splitChild? row5620Orientation.signs box5620_13_gram146_run0 0 0 3 9 (-139731661968258) false = box5620_13_gram146_left := by decide +kernel

private def box5620_13_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram146_run0 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram146_right : Option (Grid 12) := box5620_13_gram146_rightRows.map Grid.ofRows
private theorem box5620_13_gram146_right_eq : splitChild? row5620Orientation.signs box5620_13_gram146_run0 0 0 3 9 (-139731661968258) true = box5620_13_gram146_right := by decide +kernel

private def box5620_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram146_left.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a6978396819476936093907390639843439140919031))).map Grid.toRows)
private def box5620_13_gram147_run0 : Option (Grid 12) := box5620_13_gram147_run0Rows.map Grid.ofRows
private theorem box5620_13_gram147_run0_eq : (box5620_13_gram146_left.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a6978396819476936093907390639843439140919031)) = box5620_13_gram147_run0 := by decide +kernel

private def box5620_13_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram147_run0.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a69783968194))).map Grid.toRows)
private def box5620_13_gram147_run8 : Option (Grid 12) := box5620_13_gram147_run8Rows.map Grid.ofRows
private theorem box5620_13_gram147_run8_eq : (box5620_13_gram147_run0.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a69783968194)) = box5620_13_gram147_run8 := by decide +kernel

private def box5620_13_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram147_run8.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291))).map Grid.toRows)
private def box5620_13_gram147_run16 : Option (Grid 12) := box5620_13_gram147_run16Rows.map Grid.ofRows
private theorem box5620_13_gram147_run16_eq : (box5620_13_gram147_run8.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291)) = box5620_13_gram147_run16 := by decide +kernel

private def box5620_13_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram147_run16.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a57293428398417590))).map Grid.toRows)
private def box5620_13_gram147_run24 : Option (Grid 12) := box5620_13_gram147_run24Rows.map Grid.ofRows
private theorem box5620_13_gram147_run24_eq : (box5620_13_gram147_run16.bind (run row5620Orientation.signs 8 0x3210219432844283824342914321213032978396928672a57293428398417590)) = box5620_13_gram147_run24 := by decide +kernel

private def box5620_13_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram147_run24.bind (run row5620Orientation.signs 8 0x32102194328442838243429143212130))).map Grid.toRows)
private def box5620_13_gram147_run32 : Option (Grid 12) := box5620_13_gram147_run32Rows.map Grid.ofRows
private theorem box5620_13_gram147_run32_eq : (box5620_13_gram147_run24.bind (run row5620Orientation.signs 8 0x32102194328442838243429143212130)) = box5620_13_gram147_run32 := by decide +kernel

private theorem box5620_13_gram147_run : box5620_13_gram146_left.bind (run row5620Orientation.signs 40 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a6978396819476936093907390639843439140919031) = box5620_13_gram147_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a6978396819476936093907390639843439140919031 box5620_13_gram147_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a69783968194 box5620_13_gram147_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291 box5620_13_gram147_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x3210219432844283824342914321213032978396928672a57293428398417590 box5620_13_gram147_run24_eq (box5620_13_gram147_run32_eq))))

def box5620_13_gram147 : Tree 12 := .close 40 0x3210219432844283824342914321213032978396928672a5729342839841759081303210804395a280625062a2918291429140914290219065a7a6978396819476936093907390639843439140919031
private theorem box5620_13_gram147_checked : box5620_13_gram147.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram146_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram147_run (by decide +kernel)

private def box5620_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram146_right.bind (run row5620Orientation.signs 8 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261759021904230a3973296619340919031))).map Grid.toRows)
private def box5620_13_gram148_run0 : Option (Grid 12) := box5620_13_gram148_run0Rows.map Grid.ofRows
private theorem box5620_13_gram148_run0_eq : (box5620_13_gram146_right.bind (run row5620Orientation.signs 8 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261759021904230a3973296619340919031)) = box5620_13_gram148_run0 := by decide +kernel

private def box5620_13_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram148_run0.bind (run row5620Orientation.signs 8 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261))).map Grid.toRows)
private def box5620_13_gram148_run8 : Option (Grid 12) := box5620_13_gram148_run8Rows.map Grid.ofRows
private theorem box5620_13_gram148_run8_eq : (box5620_13_gram148_run0.bind (run row5620Orientation.signs 8 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261)) = box5620_13_gram148_run8 := by decide +kernel

private def box5620_13_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram148_run8.bind (run row5620Orientation.signs 8 0x328442838243429192614321213032103297839672a5a295a293))).map Grid.toRows)
private def box5620_13_gram148_run16 : Option (Grid 12) := box5620_13_gram148_run16Rows.map Grid.ofRows
private theorem box5620_13_gram148_run16_eq : (box5620_13_gram148_run8.bind (run row5620Orientation.signs 8 0x328442838243429192614321213032103297839672a5a295a293)) = box5620_13_gram148_run16 := by decide +kernel

private def box5620_13_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram148_run16.bind (run row5620Orientation.signs 5 0x32844283824342919261))).map Grid.toRows)
private def box5620_13_gram148_run24 : Option (Grid 12) := box5620_13_gram148_run24Rows.map Grid.ofRows
private theorem box5620_13_gram148_run24_eq : (box5620_13_gram148_run16.bind (run row5620Orientation.signs 5 0x32844283824342919261)) = box5620_13_gram148_run24 := by decide +kernel

private theorem box5620_13_gram148_run : box5620_13_gram146_right.bind (run row5620Orientation.signs 29 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261759021904230a3973296619340919031) = box5620_13_gram148_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261759021904230a3973296619340919031 box5620_13_gram148_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261 box5620_13_gram148_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x328442838243429192614321213032103297839672a5a295a293 box5620_13_gram148_run16_eq (box5620_13_gram148_run24_eq)))

def box5620_13_gram148 : Tree 12 := .close 29 0x328442838243429192614321213032103297839672a5a295a29372934283824395a29832a29142919261759021904230a3973296619340919031
private theorem box5620_13_gram148_checked : box5620_13_gram148.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram146_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram148_run (by decide +kernel)

def box5620_13_gram146 : Tree 12 := .split 7 0x95a2a29595a2a29595a24391a291 3 9 (-139731661968258) box5620_13_gram147 box5620_13_gram148
private theorem box5620_13_gram146_checked : box5620_13_gram146.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram145_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram146_run box5620_13_gram146_left_eq box5620_13_gram146_right_eq box5620_13_gram147_checked box5620_13_gram148_checked

private def box5620_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram145_right.bind (run row5620Orientation.signs 8 0x32102194928432844291984198214321813021308396329692868294819442838062983282914291984142308130839681948043806243918291809140919841))).map Grid.toRows)
private def box5620_13_gram149_run0 : Option (Grid 12) := box5620_13_gram149_run0Rows.map Grid.ofRows
private theorem box5620_13_gram149_run0_eq : (box5620_13_gram145_right.bind (run row5620Orientation.signs 8 0x32102194928432844291984198214321813021308396329692868294819442838062983282914291984142308130839681948043806243918291809140919841)) = box5620_13_gram149_run0 := by decide +kernel

private def box5620_13_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram149_run0.bind (run row5620Orientation.signs 8 0x321021949284328442919841982143218130213083963296928682948194428380629832829142919841423081308396))).map Grid.toRows)
private def box5620_13_gram149_run8 : Option (Grid 12) := box5620_13_gram149_run8Rows.map Grid.ofRows
private theorem box5620_13_gram149_run8_eq : (box5620_13_gram149_run0.bind (run row5620Orientation.signs 8 0x321021949284328442919841982143218130213083963296928682948194428380629832829142919841423081308396)) = box5620_13_gram149_run8 := by decide +kernel

private def box5620_13_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram149_run8.bind (run row5620Orientation.signs 8 0x3210219492843284429198419821432181302130839632969286829481944283))).map Grid.toRows)
private def box5620_13_gram149_run16 : Option (Grid 12) := box5620_13_gram149_run16Rows.map Grid.ofRows
private theorem box5620_13_gram149_run16_eq : (box5620_13_gram149_run8.bind (run row5620Orientation.signs 8 0x3210219492843284429198419821432181302130839632969286829481944283)) = box5620_13_gram149_run16 := by decide +kernel

private def box5620_13_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram149_run16.bind (run row5620Orientation.signs 8 0x32102194928432844291984198214321))).map Grid.toRows)
private def box5620_13_gram149_run24 : Option (Grid 12) := box5620_13_gram149_run24Rows.map Grid.ofRows
private theorem box5620_13_gram149_run24_eq : (box5620_13_gram149_run16.bind (run row5620Orientation.signs 8 0x32102194928432844291984198214321)) = box5620_13_gram149_run24 := by decide +kernel

private theorem box5620_13_gram149_run : box5620_13_gram145_right.bind (run row5620Orientation.signs 32 0x32102194928432844291984198214321813021308396329692868294819442838062983282914291984142308130839681948043806243918291809140919841) = box5620_13_gram149_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x32102194928432844291984198214321813021308396329692868294819442838062983282914291984142308130839681948043806243918291809140919841 box5620_13_gram149_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x321021949284328442919841982143218130213083963296928682948194428380629832829142919841423081308396 box5620_13_gram149_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x3210219492843284429198419821432181302130839632969286829481944283 box5620_13_gram149_run16_eq (box5620_13_gram149_run24_eq)))

def box5620_13_gram149 : Tree 12 := .close 32 0x32102194928432844291984198214321813021308396329692868294819442838062983282914291984142308130839681948043806243918291809140919841
private theorem box5620_13_gram149_checked : box5620_13_gram149.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram145_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram149_run (by decide +kernel)

def box5620_13_gram145 : Tree 12 := .split 3 0xa1737163a397 1 9 (57627788363715) box5620_13_gram146 box5620_13_gram149
private theorem box5620_13_gram145_checked : box5620_13_gram145.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram144_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram145_run box5620_13_gram145_left_eq box5620_13_gram145_right_eq box5620_13_gram146_checked box5620_13_gram149_checked

private def box5620_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram144_right.bind (run row5620Orientation.signs 2 0x42309073))).map Grid.toRows)
private def box5620_13_gram150_run0 : Option (Grid 12) := box5620_13_gram150_run0Rows.map Grid.ofRows
private theorem box5620_13_gram150_run0_eq : (box5620_13_gram144_right.bind (run row5620Orientation.signs 2 0x42309073)) = box5620_13_gram150_run0 := by decide +kernel

private theorem box5620_13_gram150_run : box5620_13_gram144_right.bind (run row5620Orientation.signs 2 0x42309073) = box5620_13_gram150_run0 :=
  box5620_13_gram150_run0_eq

private def box5620_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram150_run0 0 0 1 9 (57627788363715) false).map Grid.toRows)
private def box5620_13_gram150_left : Option (Grid 12) := box5620_13_gram150_leftRows.map Grid.ofRows
private theorem box5620_13_gram150_left_eq : splitChild? row5620Orientation.signs box5620_13_gram150_run0 0 0 1 9 (57627788363715) false = box5620_13_gram150_left := by decide +kernel

private def box5620_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram150_run0 0 0 1 9 (57627788363715) true).map Grid.toRows)
private def box5620_13_gram150_right : Option (Grid 12) := box5620_13_gram150_rightRows.map Grid.ofRows
private theorem box5620_13_gram150_right_eq : splitChild? row5620Orientation.signs box5620_13_gram150_run0 0 0 1 9 (57627788363715) true = box5620_13_gram150_right := by decide +kernel

private def box5620_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram150_left.bind (run row5620Orientation.signs 8 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286829480629832429198418130213083963296928682948194806298418294428381628294429142308043439180914091))).map Grid.toRows)
private def box5620_13_gram151_run0 : Option (Grid 12) := box5620_13_gram151_run0Rows.map Grid.ofRows
private theorem box5620_13_gram151_run0_eq : (box5620_13_gram150_left.bind (run row5620Orientation.signs 8 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286829480629832429198418130213083963296928682948194806298418294428381628294429142308043439180914091)) = box5620_13_gram151_run0 := by decide +kernel

private def box5620_13_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram151_run0.bind (run row5620Orientation.signs 8 0x321021943284428342914321213032108396329692868294428398324291984143218130213032108396329692868294806298324291984181302130839632969286829481948062984182944283))).map Grid.toRows)
private def box5620_13_gram151_run8 : Option (Grid 12) := box5620_13_gram151_run8Rows.map Grid.ofRows
private theorem box5620_13_gram151_run8_eq : (box5620_13_gram151_run0.bind (run row5620Orientation.signs 8 0x321021943284428342914321213032108396329692868294428398324291984143218130213032108396329692868294806298324291984181302130839632969286829481948062984182944283)) = box5620_13_gram151_run8 := by decide +kernel

private def box5620_13_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram151_run8.bind (run row5620Orientation.signs 8 0x3210219432844283429143212130321083963296928682944283983242919841432181302130321083963296928682948062983242919841813021308396))).map Grid.toRows)
private def box5620_13_gram151_run16 : Option (Grid 12) := box5620_13_gram151_run16Rows.map Grid.ofRows
private theorem box5620_13_gram151_run16_eq : (box5620_13_gram151_run8.bind (run row5620Orientation.signs 8 0x3210219432844283429143212130321083963296928682944283983242919841432181302130321083963296928682948062983242919841813021308396)) = box5620_13_gram151_run16 := by decide +kernel

private def box5620_13_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram151_run16.bind (run row5620Orientation.signs 8 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286))).map Grid.toRows)
private def box5620_13_gram151_run24 : Option (Grid 12) := box5620_13_gram151_run24Rows.map Grid.ofRows
private theorem box5620_13_gram151_run24_eq : (box5620_13_gram151_run16.bind (run row5620Orientation.signs 8 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286)) = box5620_13_gram151_run24 := by decide +kernel

private def box5620_13_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram151_run24.bind (run row5620Orientation.signs 8 0x321021943284428342914321213032108396329692868294428398324291))).map Grid.toRows)
private def box5620_13_gram151_run32 : Option (Grid 12) := box5620_13_gram151_run32Rows.map Grid.ofRows
private theorem box5620_13_gram151_run32_eq : (box5620_13_gram151_run24.bind (run row5620Orientation.signs 8 0x321021943284428342914321213032108396329692868294428398324291)) = box5620_13_gram151_run32 := by decide +kernel

private def box5620_13_gram151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram151_run32.bind (run row5620Orientation.signs 7 0x3210219432844283429143212130))).map Grid.toRows)
private def box5620_13_gram151_run40 : Option (Grid 12) := box5620_13_gram151_run40Rows.map Grid.ofRows
private theorem box5620_13_gram151_run40_eq : (box5620_13_gram151_run32.bind (run row5620Orientation.signs 7 0x3210219432844283429143212130)) = box5620_13_gram151_run40 := by decide +kernel

private theorem box5620_13_gram151_run : box5620_13_gram150_left.bind (run row5620Orientation.signs 47 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286829480629832429198418130213083963296928682948194806298418294428381628294429142308043439180914091) = box5620_13_gram151_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286829480629832429198418130213083963296928682948194806298418294428381628294429142308043439180914091 box5620_13_gram151_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x321021943284428342914321213032108396329692868294428398324291984143218130213032108396329692868294806298324291984181302130839632969286829481948062984182944283 box5620_13_gram151_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x3210219432844283429143212130321083963296928682944283983242919841432181302130321083963296928682948062983242919841813021308396 box5620_13_gram151_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286 box5620_13_gram151_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x321021943284428342914321213032108396329692868294428398324291 box5620_13_gram151_run32_eq (box5620_13_gram151_run40_eq)))))

def box5620_13_gram151 : Tree 12 := .close 47 0x32102194328442834291432121303210839632969286829442839832429198414321813021303210839632969286829480629832429198418130213083963296928682948194806298418294428381628294429142308043439180914091
private theorem box5620_13_gram151_checked : box5620_13_gram151.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram150_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram151_run (by decide +kernel)

private def box5620_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram150_right.bind (run row5620Orientation.signs 8 0x3210329692862194928442834291984181302130839632969286806298328291984181308194804380624391829180914091))).map Grid.toRows)
private def box5620_13_gram152_run0 : Option (Grid 12) := box5620_13_gram152_run0Rows.map Grid.ofRows
private theorem box5620_13_gram152_run0_eq : (box5620_13_gram150_right.bind (run row5620Orientation.signs 8 0x3210329692862194928442834291984181302130839632969286806298328291984181308194804380624391829180914091)) = box5620_13_gram152_run0 := by decide +kernel

private def box5620_13_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram152_run0.bind (run row5620Orientation.signs 8 0x32103296928621949284428342919841813021308396329692868062983282919841))).map Grid.toRows)
private def box5620_13_gram152_run8 : Option (Grid 12) := box5620_13_gram152_run8Rows.map Grid.ofRows
private theorem box5620_13_gram152_run8_eq : (box5620_13_gram152_run0.bind (run row5620Orientation.signs 8 0x32103296928621949284428342919841813021308396329692868062983282919841)) = box5620_13_gram152_run8 := by decide +kernel

private def box5620_13_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram152_run8.bind (run row5620Orientation.signs 8 0x321032969286219492844283429198418130))).map Grid.toRows)
private def box5620_13_gram152_run16 : Option (Grid 12) := box5620_13_gram152_run16Rows.map Grid.ofRows
private theorem box5620_13_gram152_run16_eq : (box5620_13_gram152_run8.bind (run row5620Orientation.signs 8 0x321032969286219492844283429198418130)) = box5620_13_gram152_run16 := by decide +kernel

private def box5620_13_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram152_run16.bind (run row5620Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5620_13_gram152_run24 : Option (Grid 12) := box5620_13_gram152_run24Rows.map Grid.ofRows
private theorem box5620_13_gram152_run24_eq : (box5620_13_gram152_run16.bind (run row5620Orientation.signs 1 0x3210)) = box5620_13_gram152_run24 := by decide +kernel

private theorem box5620_13_gram152_run : box5620_13_gram150_right.bind (run row5620Orientation.signs 25 0x3210329692862194928442834291984181302130839632969286806298328291984181308194804380624391829180914091) = box5620_13_gram152_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3210329692862194928442834291984181302130839632969286806298328291984181308194804380624391829180914091 box5620_13_gram152_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x32103296928621949284428342919841813021308396329692868062983282919841 box5620_13_gram152_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x321032969286219492844283429198418130 box5620_13_gram152_run16_eq (box5620_13_gram152_run24_eq)))

def box5620_13_gram152 : Tree 12 := .close 25 0x3210329692862194928442834291984181302130839632969286806298328291984181308194804380624391829180914091
private theorem box5620_13_gram152_checked : box5620_13_gram152.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram150_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram152_run (by decide +kernel)

def box5620_13_gram150 : Tree 12 := .split 2 0x42309073 1 9 (57627788363715) box5620_13_gram151 box5620_13_gram152
private theorem box5620_13_gram150_checked : box5620_13_gram150.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram144_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram150_run box5620_13_gram150_left_eq box5620_13_gram150_right_eq box5620_13_gram151_checked box5620_13_gram152_checked

def box5620_13_gram144 : Tree 12 := .split 15 0x816282935062603280312130321021303210213032104290213032969063 7 9 (-84331571393968) box5620_13_gram145 box5620_13_gram150
private theorem box5620_13_gram144_checked : box5620_13_gram144.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram144_run box5620_13_gram144_left_eq box5620_13_gram144_right_eq box5620_13_gram145_checked box5620_13_gram150_checked

def box5620_13_gram142 : Tree 12 := .split 3 0x819443914091 3 9 (-149621422520732) box5620_13_gram143 box5620_13_gram144
private theorem box5620_13_gram142_checked : box5620_13_gram142.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram134_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram142_run box5620_13_gram142_left_eq box5620_13_gram142_right_eq box5620_13_gram143_checked box5620_13_gram144_checked

def box5620_13_gram134 : Tree 12 := .split 2 0x76939073 1 9 (47645956276586) box5620_13_gram135 box5620_13_gram142
theorem box5620_13_gram134_checked : box5620_13_gram134.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram110_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram134_run box5620_13_gram134_left_eq box5620_13_gram134_right_eq box5620_13_gram135_checked box5620_13_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

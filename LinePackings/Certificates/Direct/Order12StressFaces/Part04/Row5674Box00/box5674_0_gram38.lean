module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box00.Bounds

/-! # Gram checks for row 5674 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram0_right.bind (run row5674Orientation.signs 8 0x5062603232107230213032109162326121303210326121303210326121303210))).map Grid.toRows)
private def box5674_0_gram38_run0 : Option (Grid 12) := box5674_0_gram38_run0Rows.map Grid.ofRows
private theorem box5674_0_gram38_run0_eq : (box5674_0_gram0_right.bind (run row5674Orientation.signs 8 0x5062603232107230213032109162326121303210326121303210326121303210)) = box5674_0_gram38_run0 := by decide +kernel

private def box5674_0_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram38_run0.bind (run row5674Orientation.signs 8 0x50626032321072302130321091623261))).map Grid.toRows)
private def box5674_0_gram38_run8 : Option (Grid 12) := box5674_0_gram38_run8Rows.map Grid.ofRows
private theorem box5674_0_gram38_run8_eq : (box5674_0_gram38_run0.bind (run row5674Orientation.signs 8 0x50626032321072302130321091623261)) = box5674_0_gram38_run8 := by decide +kernel

private theorem box5674_0_gram38_run : box5674_0_gram0_right.bind (run row5674Orientation.signs 16 0x5062603232107230213032109162326121303210326121303210326121303210) = box5674_0_gram38_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x5062603232107230213032109162326121303210326121303210326121303210 box5674_0_gram38_run0_eq (box5674_0_gram38_run8_eq)

private def box5674_0_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram38_run8 0 0 1 9 (104174294742136) false).map Grid.toRows)
private def box5674_0_gram38_left : Option (Grid 12) := box5674_0_gram38_leftRows.map Grid.ofRows
private theorem box5674_0_gram38_left_eq : splitChild? row5674Orientation.signs box5674_0_gram38_run8 0 0 1 9 (104174294742136) false = box5674_0_gram38_left := by decide +kernel

private def box5674_0_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram38_run8 0 0 1 9 (104174294742136) true).map Grid.toRows)
private def box5674_0_gram38_right : Option (Grid 12) := box5674_0_gram38_rightRows.map Grid.ofRows
private theorem box5674_0_gram38_right_eq : splitChild? row5674Orientation.signs box5674_0_gram38_run8 0 0 1 9 (104174294742136) true = box5674_0_gram38_right := by decide +kernel

private theorem box5674_0_gram39_run : box5674_0_gram38_left.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram38_left :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram38_left

private def box5674_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram38_left 0 0 3 9 (-131604161701542) false).map Grid.toRows)
private def box5674_0_gram39_left : Option (Grid 12) := box5674_0_gram39_leftRows.map Grid.ofRows
private theorem box5674_0_gram39_left_eq : splitChild? row5674Orientation.signs box5674_0_gram38_left 0 0 3 9 (-131604161701542) false = box5674_0_gram39_left := by decide +kernel

private def box5674_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram38_left 0 0 3 9 (-131604161701542) true).map Grid.toRows)
private def box5674_0_gram39_right : Option (Grid 12) := box5674_0_gram39_rightRows.map Grid.ofRows
private theorem box5674_0_gram39_right_eq : splitChild? row5674Orientation.signs box5674_0_gram38_left 0 0 3 9 (-131604161701542) true = box5674_0_gram39_right := by decide +kernel

private def box5674_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram39_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_0_gram40_run0 : Option (Grid 12) := box5674_0_gram40_run0Rows.map Grid.ofRows
private theorem box5674_0_gram40_run0_eq : (box5674_0_gram39_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_0_gram40_run0 := by decide +kernel

private theorem box5674_0_gram40_run : box5674_0_gram39_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_0_gram40_run0 :=
  box5674_0_gram40_run0_eq

private def box5674_0_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram40_run0 0 0 7 9 (-63515174189331) false).map Grid.toRows)
private def box5674_0_gram40_left : Option (Grid 12) := box5674_0_gram40_leftRows.map Grid.ofRows
private theorem box5674_0_gram40_left_eq : splitChild? row5674Orientation.signs box5674_0_gram40_run0 0 0 7 9 (-63515174189331) false = box5674_0_gram40_left := by decide +kernel

private def box5674_0_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram40_run0 0 0 7 9 (-63515174189331) true).map Grid.toRows)
private def box5674_0_gram40_right : Option (Grid 12) := box5674_0_gram40_rightRows.map Grid.ofRows
private theorem box5674_0_gram40_right_eq : splitChild? row5674Orientation.signs box5674_0_gram40_run0 0 0 7 9 (-63515174189331) true = box5674_0_gram40_right := by decide +kernel

private def box5674_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram40_left.bind (run row5674Orientation.signs 2 0xa3977693))).map Grid.toRows)
private def box5674_0_gram41_run0 : Option (Grid 12) := box5674_0_gram41_run0Rows.map Grid.ofRows
private theorem box5674_0_gram41_run0_eq : (box5674_0_gram40_left.bind (run row5674Orientation.signs 2 0xa3977693)) = box5674_0_gram41_run0 := by decide +kernel

private theorem box5674_0_gram41_run : box5674_0_gram40_left.bind (run row5674Orientation.signs 2 0xa3977693) = box5674_0_gram41_run0 :=
  box5674_0_gram41_run0_eq

private def box5674_0_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram41_run0 0 0 1 9 (58892086408023) false).map Grid.toRows)
private def box5674_0_gram41_left : Option (Grid 12) := box5674_0_gram41_leftRows.map Grid.ofRows
private theorem box5674_0_gram41_left_eq : splitChild? row5674Orientation.signs box5674_0_gram41_run0 0 0 1 9 (58892086408023) false = box5674_0_gram41_left := by decide +kernel

private def box5674_0_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram41_run0 0 0 1 9 (58892086408023) true).map Grid.toRows)
private def box5674_0_gram41_right : Option (Grid 12) := box5674_0_gram41_rightRows.map Grid.ofRows
private theorem box5674_0_gram41_right_eq : splitChild? row5674Orientation.signs box5674_0_gram41_run0 0 0 1 9 (58892086408023) true = box5674_0_gram41_right := by decide +kernel

private def box5674_0_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram41_left.bind (run row5674Orientation.signs 5 0xa6977196a17376917196))).map Grid.toRows)
private def box5674_0_gram42_run0 : Option (Grid 12) := box5674_0_gram42_run0Rows.map Grid.ofRows
private theorem box5674_0_gram42_run0_eq : (box5674_0_gram41_left.bind (run row5674Orientation.signs 5 0xa6977196a17376917196)) = box5674_0_gram42_run0 := by decide +kernel

private theorem box5674_0_gram42_run : box5674_0_gram41_left.bind (run row5674Orientation.signs 5 0xa6977196a17376917196) = box5674_0_gram42_run0 :=
  box5674_0_gram42_run0_eq

private def box5674_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram42_run0 0 0 3 9 (-167880740373494) false).map Grid.toRows)
private def box5674_0_gram42_left : Option (Grid 12) := box5674_0_gram42_leftRows.map Grid.ofRows
private theorem box5674_0_gram42_left_eq : splitChild? row5674Orientation.signs box5674_0_gram42_run0 0 0 3 9 (-167880740373494) false = box5674_0_gram42_left := by decide +kernel

private def box5674_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram42_run0 0 0 3 9 (-167880740373494) true).map Grid.toRows)
private def box5674_0_gram42_right : Option (Grid 12) := box5674_0_gram42_rightRows.map Grid.ofRows
private theorem box5674_0_gram42_right_eq : splitChild? row5674Orientation.signs box5674_0_gram42_run0 0 0 3 9 (-167880740373494) true = box5674_0_gram42_right := by decide +kernel

private def box5674_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram42_left.bind (run row5674Orientation.signs 8 0x72a57590a29595a2a297a29192617290a17690767693907397639063))).map Grid.toRows)
private def box5674_0_gram43_run0 : Option (Grid 12) := box5674_0_gram43_run0Rows.map Grid.ofRows
private theorem box5674_0_gram43_run0_eq : (box5674_0_gram42_left.bind (run row5674Orientation.signs 8 0x72a57590a29595a2a297a29192617290a17690767693907397639063)) = box5674_0_gram43_run0 := by decide +kernel

private def box5674_0_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram43_run0.bind (run row5674Orientation.signs 6 0x72a57590a29595a2a297a291))).map Grid.toRows)
private def box5674_0_gram43_run8 : Option (Grid 12) := box5674_0_gram43_run8Rows.map Grid.ofRows
private theorem box5674_0_gram43_run8_eq : (box5674_0_gram43_run0.bind (run row5674Orientation.signs 6 0x72a57590a29595a2a297a291)) = box5674_0_gram43_run8 := by decide +kernel

private theorem box5674_0_gram43_run : box5674_0_gram42_left.bind (run row5674Orientation.signs 14 0x72a57590a29595a2a297a29192617290a17690767693907397639063) = box5674_0_gram43_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x72a57590a29595a2a297a29192617290a17690767693907397639063 box5674_0_gram43_run0_eq (box5674_0_gram43_run8_eq)

def box5674_0_gram43 : Tree 12 := .close 14 0x72a57590a29595a2a297a29192617290a17690767693907397639063
private theorem box5674_0_gram43_checked : box5674_0_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram43_run (by decide +kernel)

private def box5674_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram42_right.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063))).map Grid.toRows)
private def box5674_0_gram44_run0 : Option (Grid 12) := box5674_0_gram44_run0Rows.map Grid.ofRows
private theorem box5674_0_gram44_run0_eq : (box5674_0_gram42_right.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063)) = box5674_0_gram44_run0 := by decide +kernel

private def box5674_0_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram44_run0.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a295))).map Grid.toRows)
private def box5674_0_gram44_run8 : Option (Grid 12) := box5674_0_gram44_run8Rows.map Grid.ofRows
private theorem box5674_0_gram44_run8_eq : (box5674_0_gram44_run0.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a295)) = box5674_0_gram44_run8 := by decide +kernel

private def box5674_0_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram44_run8.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2))).map Grid.toRows)
private def box5674_0_gram44_run16 : Option (Grid 12) := box5674_0_gram44_run16Rows.map Grid.ofRows
private theorem box5674_0_gram44_run16_eq : (box5674_0_gram44_run8.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2)) = box5674_0_gram44_run16 := by decide +kernel

private def box5674_0_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram44_run16.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032))).map Grid.toRows)
private def box5674_0_gram44_run24 : Option (Grid 12) := box5674_0_gram44_run24Rows.map Grid.ofRows
private theorem box5674_0_gram44_run24_eq : (box5674_0_gram44_run16.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032)) = box5674_0_gram44_run24 := by decide +kernel

private def box5674_0_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram44_run24.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5))).map Grid.toRows)
private def box5674_0_gram44_run32 : Option (Grid 12) := box5674_0_gram44_run32Rows.map Grid.ofRows
private theorem box5674_0_gram44_run32_eq : (box5674_0_gram44_run24.bind (run row5674Orientation.signs 8 0x3092937290729732926197217290927021303210329772a5)) = box5674_0_gram44_run32 := by decide +kernel

private def box5674_0_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram44_run32.bind (run row5674Orientation.signs 4 0x3092937290729732))).map Grid.toRows)
private def box5674_0_gram44_run40 : Option (Grid 12) := box5674_0_gram44_run40Rows.map Grid.ofRows
private theorem box5674_0_gram44_run40_eq : (box5674_0_gram44_run32.bind (run row5674Orientation.signs 4 0x3092937290729732)) = box5674_0_gram44_run40 := by decide +kernel

private theorem box5674_0_gram44_run : box5674_0_gram42_right.bind (run row5674Orientation.signs 44 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063) = box5674_0_gram44_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063 box5674_0_gram44_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a295 box5674_0_gram44_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2 box5674_0_gram44_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032 box5674_0_gram44_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x3092937290729732926197217290927021303210329772a5 box5674_0_gram44_run32_eq (box5674_0_gram44_run40_eq)))))

def box5674_0_gram44 : Tree 12 := .close 44 0x3092937290729732926197217290927021303210329772a5a29595a2a2917590a17695a250626032a691a291926121903210a176a29595a2a691a2919261326172902190a176a29595a2a29192612190a697a17676939063
private theorem box5674_0_gram44_checked : box5674_0_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram42_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram44_run (by decide +kernel)

def box5674_0_gram42 : Tree 12 := .split 5 0xa6977196a17376917196 3 9 (-167880740373494) box5674_0_gram43 box5674_0_gram44
private theorem box5674_0_gram42_checked : box5674_0_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram41_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram42_run box5674_0_gram42_left_eq box5674_0_gram42_right_eq box5674_0_gram43_checked box5674_0_gram44_checked

private theorem box5674_0_gram45_run : box5674_0_gram41_right.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram41_right :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram41_right

private def box5674_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram41_right 0 0 3 9 (-160120705097159) false).map Grid.toRows)
private def box5674_0_gram45_left : Option (Grid 12) := box5674_0_gram45_leftRows.map Grid.ofRows
private theorem box5674_0_gram45_left_eq : splitChild? row5674Orientation.signs box5674_0_gram41_right 0 0 3 9 (-160120705097159) false = box5674_0_gram45_left := by decide +kernel

private def box5674_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram41_right 0 0 3 9 (-160120705097159) true).map Grid.toRows)
private def box5674_0_gram45_right : Option (Grid 12) := box5674_0_gram45_rightRows.map Grid.ofRows
private theorem box5674_0_gram45_right_eq : splitChild? row5674Orientation.signs box5674_0_gram41_right 0 0 3 9 (-160120705097159) true = box5674_0_gram45_right := by decide +kernel

private def box5674_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram45_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_0_gram46_run0 : Option (Grid 12) := box5674_0_gram46_run0Rows.map Grid.ofRows
private theorem box5674_0_gram46_run0_eq : (box5674_0_gram45_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_0_gram46_run0 := by decide +kernel

private theorem box5674_0_gram46_run : box5674_0_gram45_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_0_gram46_run0 :=
  box5674_0_gram46_run0_eq

def box5674_0_gram46 : Tree 12 := .close 1 0x9031
private theorem box5674_0_gram46_checked : box5674_0_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram46_run (by decide +kernel)

private def box5674_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram45_right.bind (run row5674Orientation.signs 8 0xb932b073b263b062b796b396b9324290b263716343914091b396769391739063b932))).map Grid.toRows)
private def box5674_0_gram47_run0 : Option (Grid 12) := box5674_0_gram47_run0Rows.map Grid.ofRows
private theorem box5674_0_gram47_run0_eq : (box5674_0_gram45_right.bind (run row5674Orientation.signs 8 0xb932b073b263b062b796b396b9324290b263716343914091b396769391739063b932)) = box5674_0_gram47_run0 := by decide +kernel

private def box5674_0_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram47_run0.bind (run row5674Orientation.signs 8 0xb932b073b263b062b796b396b9324290b263))).map Grid.toRows)
private def box5674_0_gram47_run8 : Option (Grid 12) := box5674_0_gram47_run8Rows.map Grid.ofRows
private theorem box5674_0_gram47_run8_eq : (box5674_0_gram47_run0.bind (run row5674Orientation.signs 8 0xb932b073b263b062b796b396b9324290b263)) = box5674_0_gram47_run8 := by decide +kernel

private def box5674_0_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram47_run8.bind (run row5674Orientation.signs 1 0xb932))).map Grid.toRows)
private def box5674_0_gram47_run16 : Option (Grid 12) := box5674_0_gram47_run16Rows.map Grid.ofRows
private theorem box5674_0_gram47_run16_eq : (box5674_0_gram47_run8.bind (run row5674Orientation.signs 1 0xb932)) = box5674_0_gram47_run16 := by decide +kernel

private theorem box5674_0_gram47_run : box5674_0_gram45_right.bind (run row5674Orientation.signs 17 0xb932b073b263b062b796b396b9324290b263716343914091b396769391739063b932) = box5674_0_gram47_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb932b073b263b062b796b396b9324290b263716343914091b396769391739063b932 box5674_0_gram47_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb932b073b263b062b796b396b9324290b263 box5674_0_gram47_run8_eq (box5674_0_gram47_run16_eq))

private def box5674_0_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram47_run16 0 0 7 9 (-86199386374505) false).map Grid.toRows)
private def box5674_0_gram47_left : Option (Grid 12) := box5674_0_gram47_leftRows.map Grid.ofRows
private theorem box5674_0_gram47_left_eq : splitChild? row5674Orientation.signs box5674_0_gram47_run16 0 0 7 9 (-86199386374505) false = box5674_0_gram47_left := by decide +kernel

private def box5674_0_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram47_run16 0 0 7 9 (-86199386374505) true).map Grid.toRows)
private def box5674_0_gram47_right : Option (Grid 12) := box5674_0_gram47_rightRows.map Grid.ofRows
private theorem box5674_0_gram47_right_eq : splitChild? row5674Orientation.signs box5674_0_gram47_run16 0 0 7 9 (-86199386374505) true = box5674_0_gram47_right := by decide +kernel

private def box5674_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram47_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a243914091a297b796769372939173b062))).map Grid.toRows)
private def box5674_0_gram48_run0 : Option (Grid 12) := box5674_0_gram48_run0Rows.map Grid.ofRows
private theorem box5674_0_gram48_run0_eq : (box5674_0_gram47_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a243914091a297b796769372939173b062)) = box5674_0_gram48_run0 := by decide +kernel

private def box5674_0_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram48_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a2))).map Grid.toRows)
private def box5674_0_gram48_run8 : Option (Grid 12) := box5674_0_gram48_run8Rows.map Grid.ofRows
private theorem box5674_0_gram48_run8_eq : (box5674_0_gram48_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a2)) = box5674_0_gram48_run8 := by decide +kernel

private def box5674_0_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram48_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a295))).map Grid.toRows)
private def box5674_0_gram48_run16 : Option (Grid 12) := box5674_0_gram48_run16Rows.map Grid.ofRows
private theorem box5674_0_gram48_run16_eq : (box5674_0_gram48_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a295)) = box5674_0_gram48_run16 := by decide +kernel

private def box5674_0_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram48_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297))).map Grid.toRows)
private def box5674_0_gram48_run24 : Option (Grid 12) := box5674_0_gram48_run24Rows.map Grid.ofRows
private theorem box5674_0_gram48_run24_eq : (box5674_0_gram48_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5b18481747192b29175902130a297)) = box5674_0_gram48_run24 := by decide +kernel

private def box5674_0_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram48_run24.bind (run row5674Orientation.signs 3 0x3210329721b6))).map Grid.toRows)
private def box5674_0_gram48_run32 : Option (Grid 12) := box5674_0_gram48_run32Rows.map Grid.ofRows
private theorem box5674_0_gram48_run32_eq : (box5674_0_gram48_run24.bind (run row5674Orientation.signs 3 0x3210329721b6)) = box5674_0_gram48_run32 := by decide +kernel

private theorem box5674_0_gram48_run : box5674_0_gram47_left.bind (run row5674Orientation.signs 35 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a243914091a297b796769372939173b062) = box5674_0_gram48_run32 :=
  run_from_eq row5674Orientation.signs 8 27 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a243914091a297b796769372939173b062 box5674_0_gram48_run0_eq (run_from_eq row5674Orientation.signs 8 19 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a2 box5674_0_gram48_run8_eq (run_from_eq row5674Orientation.signs 8 11 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a295 box5674_0_gram48_run16_eq (run_from_eq row5674Orientation.signs 8 3 0x3210329721b672a5b18481747192b29175902130a297 box5674_0_gram48_run24_eq (box5674_0_gram48_run32_eq))))

def box5674_0_gram48 : Tree 12 := .close 35 0x3210329721b672a5b18481747192b29175902130a297329772a5b184817495a2759074b8a29595a27490b430a29772a5a295b07395a243914091a297b796769372939173b062
private theorem box5674_0_gram48_checked : box5674_0_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram47_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram48_run (by decide +kernel)

private def box5674_0_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram47_right.bind (run row5674Orientation.signs 8 0x42b3b243b430431042104097b48742914091749074b8b79676939073b430))).map Grid.toRows)
private def box5674_0_gram49_run0 : Option (Grid 12) := box5674_0_gram49_run0Rows.map Grid.ofRows
private theorem box5674_0_gram49_run0_eq : (box5674_0_gram47_right.bind (run row5674Orientation.signs 8 0x42b3b243b430431042104097b48742914091749074b8b79676939073b430)) = box5674_0_gram49_run0 := by decide +kernel

private def box5674_0_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram49_run0.bind (run row5674Orientation.signs 7 0x42b3b243b430431042104097b487))).map Grid.toRows)
private def box5674_0_gram49_run8 : Option (Grid 12) := box5674_0_gram49_run8Rows.map Grid.ofRows
private theorem box5674_0_gram49_run8_eq : (box5674_0_gram49_run0.bind (run row5674Orientation.signs 7 0x42b3b243b430431042104097b487)) = box5674_0_gram49_run8 := by decide +kernel

private theorem box5674_0_gram49_run : box5674_0_gram47_right.bind (run row5674Orientation.signs 15 0x42b3b243b430431042104097b48742914091749074b8b79676939073b430) = box5674_0_gram49_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x42b3b243b430431042104097b48742914091749074b8b79676939073b430 box5674_0_gram49_run0_eq (box5674_0_gram49_run8_eq)

def box5674_0_gram49 : Tree 12 := .close 15 0x42b3b243b430431042104097b48742914091749074b8b79676939073b430
private theorem box5674_0_gram49_checked : box5674_0_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram47_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram49_run (by decide +kernel)

def box5674_0_gram47 : Tree 12 := .split 17 0xb932b073b263b062b796b396b9324290b263716343914091b396769391739063b932 7 9 (-86199386374505) box5674_0_gram48 box5674_0_gram49
private theorem box5674_0_gram47_checked : box5674_0_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram45_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram47_run box5674_0_gram47_left_eq box5674_0_gram47_right_eq box5674_0_gram48_checked box5674_0_gram49_checked

def box5674_0_gram45 : Tree 12 := .split 0 0x0 3 9 (-160120705097159) box5674_0_gram46 box5674_0_gram47
private theorem box5674_0_gram45_checked : box5674_0_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram41_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram45_run box5674_0_gram45_left_eq box5674_0_gram45_right_eq box5674_0_gram46_checked box5674_0_gram47_checked

def box5674_0_gram41 : Tree 12 := .split 2 0xa3977693 1 9 (58892086408023) box5674_0_gram42 box5674_0_gram45
private theorem box5674_0_gram41_checked : box5674_0_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram40_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram41_run box5674_0_gram41_left_eq box5674_0_gram41_right_eq box5674_0_gram42_checked box5674_0_gram45_checked

private def box5674_0_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram40_right.bind (run row5674Orientation.signs 8 0x5062609791767693a17397639063a3979376769390737192))).map Grid.toRows)
private def box5674_0_gram50_run0 : Option (Grid 12) := box5674_0_gram50_run0Rows.map Grid.ofRows
private theorem box5674_0_gram50_run0_eq : (box5674_0_gram40_right.bind (run row5674Orientation.signs 8 0x5062609791767693a17397639063a3979376769390737192)) = box5674_0_gram50_run0 := by decide +kernel

private def box5674_0_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram50_run0.bind (run row5674Orientation.signs 4 0x5062609791767693))).map Grid.toRows)
private def box5674_0_gram50_run8 : Option (Grid 12) := box5674_0_gram50_run8Rows.map Grid.ofRows
private theorem box5674_0_gram50_run8_eq : (box5674_0_gram50_run0.bind (run row5674Orientation.signs 4 0x5062609791767693)) = box5674_0_gram50_run8 := by decide +kernel

private theorem box5674_0_gram50_run : box5674_0_gram40_right.bind (run row5674Orientation.signs 12 0x5062609791767693a17397639063a3979376769390737192) = box5674_0_gram50_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x5062609791767693a17397639063a3979376769390737192 box5674_0_gram50_run0_eq (box5674_0_gram50_run8_eq)

private def box5674_0_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram50_run8 0 0 1 9 (64248777116291) false).map Grid.toRows)
private def box5674_0_gram50_left : Option (Grid 12) := box5674_0_gram50_leftRows.map Grid.ofRows
private theorem box5674_0_gram50_left_eq : splitChild? row5674Orientation.signs box5674_0_gram50_run8 0 0 1 9 (64248777116291) false = box5674_0_gram50_left := by decide +kernel

private def box5674_0_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram50_run8 0 0 1 9 (64248777116291) true).map Grid.toRows)
private def box5674_0_gram50_right : Option (Grid 12) := box5674_0_gram50_rightRows.map Grid.ofRows
private theorem box5674_0_gram50_right_eq : splitChild? row5674Orientation.signs box5674_0_gram50_run8 0 0 1 9 (64248777116291) true = box5674_0_gram50_right := by decide +kernel

private def box5674_0_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram50_left.bind (run row5674Orientation.signs 8 0x72a575907290907695a27691a291976192617190))).map Grid.toRows)
private def box5674_0_gram51_run0 : Option (Grid 12) := box5674_0_gram51_run0Rows.map Grid.ofRows
private theorem box5674_0_gram51_run0_eq : (box5674_0_gram50_left.bind (run row5674Orientation.signs 8 0x72a575907290907695a27691a291976192617190)) = box5674_0_gram51_run0 := by decide +kernel

private def box5674_0_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram51_run0.bind (run row5674Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5674_0_gram51_run8 : Option (Grid 12) := box5674_0_gram51_run8Rows.map Grid.ofRows
private theorem box5674_0_gram51_run8_eq : (box5674_0_gram51_run0.bind (run row5674Orientation.signs 2 0x72a57590)) = box5674_0_gram51_run8 := by decide +kernel

private theorem box5674_0_gram51_run : box5674_0_gram50_left.bind (run row5674Orientation.signs 10 0x72a575907290907695a27691a291976192617190) = box5674_0_gram51_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x72a575907290907695a27691a291976192617190 box5674_0_gram51_run0_eq (box5674_0_gram51_run8_eq)

def box5674_0_gram51 : Tree 12 := .close 10 0x72a575907290907695a27691a291976192617190
private theorem box5674_0_gram51_checked : box5674_0_gram51.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram50_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram51_run (by decide +kernel)

private def box5674_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram50_right.bind (run row5674Orientation.signs 8 0xb276b796649242917290429090767693b932439140919321))).map Grid.toRows)
private def box5674_0_gram52_run0 : Option (Grid 12) := box5674_0_gram52_run0Rows.map Grid.ofRows
private theorem box5674_0_gram52_run0_eq : (box5674_0_gram50_right.bind (run row5674Orientation.signs 8 0xb276b796649242917290429090767693b932439140919321)) = box5674_0_gram52_run0 := by decide +kernel

private def box5674_0_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram52_run0.bind (run row5674Orientation.signs 4 0xb276b79664924291))).map Grid.toRows)
private def box5674_0_gram52_run8 : Option (Grid 12) := box5674_0_gram52_run8Rows.map Grid.ofRows
private theorem box5674_0_gram52_run8_eq : (box5674_0_gram52_run0.bind (run row5674Orientation.signs 4 0xb276b79664924291)) = box5674_0_gram52_run8 := by decide +kernel

private theorem box5674_0_gram52_run : box5674_0_gram50_right.bind (run row5674Orientation.signs 12 0xb276b796649242917290429090767693b932439140919321) = box5674_0_gram52_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0xb276b796649242917290429090767693b932439140919321 box5674_0_gram52_run0_eq (box5674_0_gram52_run8_eq)

private def box5674_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram52_run8 0 0 3 9 (-157693377259143) false).map Grid.toRows)
private def box5674_0_gram52_left : Option (Grid 12) := box5674_0_gram52_leftRows.map Grid.ofRows
private theorem box5674_0_gram52_left_eq : splitChild? row5674Orientation.signs box5674_0_gram52_run8 0 0 3 9 (-157693377259143) false = box5674_0_gram52_left := by decide +kernel

private def box5674_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram52_run8 0 0 3 9 (-157693377259143) true).map Grid.toRows)
private def box5674_0_gram52_right : Option (Grid 12) := box5674_0_gram52_rightRows.map Grid.ofRows
private theorem box5674_0_gram52_right_eq : splitChild? row5674Orientation.signs box5674_0_gram52_run8 0 0 3 9 (-157693377259143) true = box5674_0_gram52_right := by decide +kernel

private def box5674_0_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram52_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_0_gram53_run0 : Option (Grid 12) := box5674_0_gram53_run0Rows.map Grid.ofRows
private theorem box5674_0_gram53_run0_eq : (box5674_0_gram52_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_0_gram53_run0 := by decide +kernel

private theorem box5674_0_gram53_run : box5674_0_gram52_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_0_gram53_run0 :=
  box5674_0_gram53_run0_eq

def box5674_0_gram53 : Tree 12 := .close 1 0x9031
private theorem box5674_0_gram53_checked : box5674_0_gram53.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram52_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram53_run (by decide +kernel)

private def box5674_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram52_right.bind (run row5674Orientation.signs 8 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b39690767693b293b0739763b062b9324091))).map Grid.toRows)
private def box5674_0_gram54_run0 : Option (Grid 12) := box5674_0_gram54_run0Rows.map Grid.ofRows
private theorem box5674_0_gram54_run0_eq : (box5674_0_gram52_right.bind (run row5674Orientation.signs 8 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b39690767693b293b0739763b062b9324091)) = box5674_0_gram54_run0 := by decide +kernel

private def box5674_0_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram54_run0.bind (run row5674Orientation.signs 8 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b396))).map Grid.toRows)
private def box5674_0_gram54_run8 : Option (Grid 12) := box5674_0_gram54_run8Rows.map Grid.ofRows
private theorem box5674_0_gram54_run8_eq : (box5674_0_gram54_run0.bind (run row5674Orientation.signs 8 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b396)) = box5674_0_gram54_run8 := by decide +kernel

private def box5674_0_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram54_run8.bind (run row5674Orientation.signs 7 0xb43040b7b487b796b784b073b062))).map Grid.toRows)
private def box5674_0_gram54_run16 : Option (Grid 12) := box5674_0_gram54_run16Rows.map Grid.ofRows
private theorem box5674_0_gram54_run16_eq : (box5674_0_gram54_run8.bind (run row5674Orientation.signs 7 0xb43040b7b487b796b784b073b062)) = box5674_0_gram54_run16 := by decide +kernel

private theorem box5674_0_gram54_run : box5674_0_gram52_right.bind (run row5674Orientation.signs 23 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b39690767693b293b0739763b062b9324091) = box5674_0_gram54_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b39690767693b293b0739763b062b9324091 box5674_0_gram54_run0_eq (run_from_eq row5674Orientation.signs 8 7 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b396 box5674_0_gram54_run8_eq (box5674_0_gram54_run16_eq))

def box5674_0_gram54 : Tree 12 := .close 23 0xb43040b7b487b796b784b073b062b93240917490b43074b8b796b496b39690767693b293b0739763b062b9324091
private theorem box5674_0_gram54_checked : box5674_0_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram52_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram54_run (by decide +kernel)

def box5674_0_gram52 : Tree 12 := .split 12 0xb276b796649242917290429090767693b932439140919321 3 9 (-157693377259143) box5674_0_gram53 box5674_0_gram54
private theorem box5674_0_gram52_checked : box5674_0_gram52.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram50_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram52_run box5674_0_gram52_left_eq box5674_0_gram52_right_eq box5674_0_gram53_checked box5674_0_gram54_checked

def box5674_0_gram50 : Tree 12 := .split 12 0x5062609791767693a17397639063a3979376769390737192 1 9 (64248777116291) box5674_0_gram51 box5674_0_gram52
private theorem box5674_0_gram50_checked : box5674_0_gram50.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram40_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram50_run box5674_0_gram50_left_eq box5674_0_gram50_right_eq box5674_0_gram51_checked box5674_0_gram52_checked

def box5674_0_gram40 : Tree 12 := .split 1 0x9073 7 9 (-63515174189331) box5674_0_gram41 box5674_0_gram50
private theorem box5674_0_gram40_checked : box5674_0_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram39_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram40_run box5674_0_gram40_left_eq box5674_0_gram40_right_eq box5674_0_gram41_checked box5674_0_gram50_checked

private def box5674_0_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram39_right.bind (run row5674Orientation.signs 8 0xb29332102130321093212130321050629132603293212130321021303296))).map Grid.toRows)
private def box5674_0_gram55_run0 : Option (Grid 12) := box5674_0_gram55_run0Rows.map Grid.ofRows
private theorem box5674_0_gram55_run0_eq : (box5674_0_gram39_right.bind (run row5674Orientation.signs 8 0xb29332102130321093212130321050629132603293212130321021303296)) = box5674_0_gram55_run0 := by decide +kernel

private def box5674_0_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram55_run0.bind (run row5674Orientation.signs 7 0xb293321021303210932121303210))).map Grid.toRows)
private def box5674_0_gram55_run8 : Option (Grid 12) := box5674_0_gram55_run8Rows.map Grid.ofRows
private theorem box5674_0_gram55_run8_eq : (box5674_0_gram55_run0.bind (run row5674Orientation.signs 7 0xb293321021303210932121303210)) = box5674_0_gram55_run8 := by decide +kernel

private theorem box5674_0_gram55_run : box5674_0_gram39_right.bind (run row5674Orientation.signs 15 0xb29332102130321093212130321050629132603293212130321021303296) = box5674_0_gram55_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xb29332102130321093212130321050629132603293212130321021303296 box5674_0_gram55_run0_eq (box5674_0_gram55_run8_eq)

private def box5674_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram55_run8 0 0 7 9 (-61246738316794) false).map Grid.toRows)
private def box5674_0_gram55_left : Option (Grid 12) := box5674_0_gram55_leftRows.map Grid.ofRows
private theorem box5674_0_gram55_left_eq : splitChild? row5674Orientation.signs box5674_0_gram55_run8 0 0 7 9 (-61246738316794) false = box5674_0_gram55_left := by decide +kernel

private def box5674_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram55_run8 0 0 7 9 (-61246738316794) true).map Grid.toRows)
private def box5674_0_gram55_right : Option (Grid 12) := box5674_0_gram55_rightRows.map Grid.ofRows
private theorem box5674_0_gram55_right_eq : splitChild? row5674Orientation.signs box5674_0_gram55_run8 0 0 7 9 (-61246738316794) true = box5674_0_gram55_right := by decide +kernel

private theorem box5674_0_gram56_run : box5674_0_gram55_left.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram55_left :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram55_left

private def box5674_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram55_left 0 0 1 9 (69567963330741) false).map Grid.toRows)
private def box5674_0_gram56_left : Option (Grid 12) := box5674_0_gram56_leftRows.map Grid.ofRows
private theorem box5674_0_gram56_left_eq : splitChild? row5674Orientation.signs box5674_0_gram55_left 0 0 1 9 (69567963330741) false = box5674_0_gram56_left := by decide +kernel

private def box5674_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram55_left 0 0 1 9 (69567963330741) true).map Grid.toRows)
private def box5674_0_gram56_right : Option (Grid 12) := box5674_0_gram56_rightRows.map Grid.ofRows
private theorem box5674_0_gram56_right_eq : splitChild? row5674Orientation.signs box5674_0_gram55_left 0 0 1 9 (69567963330741) true = box5674_0_gram56_right := by decide +kernel

private def box5674_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram56_left.bind (run row5674Orientation.signs 8 0x72a5a295729392617590a293917390637192603232919261903193212130a39795b69063b932329192619321))).map Grid.toRows)
private def box5674_0_gram57_run0 : Option (Grid 12) := box5674_0_gram57_run0Rows.map Grid.ofRows
private theorem box5674_0_gram57_run0_eq : (box5674_0_gram56_left.bind (run row5674Orientation.signs 8 0x72a5a295729392617590a293917390637192603232919261903193212130a39795b69063b932329192619321)) = box5674_0_gram57_run0 := by decide +kernel

private def box5674_0_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram57_run0.bind (run row5674Orientation.signs 8 0x72a5a295729392617590a29391739063719260323291926190319321))).map Grid.toRows)
private def box5674_0_gram57_run8 : Option (Grid 12) := box5674_0_gram57_run8Rows.map Grid.ofRows
private theorem box5674_0_gram57_run8_eq : (box5674_0_gram57_run0.bind (run row5674Orientation.signs 8 0x72a5a295729392617590a29391739063719260323291926190319321)) = box5674_0_gram57_run8 := by decide +kernel

private def box5674_0_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram57_run8.bind (run row5674Orientation.signs 6 0x72a5a295729392617590a293))).map Grid.toRows)
private def box5674_0_gram57_run16 : Option (Grid 12) := box5674_0_gram57_run16Rows.map Grid.ofRows
private theorem box5674_0_gram57_run16_eq : (box5674_0_gram57_run8.bind (run row5674Orientation.signs 6 0x72a5a295729392617590a293)) = box5674_0_gram57_run16 := by decide +kernel

private theorem box5674_0_gram57_run : box5674_0_gram56_left.bind (run row5674Orientation.signs 22 0x72a5a295729392617590a293917390637192603232919261903193212130a39795b69063b932329192619321) = box5674_0_gram57_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x72a5a295729392617590a293917390637192603232919261903193212130a39795b69063b932329192619321 box5674_0_gram57_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x72a5a295729392617590a29391739063719260323291926190319321 box5674_0_gram57_run8_eq (box5674_0_gram57_run16_eq))

def box5674_0_gram57 : Tree 12 := .close 22 0x72a5a295729392617590a293917390637192603232919261903193212130a39795b69063b932329192619321
private theorem box5674_0_gram57_checked : box5674_0_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram56_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram57_run (by decide +kernel)

private theorem box5674_0_gram58_run : box5674_0_gram56_right.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram56_right :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram56_right

private def box5674_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram56_right 0 0 3 9 (-101500742869072) false).map Grid.toRows)
private def box5674_0_gram58_left : Option (Grid 12) := box5674_0_gram58_leftRows.map Grid.ofRows
private theorem box5674_0_gram58_left_eq : splitChild? row5674Orientation.signs box5674_0_gram56_right 0 0 3 9 (-101500742869072) false = box5674_0_gram58_left := by decide +kernel

private def box5674_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram56_right 0 0 3 9 (-101500742869072) true).map Grid.toRows)
private def box5674_0_gram58_right : Option (Grid 12) := box5674_0_gram58_rightRows.map Grid.ofRows
private theorem box5674_0_gram58_right_eq : splitChild? row5674Orientation.signs box5674_0_gram56_right 0 0 3 9 (-101500742869072) true = box5674_0_gram58_right := by decide +kernel

private def box5674_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram58_left.bind (run row5674Orientation.signs 8 0x321021b6b194b430b396b062b9324091b29390634391))).map Grid.toRows)
private def box5674_0_gram59_run0 : Option (Grid 12) := box5674_0_gram59_run0Rows.map Grid.ofRows
private theorem box5674_0_gram59_run0_eq : (box5674_0_gram58_left.bind (run row5674Orientation.signs 8 0x321021b6b194b430b396b062b9324091b29390634391)) = box5674_0_gram59_run0 := by decide +kernel

private def box5674_0_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram59_run0.bind (run row5674Orientation.signs 3 0x321021b6b194))).map Grid.toRows)
private def box5674_0_gram59_run8 : Option (Grid 12) := box5674_0_gram59_run8Rows.map Grid.ofRows
private theorem box5674_0_gram59_run8_eq : (box5674_0_gram59_run0.bind (run row5674Orientation.signs 3 0x321021b6b194)) = box5674_0_gram59_run8 := by decide +kernel

private theorem box5674_0_gram59_run : box5674_0_gram58_left.bind (run row5674Orientation.signs 11 0x321021b6b194b430b396b062b9324091b29390634391) = box5674_0_gram59_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x321021b6b194b430b396b062b9324091b29390634391 box5674_0_gram59_run0_eq (box5674_0_gram59_run8_eq)

def box5674_0_gram59 : Tree 12 := .close 11 0x321021b6b194b430b396b062b9324091b29390634391
private theorem box5674_0_gram59_checked : box5674_0_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram59_run (by decide +kernel)

private def box5674_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram58_right.bind (run row5674Orientation.signs 8 0x9732321072a5a2937293932175902130a39795b632969063b932))).map Grid.toRows)
private def box5674_0_gram60_run0 : Option (Grid 12) := box5674_0_gram60_run0Rows.map Grid.ofRows
private theorem box5674_0_gram60_run0_eq : (box5674_0_gram58_right.bind (run row5674Orientation.signs 8 0x9732321072a5a2937293932175902130a39795b632969063b932)) = box5674_0_gram60_run0 := by decide +kernel

private def box5674_0_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram60_run0.bind (run row5674Orientation.signs 5 0x9732321072a5a2937293))).map Grid.toRows)
private def box5674_0_gram60_run8 : Option (Grid 12) := box5674_0_gram60_run8Rows.map Grid.ofRows
private theorem box5674_0_gram60_run8_eq : (box5674_0_gram60_run0.bind (run row5674Orientation.signs 5 0x9732321072a5a2937293)) = box5674_0_gram60_run8 := by decide +kernel

private theorem box5674_0_gram60_run : box5674_0_gram58_right.bind (run row5674Orientation.signs 13 0x9732321072a5a2937293932175902130a39795b632969063b932) = box5674_0_gram60_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x9732321072a5a2937293932175902130a39795b632969063b932 box5674_0_gram60_run0_eq (box5674_0_gram60_run8_eq)

def box5674_0_gram60 : Tree 12 := .close 13 0x9732321072a5a2937293932175902130a39795b632969063b932
private theorem box5674_0_gram60_checked : box5674_0_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram58_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram60_run (by decide +kernel)

def box5674_0_gram58 : Tree 12 := .split 0 0x0 3 9 (-101500742869072) box5674_0_gram59 box5674_0_gram60
private theorem box5674_0_gram58_checked : box5674_0_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram56_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram58_run box5674_0_gram58_left_eq box5674_0_gram58_right_eq box5674_0_gram59_checked box5674_0_gram60_checked

def box5674_0_gram56 : Tree 12 := .split 0 0x0 1 9 (69567963330741) box5674_0_gram57 box5674_0_gram58
private theorem box5674_0_gram56_checked : box5674_0_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram55_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram56_run box5674_0_gram56_left_eq box5674_0_gram56_right_eq box5674_0_gram57_checked box5674_0_gram58_checked

private def box5674_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram55_right.bind (run row5674Orientation.signs 3 0xa39776937192))).map Grid.toRows)
private def box5674_0_gram61_run0 : Option (Grid 12) := box5674_0_gram61_run0Rows.map Grid.ofRows
private theorem box5674_0_gram61_run0_eq : (box5674_0_gram55_right.bind (run row5674Orientation.signs 3 0xa39776937192)) = box5674_0_gram61_run0 := by decide +kernel

private theorem box5674_0_gram61_run : box5674_0_gram55_right.bind (run row5674Orientation.signs 3 0xa39776937192) = box5674_0_gram61_run0 :=
  box5674_0_gram61_run0_eq

private def box5674_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram61_run0 0 0 1 9 (69567963330741) false).map Grid.toRows)
private def box5674_0_gram61_left : Option (Grid 12) := box5674_0_gram61_leftRows.map Grid.ofRows
private theorem box5674_0_gram61_left_eq : splitChild? row5674Orientation.signs box5674_0_gram61_run0 0 0 1 9 (69567963330741) false = box5674_0_gram61_left := by decide +kernel

private def box5674_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram61_run0 0 0 1 9 (69567963330741) true).map Grid.toRows)
private def box5674_0_gram61_right : Option (Grid 12) := box5674_0_gram61_rightRows.map Grid.ofRows
private theorem box5674_0_gram61_right_eq : splitChild? row5674Orientation.signs box5674_0_gram61_run0 0 0 1 9 (69567963330741) true = box5674_0_gram61_right := by decide +kernel

private def box5674_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram61_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a291729197617590213095b6a1739173907390637192b9327691329192619321))).map Grid.toRows)
private def box5674_0_gram62_run0 : Option (Grid 12) := box5674_0_gram62_run0Rows.map Grid.ofRows
private theorem box5674_0_gram62_run0_eq : (box5674_0_gram61_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a291729197617590213095b6a1739173907390637192b9327691329192619321)) = box5674_0_gram62_run0 := by decide +kernel

private def box5674_0_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram62_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a291729197617590213095b6a1739173))).map Grid.toRows)
private def box5674_0_gram62_run8 : Option (Grid 12) := box5674_0_gram62_run8Rows.map Grid.ofRows
private theorem box5674_0_gram62_run8_eq : (box5674_0_gram62_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a291729197617590213095b6a1739173)) = box5674_0_gram62_run8 := by decide +kernel

private def box5674_0_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram62_run8.bind (run row5674Orientation.signs 5 0x32103297219772a5a295))).map Grid.toRows)
private def box5674_0_gram62_run16 : Option (Grid 12) := box5674_0_gram62_run16Rows.map Grid.ofRows
private theorem box5674_0_gram62_run16_eq : (box5674_0_gram62_run8.bind (run row5674Orientation.signs 5 0x32103297219772a5a295)) = box5674_0_gram62_run16 := by decide +kernel

private theorem box5674_0_gram62_run : box5674_0_gram61_left.bind (run row5674Orientation.signs 21 0x32103297219772a5a295a291729197617590213095b6a1739173907390637192b9327691329192619321) = box5674_0_gram62_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x32103297219772a5a295a291729197617590213095b6a1739173907390637192b9327691329192619321 box5674_0_gram62_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x32103297219772a5a295a291729197617590213095b6a1739173 box5674_0_gram62_run8_eq (box5674_0_gram62_run16_eq))

def box5674_0_gram62 : Tree 12 := .close 21 0x32103297219772a5a295a291729197617590213095b6a1739173907390637192b9327691329192619321
private theorem box5674_0_gram62_checked : box5674_0_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram61_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram62_run (by decide +kernel)

private theorem box5674_0_gram63_run : box5674_0_gram61_right.bind (run row5674Orientation.signs 0 0x0) = box5674_0_gram61_right :=
  run_from_zero row5674Orientation.signs 0 box5674_0_gram61_right

private def box5674_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram61_right 0 0 3 9 (-101500742869072) false).map Grid.toRows)
private def box5674_0_gram63_left : Option (Grid 12) := box5674_0_gram63_leftRows.map Grid.ofRows
private theorem box5674_0_gram63_left_eq : splitChild? row5674Orientation.signs box5674_0_gram61_right 0 0 3 9 (-101500742869072) false = box5674_0_gram63_left := by decide +kernel

private def box5674_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram61_right 0 0 3 9 (-101500742869072) true).map Grid.toRows)
private def box5674_0_gram63_right : Option (Grid 12) := box5674_0_gram63_rightRows.map Grid.ofRows
private theorem box5674_0_gram63_right_eq : splitChild? row5674Orientation.signs box5674_0_gram61_right 0 0 3 9 (-101500742869072) true = box5674_0_gram63_right := by decide +kernel

private def box5674_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram63_left.bind (run row5674Orientation.signs 8 0x74b8b49664924291749042904091b796769390739063b932))).map Grid.toRows)
private def box5674_0_gram64_run0 : Option (Grid 12) := box5674_0_gram64_run0Rows.map Grid.ofRows
private theorem box5674_0_gram64_run0_eq : (box5674_0_gram63_left.bind (run row5674Orientation.signs 8 0x74b8b49664924291749042904091b796769390739063b932)) = box5674_0_gram64_run0 := by decide +kernel

private def box5674_0_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram64_run0.bind (run row5674Orientation.signs 4 0x74b8b49664924291))).map Grid.toRows)
private def box5674_0_gram64_run8 : Option (Grid 12) := box5674_0_gram64_run8Rows.map Grid.ofRows
private theorem box5674_0_gram64_run8_eq : (box5674_0_gram64_run0.bind (run row5674Orientation.signs 4 0x74b8b49664924291)) = box5674_0_gram64_run8 := by decide +kernel

private theorem box5674_0_gram64_run : box5674_0_gram63_left.bind (run row5674Orientation.signs 12 0x74b8b49664924291749042904091b796769390739063b932) = box5674_0_gram64_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x74b8b49664924291749042904091b796769390739063b932 box5674_0_gram64_run0_eq (box5674_0_gram64_run8_eq)

def box5674_0_gram64 : Tree 12 := .close 12 0x74b8b49664924291749042904091b796769390739063b932
private theorem box5674_0_gram64_checked : box5674_0_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram64_run (by decide +kernel)

private def box5674_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram63_right.bind (run row5674Orientation.signs 8 0xb194b430b396b162b062b932603243914091932121303296b29392639063))).map Grid.toRows)
private def box5674_0_gram65_run0 : Option (Grid 12) := box5674_0_gram65_run0Rows.map Grid.ofRows
private theorem box5674_0_gram65_run0_eq : (box5674_0_gram63_right.bind (run row5674Orientation.signs 8 0xb194b430b396b162b062b932603243914091932121303296b29392639063)) = box5674_0_gram65_run0 := by decide +kernel

private def box5674_0_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram65_run0.bind (run row5674Orientation.signs 7 0xb194b430b396b162b062b9326032))).map Grid.toRows)
private def box5674_0_gram65_run8 : Option (Grid 12) := box5674_0_gram65_run8Rows.map Grid.ofRows
private theorem box5674_0_gram65_run8_eq : (box5674_0_gram65_run0.bind (run row5674Orientation.signs 7 0xb194b430b396b162b062b9326032)) = box5674_0_gram65_run8 := by decide +kernel

private theorem box5674_0_gram65_run : box5674_0_gram63_right.bind (run row5674Orientation.signs 15 0xb194b430b396b162b062b932603243914091932121303296b29392639063) = box5674_0_gram65_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xb194b430b396b162b062b932603243914091932121303296b29392639063 box5674_0_gram65_run0_eq (box5674_0_gram65_run8_eq)

def box5674_0_gram65 : Tree 12 := .close 15 0xb194b430b396b162b062b932603243914091932121303296b29392639063
private theorem box5674_0_gram65_checked : box5674_0_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram65_run (by decide +kernel)

def box5674_0_gram63 : Tree 12 := .split 0 0x0 3 9 (-101500742869072) box5674_0_gram64 box5674_0_gram65
private theorem box5674_0_gram63_checked : box5674_0_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram63_run box5674_0_gram63_left_eq box5674_0_gram63_right_eq box5674_0_gram64_checked box5674_0_gram65_checked

def box5674_0_gram61 : Tree 12 := .split 3 0xa39776937192 1 9 (69567963330741) box5674_0_gram62 box5674_0_gram63
private theorem box5674_0_gram61_checked : box5674_0_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram55_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram61_run box5674_0_gram61_left_eq box5674_0_gram61_right_eq box5674_0_gram62_checked box5674_0_gram63_checked

def box5674_0_gram55 : Tree 12 := .split 15 0xb29332102130321093212130321050629132603293212130321021303296 7 9 (-61246738316794) box5674_0_gram56 box5674_0_gram61
private theorem box5674_0_gram55_checked : box5674_0_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram39_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram55_run box5674_0_gram55_left_eq box5674_0_gram55_right_eq box5674_0_gram56_checked box5674_0_gram61_checked

def box5674_0_gram39 : Tree 12 := .split 0 0x0 3 9 (-131604161701542) box5674_0_gram40 box5674_0_gram55
private theorem box5674_0_gram39_checked : box5674_0_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram38_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram39_run box5674_0_gram39_left_eq box5674_0_gram39_right_eq box5674_0_gram40_checked box5674_0_gram55_checked

private def box5674_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram38_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_0_gram66_run0 : Option (Grid 12) := box5674_0_gram66_run0Rows.map Grid.ofRows
private theorem box5674_0_gram66_run0_eq : (box5674_0_gram38_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_0_gram66_run0 := by decide +kernel

private theorem box5674_0_gram66_run : box5674_0_gram38_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_0_gram66_run0 :=
  box5674_0_gram66_run0_eq

private def box5674_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram66_run0 0 0 3 9 (-100521815635474) false).map Grid.toRows)
private def box5674_0_gram66_left : Option (Grid 12) := box5674_0_gram66_leftRows.map Grid.ofRows
private theorem box5674_0_gram66_left_eq : splitChild? row5674Orientation.signs box5674_0_gram66_run0 0 0 3 9 (-100521815635474) false = box5674_0_gram66_left := by decide +kernel

private def box5674_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram66_run0 0 0 3 9 (-100521815635474) true).map Grid.toRows)
private def box5674_0_gram66_right : Option (Grid 12) := box5674_0_gram66_rightRows.map Grid.ofRows
private theorem box5674_0_gram66_right_eq : splitChild? row5674Orientation.signs box5674_0_gram66_run0 0 0 3 9 (-100521815635474) true = box5674_0_gram66_right := by decide +kernel

private def box5674_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram66_left.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210329691739321213032103296917393212130321032969173932121303210329691739321213042103296917393219173))).map Grid.toRows)
private def box5674_0_gram67_run0 : Option (Grid 12) := box5674_0_gram67_run0Rows.map Grid.ofRows
private theorem box5674_0_gram67_run0_eq : (box5674_0_gram66_left.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210329691739321213032103296917393212130321032969173932121303210329691739321213042103296917393219173)) = box5674_0_gram67_run0 := by decide +kernel

private def box5674_0_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run0.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b29391739321213032103296917393212130321032969173932121303210329691739321213032103296))).map Grid.toRows)
private def box5674_0_gram67_run8 : Option (Grid 12) := box5674_0_gram67_run8Rows.map Grid.ofRows
private theorem box5674_0_gram67_run8_eq : (box5674_0_gram67_run0.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b29391739321213032103296917393212130321032969173932121303210329691739321213032103296)) = box5674_0_gram67_run8 := by decide +kernel

private def box5674_0_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run8.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b293917393212130321032969173932121303210329691739321))).map Grid.toRows)
private def box5674_0_gram67_run16 : Option (Grid 12) := box5674_0_gram67_run16Rows.map Grid.ofRows
private theorem box5674_0_gram67_run16_eq : (box5674_0_gram67_run8.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b293917393212130321032969173932121303210329691739321)) = box5674_0_gram67_run16 := by decide +kernel

private def box5674_0_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run16.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210))).map Grid.toRows)
private def box5674_0_gram67_run24 : Option (Grid 12) := box5674_0_gram67_run24Rows.map Grid.ofRows
private theorem box5674_0_gram67_run24_eq : (box5674_0_gram67_run16.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210)) = box5674_0_gram67_run24 := by decide +kernel

private def box5674_0_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run24.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321))).map Grid.toRows)
private def box5674_0_gram67_run32 : Option (Grid 12) := box5674_0_gram67_run32Rows.map Grid.ofRows
private theorem box5674_0_gram67_run32_eq : (box5674_0_gram67_run24.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321)) = box5674_0_gram67_run32 := by decide +kernel

private def box5674_0_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run32.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b932603243914091))).map Grid.toRows)
private def box5674_0_gram67_run40 : Option (Grid 12) := box5674_0_gram67_run40Rows.map Grid.ofRows
private theorem box5674_0_gram67_run40_eq : (box5674_0_gram67_run32.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b932603243914091)) = box5674_0_gram67_run40 := by decide +kernel

private def box5674_0_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run40.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296))).map Grid.toRows)
private def box5674_0_gram67_run48 : Option (Grid 12) := box5674_0_gram67_run48Rows.map Grid.ofRows
private theorem box5674_0_gram67_run48_eq : (box5674_0_gram67_run40.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296)) = box5674_0_gram67_run48 := by decide +kernel

private def box5674_0_gram67_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run48.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173))).map Grid.toRows)
private def box5674_0_gram67_run56 : Option (Grid 12) := box5674_0_gram67_run56Rows.map Grid.ofRows
private theorem box5674_0_gram67_run56_eq : (box5674_0_gram67_run48.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173)) = box5674_0_gram67_run56 := by decide +kernel

private def box5674_0_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run56.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173))).map Grid.toRows)
private def box5674_0_gram67_run64 : Option (Grid 12) := box5674_0_gram67_run64Rows.map Grid.ofRows
private theorem box5674_0_gram67_run64_eq : (box5674_0_gram67_run56.bind (run row5674Orientation.signs 8 0x3296b19476939173b932b29142919321213032103296b1949173)) = box5674_0_gram67_run64 := by decide +kernel

private def box5674_0_gram67_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_run64.bind (run row5674Orientation.signs 5 0x3296b19476939173b932))).map Grid.toRows)
private def box5674_0_gram67_run72 : Option (Grid 12) := box5674_0_gram67_run72Rows.map Grid.ofRows
private theorem box5674_0_gram67_run72_eq : (box5674_0_gram67_run64.bind (run row5674Orientation.signs 5 0x3296b19476939173b932)) = box5674_0_gram67_run72 := by decide +kernel

private theorem box5674_0_gram67_run : box5674_0_gram66_left.bind (run row5674Orientation.signs 77 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210329691739321213032103296917393212130321032969173932121303210329691739321213042103296917393219173) = box5674_0_gram67_run72 :=
  run_from_eq row5674Orientation.signs 8 69 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210329691739321213032103296917393212130321032969173932121303210329691739321213042103296917393219173 box5674_0_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 61 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b29391739321213032103296917393212130321032969173932121303210329691739321213032103296 box5674_0_gram67_run8_eq (run_from_eq row5674Orientation.signs 8 53 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b293917393212130321032969173932121303210329691739321 box5674_0_gram67_run16_eq (run_from_eq row5674Orientation.signs 8 45 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210 box5674_0_gram67_run24_eq (run_from_eq row5674Orientation.signs 8 37 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321 box5674_0_gram67_run32_eq (run_from_eq row5674Orientation.signs 8 29 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b932603243914091 box5674_0_gram67_run40_eq (run_from_eq row5674Orientation.signs 8 21 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296 box5674_0_gram67_run48_eq (run_from_eq row5674Orientation.signs 8 13 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173 box5674_0_gram67_run56_eq (run_from_eq row5674Orientation.signs 8 5 0x3296b19476939173b932b29142919321213032103296b1949173 box5674_0_gram67_run64_eq (box5674_0_gram67_run72_eq)))))))))

private def box5674_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram67_run72 0 0 7 9 (-61246738316794) false).map Grid.toRows)
private def box5674_0_gram67_left : Option (Grid 12) := box5674_0_gram67_leftRows.map Grid.ofRows
private theorem box5674_0_gram67_left_eq : splitChild? row5674Orientation.signs box5674_0_gram67_run72 0 0 7 9 (-61246738316794) false = box5674_0_gram67_left := by decide +kernel

private def box5674_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram67_run72 0 0 7 9 (-61246738316794) true).map Grid.toRows)
private def box5674_0_gram67_right : Option (Grid 12) := box5674_0_gram67_rightRows.map Grid.ofRows
private theorem box5674_0_gram67_right_eq : splitChild? row5674Orientation.signs box5674_0_gram67_run72 0 0 7 9 (-61246738316794) true = box5674_0_gram67_right := by decide +kernel

private def box5674_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_left.bind (run row5674Orientation.signs 8 0x321021b6b194b941b496b194917371636492b162b932b2914291932121303210))).map Grid.toRows)
private def box5674_0_gram68_run0 : Option (Grid 12) := box5674_0_gram68_run0Rows.map Grid.ofRows
private theorem box5674_0_gram68_run0_eq : (box5674_0_gram67_left.bind (run row5674Orientation.signs 8 0x321021b6b194b941b496b194917371636492b162b932b2914291932121303210)) = box5674_0_gram68_run0 := by decide +kernel

private def box5674_0_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram68_run0.bind (run row5674Orientation.signs 8 0x321021b6b194b941b496b19491737163))).map Grid.toRows)
private def box5674_0_gram68_run8 : Option (Grid 12) := box5674_0_gram68_run8Rows.map Grid.ofRows
private theorem box5674_0_gram68_run8_eq : (box5674_0_gram68_run0.bind (run row5674Orientation.signs 8 0x321021b6b194b941b496b19491737163)) = box5674_0_gram68_run8 := by decide +kernel

private theorem box5674_0_gram68_run : box5674_0_gram67_left.bind (run row5674Orientation.signs 16 0x321021b6b194b941b496b194917371636492b162b932b2914291932121303210) = box5674_0_gram68_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x321021b6b194b941b496b194917371636492b162b932b2914291932121303210 box5674_0_gram68_run0_eq (box5674_0_gram68_run8_eq)

def box5674_0_gram68 : Tree 12 := .close 16 0x321021b6b194b941b496b194917371636492b162b932b2914291932121303210
private theorem box5674_0_gram68_checked : box5674_0_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box5674_0_gram68_run (by decide +kernel)

private def box5674_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram67_right.bind (run row5674Orientation.signs 8 0x7096709490747490974074b8b796b496769364924021))).map Grid.toRows)
private def box5674_0_gram69_run0 : Option (Grid 12) := box5674_0_gram69_run0Rows.map Grid.ofRows
private theorem box5674_0_gram69_run0_eq : (box5674_0_gram67_right.bind (run row5674Orientation.signs 8 0x7096709490747490974074b8b796b496769364924021)) = box5674_0_gram69_run0 := by decide +kernel

private def box5674_0_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram69_run0.bind (run row5674Orientation.signs 3 0x709670949074))).map Grid.toRows)
private def box5674_0_gram69_run8 : Option (Grid 12) := box5674_0_gram69_run8Rows.map Grid.ofRows
private theorem box5674_0_gram69_run8_eq : (box5674_0_gram69_run0.bind (run row5674Orientation.signs 3 0x709670949074)) = box5674_0_gram69_run8 := by decide +kernel

private theorem box5674_0_gram69_run : box5674_0_gram67_right.bind (run row5674Orientation.signs 11 0x7096709490747490974074b8b796b496769364924021) = box5674_0_gram69_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x7096709490747490974074b8b796b496769364924021 box5674_0_gram69_run0_eq (box5674_0_gram69_run8_eq)

def box5674_0_gram69 : Tree 12 := .close 11 0x7096709490747490974074b8b796b496769364924021
private theorem box5674_0_gram69_checked : box5674_0_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram67_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram69_run (by decide +kernel)

def box5674_0_gram67 : Tree 12 := .split 77 0x3296b19476939173b932b29142919321213032103296b1949173b932b2919321213032103296b1949173b93293214290b43021303210b3963296b2939173b162b062b93260324391409190319321213032103296917390639321213032103296b2939173932121303210329691739321213032103296917393212130321032969173932121303210329691739321213042103296917393219173 7 9 (-61246738316794) box5674_0_gram68 box5674_0_gram69
private theorem box5674_0_gram67_checked : box5674_0_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram66_left = true :=
  Tree.checkToFrom_split_eq box5674_0_gram67_run box5674_0_gram67_left_eq box5674_0_gram67_right_eq box5674_0_gram68_checked box5674_0_gram69_checked

private def box5674_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram66_right.bind (run row5674Orientation.signs 8 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b932613290326032409192612130321091629032902121303296b293))).map Grid.toRows)
private def box5674_0_gram70_run0 : Option (Grid 12) := box5674_0_gram70_run0Rows.map Grid.ofRows
private theorem box5674_0_gram70_run0_eq : (box5674_0_gram66_right.bind (run row5674Orientation.signs 8 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b932613290326032409192612130321091629032902121303296b293)) = box5674_0_gram70_run0 := by decide +kernel

private def box5674_0_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram70_run0.bind (run row5674Orientation.signs 8 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b93261329032603240919261))).map Grid.toRows)
private def box5674_0_gram70_run8 : Option (Grid 12) := box5674_0_gram70_run8Rows.map Grid.ofRows
private theorem box5674_0_gram70_run8_eq : (box5674_0_gram70_run0.bind (run row5674Orientation.signs 8 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b93261329032603240919261)) = box5674_0_gram70_run8 := by decide +kernel

private def box5674_0_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram70_run8.bind (run row5674Orientation.signs 8 0x432143b042b6b496b39664924392b062429140914290b29392639063))).map Grid.toRows)
private def box5674_0_gram70_run16 : Option (Grid 12) := box5674_0_gram70_run16Rows.map Grid.ofRows
private theorem box5674_0_gram70_run16_eq : (box5674_0_gram70_run8.bind (run row5674Orientation.signs 8 0x432143b042b6b496b39664924392b062429140914290b29392639063)) = box5674_0_gram70_run16 := by decide +kernel

private def box5674_0_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram70_run16.bind (run row5674Orientation.signs 6 0x432143b042b6b496b3966492))).map Grid.toRows)
private def box5674_0_gram70_run24 : Option (Grid 12) := box5674_0_gram70_run24Rows.map Grid.ofRows
private theorem box5674_0_gram70_run24_eq : (box5674_0_gram70_run16.bind (run row5674Orientation.signs 6 0x432143b042b6b496b3966492)) = box5674_0_gram70_run24 := by decide +kernel

private theorem box5674_0_gram70_run : box5674_0_gram66_right.bind (run row5674Orientation.signs 30 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b932613290326032409192612130321091629032902121303296b293) = box5674_0_gram70_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b932613290326032409192612130321091629032902121303296b293 box5674_0_gram70_run0_eq (run_from_eq row5674Orientation.signs 8 14 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b93261329032603240919261 box5674_0_gram70_run8_eq (run_from_eq row5674Orientation.signs 8 6 0x432143b042b6b496b39664924392b062429140914290b29392639063 box5674_0_gram70_run16_eq (box5674_0_gram70_run24_eq)))

def box5674_0_gram70 : Tree 12 := .close 30 0x432143b042b6b496b39664924392b062429140914290b2939263906393629162b932613290326032409192612130321091629032902121303296b293
private theorem box5674_0_gram70_checked : box5674_0_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram66_right = true :=
  Tree.checkToFrom_close_eq box5674_0_gram70_run (by decide +kernel)

def box5674_0_gram66 : Tree 12 := .split 1 0x9321 3 9 (-100521815635474) box5674_0_gram67 box5674_0_gram70
private theorem box5674_0_gram66_checked : box5674_0_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram38_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram66_run box5674_0_gram66_left_eq box5674_0_gram66_right_eq box5674_0_gram67_checked box5674_0_gram70_checked

def box5674_0_gram38 : Tree 12 := .split 16 0x5062603232107230213032109162326121303210326121303210326121303210 1 9 (104174294742136) box5674_0_gram39 box5674_0_gram66
theorem box5674_0_gram38_checked : box5674_0_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_0_gram38_run box5674_0_gram38_left_eq box5674_0_gram38_right_eq box5674_0_gram39_checked box5674_0_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

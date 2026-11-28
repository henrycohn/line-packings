module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_11_gram39_run : box5674_11_gram19_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram19_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram19_right

private def box5674_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram19_right 0 0 3 9 (-158046032461182) false).map Grid.toRows)
private def box5674_11_gram39_left : Option (Grid 12) := box5674_11_gram39_leftRows.map Grid.ofRows
private theorem box5674_11_gram39_left_eq : splitChild? row5674Orientation.signs box5674_11_gram19_right 0 0 3 9 (-158046032461182) false = box5674_11_gram39_left := by decide +kernel

private def box5674_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram19_right 0 0 3 9 (-158046032461182) true).map Grid.toRows)
private def box5674_11_gram39_right : Option (Grid 12) := box5674_11_gram39_rightRows.map Grid.ofRows
private theorem box5674_11_gram39_right_eq : splitChild? row5674Orientation.signs box5674_11_gram19_right 0 0 3 9 (-158046032461182) true = box5674_11_gram39_right := by decide +kernel

private def box5674_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram39_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram40_run0 : Option (Grid 12) := box5674_11_gram40_run0Rows.map Grid.ofRows
private theorem box5674_11_gram40_run0_eq : (box5674_11_gram39_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram40_run0 := by decide +kernel

private theorem box5674_11_gram40_run : box5674_11_gram39_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram40_run0 :=
  box5674_11_gram40_run0_eq

def box5674_11_gram40 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram40_checked : box5674_11_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram40_run (by decide +kernel)

private def box5674_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram39_right.bind (run row5674Orientation.signs 1 0xb293))).map Grid.toRows)
private def box5674_11_gram41_run0 : Option (Grid 12) := box5674_11_gram41_run0Rows.map Grid.ofRows
private theorem box5674_11_gram41_run0_eq : (box5674_11_gram39_right.bind (run row5674Orientation.signs 1 0xb293)) = box5674_11_gram41_run0 := by decide +kernel

private theorem box5674_11_gram41_run : box5674_11_gram39_right.bind (run row5674Orientation.signs 1 0xb293) = box5674_11_gram41_run0 :=
  box5674_11_gram41_run0_eq

private def box5674_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram41_run0 0 0 7 9 (-139699185165479) false).map Grid.toRows)
private def box5674_11_gram41_left : Option (Grid 12) := box5674_11_gram41_leftRows.map Grid.ofRows
private theorem box5674_11_gram41_left_eq : splitChild? row5674Orientation.signs box5674_11_gram41_run0 0 0 7 9 (-139699185165479) false = box5674_11_gram41_left := by decide +kernel

private def box5674_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram41_run0 0 0 7 9 (-139699185165479) true).map Grid.toRows)
private def box5674_11_gram41_right : Option (Grid 12) := box5674_11_gram41_rightRows.map Grid.ofRows
private theorem box5674_11_gram41_right_eq : splitChild? row5674Orientation.signs box5674_11_gram41_run0 0 0 7 9 (-139699185165479) true = box5674_11_gram41_right := by decide +kernel

private def box5674_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram41_left.bind (run row5674Orientation.signs 2 0xa293a397))).map Grid.toRows)
private def box5674_11_gram42_run0 : Option (Grid 12) := box5674_11_gram42_run0Rows.map Grid.ofRows
private theorem box5674_11_gram42_run0_eq : (box5674_11_gram41_left.bind (run row5674Orientation.signs 2 0xa293a397)) = box5674_11_gram42_run0 := by decide +kernel

private theorem box5674_11_gram42_run : box5674_11_gram41_left.bind (run row5674Orientation.signs 2 0xa293a397) = box5674_11_gram42_run0 :=
  box5674_11_gram42_run0_eq

private def box5674_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram42_run0 0 0 1 9 (87513310076374) false).map Grid.toRows)
private def box5674_11_gram42_left : Option (Grid 12) := box5674_11_gram42_leftRows.map Grid.ofRows
private theorem box5674_11_gram42_left_eq : splitChild? row5674Orientation.signs box5674_11_gram42_run0 0 0 1 9 (87513310076374) false = box5674_11_gram42_left := by decide +kernel

private def box5674_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram42_run0 0 0 1 9 (87513310076374) true).map Grid.toRows)
private def box5674_11_gram42_right : Option (Grid 12) := box5674_11_gram42_rightRows.map Grid.ofRows
private theorem box5674_11_gram42_right_eq : splitChild? row5674Orientation.signs box5674_11_gram42_run0 0 0 1 9 (87513310076374) true = box5674_11_gram42_right := by decide +kernel

private def box5674_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram42_left.bind (run row5674Orientation.signs 8 0xa2b3b2a3a295ba9395a2b396a295b932))).map Grid.toRows)
private def box5674_11_gram43_run0 : Option (Grid 12) := box5674_11_gram43_run0Rows.map Grid.ofRows
private theorem box5674_11_gram43_run0_eq : (box5674_11_gram42_left.bind (run row5674Orientation.signs 8 0xa2b3b2a3a295ba9395a2b396a295b932)) = box5674_11_gram43_run0 := by decide +kernel

private theorem box5674_11_gram43_run : box5674_11_gram42_left.bind (run row5674Orientation.signs 8 0xa2b3b2a3a295ba9395a2b396a295b932) = box5674_11_gram43_run0 :=
  box5674_11_gram43_run0_eq

private def box5674_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram43_run0 0 0 3 9 (-143641831461161) false).map Grid.toRows)
private def box5674_11_gram43_left : Option (Grid 12) := box5674_11_gram43_leftRows.map Grid.ofRows
private theorem box5674_11_gram43_left_eq : splitChild? row5674Orientation.signs box5674_11_gram43_run0 0 0 3 9 (-143641831461161) false = box5674_11_gram43_left := by decide +kernel

private def box5674_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram43_run0 0 0 3 9 (-143641831461161) true).map Grid.toRows)
private def box5674_11_gram43_right : Option (Grid 12) := box5674_11_gram43_rightRows.map Grid.ofRows
private theorem box5674_11_gram43_right_eq : splitChild? row5674Orientation.signs box5674_11_gram43_run0 0 0 3 9 (-143641831461161) true = box5674_11_gram43_right := by decide +kernel

private def box5674_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram43_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram44_run0 : Option (Grid 12) := box5674_11_gram44_run0Rows.map Grid.ofRows
private theorem box5674_11_gram44_run0_eq : (box5674_11_gram43_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram44_run0 := by decide +kernel

private theorem box5674_11_gram44_run : box5674_11_gram43_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram44_run0 :=
  box5674_11_gram44_run0_eq

def box5674_11_gram44 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram44_checked : box5674_11_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram44_run (by decide +kernel)

private def box5674_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram43_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9a397b3963296a295b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_11_gram45_run0 : Option (Grid 12) := box5674_11_gram45_run0Rows.map Grid.ofRows
private theorem box5674_11_gram45_run0_eq : (box5674_11_gram43_right.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9a397b3963296a295b2a3ba9395a2b932)) = box5674_11_gram45_run0 := by decide +kernel

private def box5674_11_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram45_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9))).map Grid.toRows)
private def box5674_11_gram45_run8 : Option (Grid 12) := box5674_11_gram45_run8Rows.map Grid.ofRows
private theorem box5674_11_gram45_run8_eq : (box5674_11_gram45_run0.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9)) = box5674_11_gram45_run8 := by decide +kernel

private def box5674_11_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram45_run8.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba323210b396a295))).map Grid.toRows)
private def box5674_11_gram45_run16 : Option (Grid 12) := box5674_11_gram45_run16Rows.map Grid.ofRows
private theorem box5674_11_gram45_run16_eq : (box5674_11_gram45_run8.bind (run row5674Orientation.signs 8 0x219692a5a2b3b2a3b3a2ba323210b396a295)) = box5674_11_gram45_run16 := by decide +kernel

private def box5674_11_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram45_run16.bind (run row5674Orientation.signs 1 0x2196))).map Grid.toRows)
private def box5674_11_gram45_run24 : Option (Grid 12) := box5674_11_gram45_run24Rows.map Grid.ofRows
private theorem box5674_11_gram45_run24_eq : (box5674_11_gram45_run16.bind (run row5674Orientation.signs 1 0x2196)) = box5674_11_gram45_run24 := by decide +kernel

private theorem box5674_11_gram45_run : box5674_11_gram43_right.bind (run row5674Orientation.signs 25 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9a397b3963296a295b2a3ba9395a2b932) = box5674_11_gram45_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9a397b3963296a295b2a3ba9395a2b932 box5674_11_gram45_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9 box5674_11_gram45_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x219692a5a2b3b2a3b3a2ba323210b396a295 box5674_11_gram45_run16_eq (box5674_11_gram45_run24_eq)))

def box5674_11_gram45 : Tree 12 := .close 25 0x219692a5a2b3b2a3b3a2ba323210b396a29595b3a2b3b9a3b2a3ba93b932213053a9a397b3963296a295b2a3ba9395a2b932
private theorem box5674_11_gram45_checked : box5674_11_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram45_run (by decide +kernel)

def box5674_11_gram43 : Tree 12 := .split 8 0xa2b3b2a3a295ba9395a2b396a295b932 3 9 (-143641831461161) box5674_11_gram44 box5674_11_gram45
private theorem box5674_11_gram43_checked : box5674_11_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram43_run box5674_11_gram43_left_eq box5674_11_gram43_right_eq box5674_11_gram44_checked box5674_11_gram45_checked

private def box5674_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram42_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram46_run0 : Option (Grid 12) := box5674_11_gram46_run0Rows.map Grid.ofRows
private theorem box5674_11_gram46_run0_eq : (box5674_11_gram42_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram46_run0 := by decide +kernel

private theorem box5674_11_gram46_run : box5674_11_gram42_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram46_run0 :=
  box5674_11_gram46_run0_eq

def box5674_11_gram46 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram46_checked : box5674_11_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram46_run (by decide +kernel)

def box5674_11_gram42 : Tree 12 := .split 2 0xa293a397 1 9 (87513310076374) box5674_11_gram43 box5674_11_gram46
private theorem box5674_11_gram42_checked : box5674_11_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram42_run box5674_11_gram42_left_eq box5674_11_gram42_right_eq box5674_11_gram43_checked box5674_11_gram46_checked

private def box5674_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram41_right.bind (run row5674Orientation.signs 7 0x95a2a295a293a397827676937293))).map Grid.toRows)
private def box5674_11_gram47_run0 : Option (Grid 12) := box5674_11_gram47_run0Rows.map Grid.ofRows
private theorem box5674_11_gram47_run0_eq : (box5674_11_gram41_right.bind (run row5674Orientation.signs 7 0x95a2a295a293a397827676937293)) = box5674_11_gram47_run0 := by decide +kernel

private theorem box5674_11_gram47_run : box5674_11_gram41_right.bind (run row5674Orientation.signs 7 0x95a2a295a293a397827676937293) = box5674_11_gram47_run0 :=
  box5674_11_gram47_run0_eq

private def box5674_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram47_run0 0 0 3 9 (-143641831461161) false).map Grid.toRows)
private def box5674_11_gram47_left : Option (Grid 12) := box5674_11_gram47_leftRows.map Grid.ofRows
private theorem box5674_11_gram47_left_eq : splitChild? row5674Orientation.signs box5674_11_gram47_run0 0 0 3 9 (-143641831461161) false = box5674_11_gram47_left := by decide +kernel

private def box5674_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram47_run0 0 0 3 9 (-143641831461161) true).map Grid.toRows)
private def box5674_11_gram47_right : Option (Grid 12) := box5674_11_gram47_rightRows.map Grid.ofRows
private theorem box5674_11_gram47_right_eq : splitChild? row5674Orientation.signs box5674_11_gram47_run0 0 0 3 9 (-143641831461161) true = box5674_11_gram47_right := by decide +kernel

private def box5674_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram47_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_11_gram48_run0 : Option (Grid 12) := box5674_11_gram48_run0Rows.map Grid.ofRows
private theorem box5674_11_gram48_run0_eq : (box5674_11_gram47_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_11_gram48_run0 := by decide +kernel

private theorem box5674_11_gram48_run : box5674_11_gram47_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_11_gram48_run0 :=
  box5674_11_gram48_run0_eq

def box5674_11_gram48 : Tree 12 := .close 1 0x9031
private theorem box5674_11_gram48_checked : box5674_11_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram48_run (by decide +kernel)

private def box5674_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram47_right.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397b39632967693b293a29371939063b932))).map Grid.toRows)
private def box5674_11_gram49_run0 : Option (Grid 12) := box5674_11_gram49_run0Rows.map Grid.ofRows
private theorem box5674_11_gram49_run0_eq : (box5674_11_gram47_right.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397b39632967693b293a29371939063b932)) = box5674_11_gram49_run0 := by decide +kernel

private def box5674_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run0.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397))).map Grid.toRows)
private def box5674_11_gram49_run8 : Option (Grid 12) := box5674_11_gram49_run8Rows.map Grid.ofRows
private theorem box5674_11_gram49_run8_eq : (box5674_11_gram49_run0.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397)) = box5674_11_gram49_run8 := by decide +kernel

private def box5674_11_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run8.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a193))).map Grid.toRows)
private def box5674_11_gram49_run16 : Option (Grid 12) := box5674_11_gram49_run16Rows.map Grid.ofRows
private theorem box5674_11_gram49_run16_eq : (box5674_11_gram49_run8.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a193)) = box5674_11_gram49_run16 := by decide +kernel

private def box5674_11_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run16.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a2914091804190312130))).map Grid.toRows)
private def box5674_11_gram49_run24 : Option (Grid 12) := box5674_11_gram49_run24Rows.map Grid.ofRows
private theorem box5674_11_gram49_run24_eq : (box5674_11_gram49_run16.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a2914091804190312130)) = box5674_11_gram49_run24 := by decide +kernel

private def box5674_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run24.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062))).map Grid.toRows)
private def box5674_11_gram49_run32 : Option (Grid 12) := box5674_11_gram49_run32Rows.map Grid.ofRows
private theorem box5674_11_gram49_run32_eq : (box5674_11_gram49_run24.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062)) = box5674_11_gram49_run32 := by decide +kernel

private def box5674_11_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run32.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210))).map Grid.toRows)
private def box5674_11_gram49_run40 : Option (Grid 12) := box5674_11_gram49_run40Rows.map Grid.ofRows
private theorem box5674_11_gram49_run40_eq : (box5674_11_gram49_run32.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210)) = box5674_11_gram49_run40 := by decide +kernel

private def box5674_11_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run40.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b932))).map Grid.toRows)
private def box5674_11_gram49_run48 : Option (Grid 12) := box5674_11_gram49_run48Rows.map Grid.ofRows
private theorem box5674_11_gram49_run48_eq : (box5674_11_gram49_run40.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b932)) = box5674_11_gram49_run48 := by decide +kernel

private def box5674_11_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run48.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3))).map Grid.toRows)
private def box5674_11_gram49_run56 : Option (Grid 12) := box5674_11_gram49_run56Rows.map Grid.ofRows
private theorem box5674_11_gram49_run56_eq : (box5674_11_gram49_run48.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3)) = box5674_11_gram49_run56 := by decide +kernel

private def box5674_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run56.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430))).map Grid.toRows)
private def box5674_11_gram49_run64 : Option (Grid 12) := box5674_11_gram49_run64Rows.map Grid.ofRows
private theorem box5674_11_gram49_run64_eq : (box5674_11_gram49_run56.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430)) = box5674_11_gram49_run64 := by decide +kernel

private def box5674_11_gram49_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run64.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192))).map Grid.toRows)
private def box5674_11_gram49_run72 : Option (Grid 12) := box5674_11_gram49_run72Rows.map Grid.ofRows
private theorem box5674_11_gram49_run72_eq : (box5674_11_gram49_run64.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192)) = box5674_11_gram49_run72 := by decide +kernel

private def box5674_11_gram49_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run72.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184))).map Grid.toRows)
private def box5674_11_gram49_run80 : Option (Grid 12) := box5674_11_gram49_run80Rows.map Grid.ofRows
private theorem box5674_11_gram49_run80_eq : (box5674_11_gram49_run72.bind (run row5674Orientation.signs 8 0xb721b230213032103297b2a592a572a5a295b184)) = box5674_11_gram49_run80 := by decide +kernel

private def box5674_11_gram49_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram49_run80.bind (run row5674Orientation.signs 2 0xb721b230))).map Grid.toRows)
private def box5674_11_gram49_run88 : Option (Grid 12) := box5674_11_gram49_run88Rows.map Grid.ofRows
private theorem box5674_11_gram49_run88_eq : (box5674_11_gram49_run80.bind (run row5674Orientation.signs 2 0xb721b230)) = box5674_11_gram49_run88 := by decide +kernel

private theorem box5674_11_gram49_run : box5674_11_gram47_right.bind (run row5674Orientation.signs 90 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397b39632967693b293a29371939063b932) = box5674_11_gram49_run88 :=
  run_from_eq row5674Orientation.signs 8 82 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397b39632967693b293a29371939063b932 box5674_11_gram49_run0_eq (run_from_eq row5674Orientation.signs 8 74 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397 box5674_11_gram49_run8_eq (run_from_eq row5674Orientation.signs 8 66 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a193 box5674_11_gram49_run16_eq (run_from_eq row5674Orientation.signs 8 58 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a2914091804190312130 box5674_11_gram49_run24_eq (run_from_eq row5674Orientation.signs 8 50 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062 box5674_11_gram49_run32_eq (run_from_eq row5674Orientation.signs 8 42 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210 box5674_11_gram49_run40_eq (run_from_eq row5674Orientation.signs 8 34 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b932 box5674_11_gram49_run48_eq (run_from_eq row5674Orientation.signs 8 26 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3 box5674_11_gram49_run56_eq (run_from_eq row5674Orientation.signs 8 18 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430 box5674_11_gram49_run64_eq (run_from_eq row5674Orientation.signs 8 10 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192 box5674_11_gram49_run72_eq (run_from_eq row5674Orientation.signs 8 2 0xb721b230213032103297b2a592a572a5a295b184 box5674_11_gram49_run80_eq (box5674_11_gram49_run88_eq)))))))))))

def box5674_11_gram49 : Tree 12 := .close 90 0xb721b230213032103297b2a592a572a5a295b184a2b3b2a3b7937293b043b7a295a28192b162ba32b9328291b03175909870b430213032103297b39672a5a295b184a2b3b2a3ba93729395a28192b162b062b93260328291804175909870b43021303210a295a2b3b2a3ba93804395a2b0625062b93260324391a29140918041903121303210b396a29595b3a1b3b2a3ba93a19391737163b162b9324091213053a9a397b39632967693b293a29371939063b932
private theorem box5674_11_gram49_checked : box5674_11_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram49_run (by decide +kernel)

def box5674_11_gram47 : Tree 12 := .split 7 0x95a2a295a293a397827676937293 3 9 (-143641831461161) box5674_11_gram48 box5674_11_gram49
private theorem box5674_11_gram47_checked : box5674_11_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram47_run box5674_11_gram47_left_eq box5674_11_gram47_right_eq box5674_11_gram48_checked box5674_11_gram49_checked

def box5674_11_gram41 : Tree 12 := .split 1 0xb293 7 9 (-139699185165479) box5674_11_gram42 box5674_11_gram47
private theorem box5674_11_gram41_checked : box5674_11_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram41_run box5674_11_gram41_left_eq box5674_11_gram41_right_eq box5674_11_gram42_checked box5674_11_gram47_checked

def box5674_11_gram39 : Tree 12 := .split 0 0x0 3 9 (-158046032461182) box5674_11_gram40 box5674_11_gram41
theorem box5674_11_gram39_checked : box5674_11_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram39_run box5674_11_gram39_left_eq box5674_11_gram39_right_eq box5674_11_gram40_checked box5674_11_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

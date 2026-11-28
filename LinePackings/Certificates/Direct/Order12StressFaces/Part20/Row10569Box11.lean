module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10569_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10569_11_start : Option (Grid 12) := box10569_11_startRows.map Grid.ofRows
private theorem box10569_11_start_eq : (some (angleStart row10569Pattern row10569Cuts (207851678114774, 208221114021707))) = box10569_11_start := by decide +kernel

private def box10569_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_start.bind (run row10569Orientation.signs 15 0x2130321021303210a0412130321091a451a4a1742130b4a8a19792a6a083))).map Grid.toRows)
private def box10569_11_gram0_run0 : Option (Grid 12) := box10569_11_gram0_run0Rows.map Grid.ofRows
private theorem box10569_11_gram0_run0_eq : (box10569_11_start.bind (run row10569Orientation.signs 15 0x2130321021303210a0412130321091a451a4a1742130b4a8a19792a6a083)) = box10569_11_gram0_run0 := by decide +kernel

private theorem box10569_11_gram0_run : box10569_11_start.bind (run row10569Orientation.signs 15 0x2130321021303210a0412130321091a451a4a1742130b4a8a19792a6a083) = box10569_11_gram0_run0 :=
  box10569_11_gram0_run0_eq

private def box10569_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram0_run0 0 0 4 11 (-115052523533645) false).map Grid.toRows)
private def box10569_11_gram0_left : Option (Grid 12) := box10569_11_gram0_leftRows.map Grid.ofRows
private theorem box10569_11_gram0_left_eq : splitChild? row10569Orientation.signs box10569_11_gram0_run0 0 0 4 11 (-115052523533645) false = box10569_11_gram0_left := by decide +kernel

private def box10569_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram0_run0 0 0 4 11 (-115052523533645) true).map Grid.toRows)
private def box10569_11_gram0_right : Option (Grid 12) := box10569_11_gram0_rightRows.map Grid.ofRows
private theorem box10569_11_gram0_right_eq : splitChild? row10569Orientation.signs box10569_11_gram0_run0 0 0 4 11 (-115052523533645) true = box10569_11_gram0_right := by decide +kernel

private def box10569_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram0_left.bind (run row10569Orientation.signs 7 0x4380403143804310403143804031))).map Grid.toRows)
private def box10569_11_gram1_run0 : Option (Grid 12) := box10569_11_gram1_run0Rows.map Grid.ofRows
private theorem box10569_11_gram1_run0_eq : (box10569_11_gram0_left.bind (run row10569Orientation.signs 7 0x4380403143804310403143804031)) = box10569_11_gram1_run0 := by decide +kernel

private theorem box10569_11_gram1_run : box10569_11_gram0_left.bind (run row10569Orientation.signs 7 0x4380403143804310403143804031) = box10569_11_gram1_run0 :=
  box10569_11_gram1_run0_eq

private def box10569_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram1_run0 0 0 7 8 (82988792298378) false).map Grid.toRows)
private def box10569_11_gram1_left : Option (Grid 12) := box10569_11_gram1_leftRows.map Grid.ofRows
private theorem box10569_11_gram1_left_eq : splitChild? row10569Orientation.signs box10569_11_gram1_run0 0 0 7 8 (82988792298378) false = box10569_11_gram1_left := by decide +kernel

private def box10569_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram1_run0 0 0 7 8 (82988792298378) true).map Grid.toRows)
private def box10569_11_gram1_right : Option (Grid 12) := box10569_11_gram1_rightRows.map Grid.ofRows
private theorem box10569_11_gram1_right_eq : splitChild? row10569Orientation.signs box10569_11_gram1_run0 0 0 7 8 (82988792298378) true = box10569_11_gram1_right := by decide +kernel

private def box10569_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874))).map Grid.toRows)
private def box10569_11_gram2_run0 : Option (Grid 12) := box10569_11_gram2_run0Rows.map Grid.ofRows
private theorem box10569_11_gram2_run0_eq : (box10569_11_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874)) = box10569_11_gram2_run0 := by decide +kernel

private theorem box10569_11_gram2_run : box10569_11_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874) = box10569_11_gram2_run0 :=
  box10569_11_gram2_run0_eq

def box10569_11_gram2 : Tree 12 := .close 8 0xb29692b5b295b9849874b4a898a7a874
private theorem box10569_11_gram2_checked : box10569_11_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram2_run (by decide +kernel)

private def box10569_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram1_right.bind (run row10569Orientation.signs 7 0x87a34310a38790a4817440314310))).map Grid.toRows)
private def box10569_11_gram3_run0 : Option (Grid 12) := box10569_11_gram3_run0Rows.map Grid.ofRows
private theorem box10569_11_gram3_run0_eq : (box10569_11_gram1_right.bind (run row10569Orientation.signs 7 0x87a34310a38790a4817440314310)) = box10569_11_gram3_run0 := by decide +kernel

private theorem box10569_11_gram3_run : box10569_11_gram1_right.bind (run row10569Orientation.signs 7 0x87a34310a38790a4817440314310) = box10569_11_gram3_run0 :=
  box10569_11_gram3_run0_eq

private def box10569_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram3_run0 0 0 4 11 (-159830800097918) false).map Grid.toRows)
private def box10569_11_gram3_left : Option (Grid 12) := box10569_11_gram3_leftRows.map Grid.ofRows
private theorem box10569_11_gram3_left_eq : splitChild? row10569Orientation.signs box10569_11_gram3_run0 0 0 4 11 (-159830800097918) false = box10569_11_gram3_left := by decide +kernel

private def box10569_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram3_run0 0 0 4 11 (-159830800097918) true).map Grid.toRows)
private def box10569_11_gram3_right : Option (Grid 12) := box10569_11_gram3_rightRows.map Grid.ofRows
private theorem box10569_11_gram3_right_eq : splitChild? row10569Orientation.signs box10569_11_gram3_run0 0 0 4 11 (-159830800097918) true = box10569_11_gram3_right := by decide +kernel

private def box10569_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram3_left.bind (run row10569Orientation.signs 32 0x40b8b096907490547054807370435062605240314380b4507540652043b860a8b0a550b4b384b0848073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184))).map Grid.toRows)
private def box10569_11_gram4_run0 : Option (Grid 12) := box10569_11_gram4_run0Rows.map Grid.ofRows
private theorem box10569_11_gram4_run0_eq : (box10569_11_gram3_left.bind (run row10569Orientation.signs 32 0x40b8b096907490547054807370435062605240314380b4507540652043b860a8b0a550b4b384b0848073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184)) = box10569_11_gram4_run0 := by decide +kernel

private def box10569_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram4_run0.bind (run row10569Orientation.signs 12 0x40b8b096907490547054807370435062605240314380b450))).map Grid.toRows)
private def box10569_11_gram4_run32 : Option (Grid 12) := box10569_11_gram4_run32Rows.map Grid.ofRows
private theorem box10569_11_gram4_run32_eq : (box10569_11_gram4_run0.bind (run row10569Orientation.signs 12 0x40b8b096907490547054807370435062605240314380b450)) = box10569_11_gram4_run32 := by decide +kernel

private theorem box10569_11_gram4_run : box10569_11_gram3_left.bind (run row10569Orientation.signs 44 0x40b8b096907490547054807370435062605240314380b4507540652043b860a8b0a550b4b384b0848073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184) = box10569_11_gram4_run32 :=
  run_from_eq row10569Orientation.signs 32 12 0x40b8b096907490547054807370435062605240314380b4507540652043b860a8b0a550b4b384b0848073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184 box10569_11_gram4_run0_eq (box10569_11_gram4_run32_eq)

def box10569_11_gram4 : Tree 12 := .close 44 0x40b8b096907490547054807370435062605240314380b4507540652043b860a8b0a550b4b384b0848073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b7a4ba94b984b384b184
private theorem box10569_11_gram4_checked : box10569_11_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram4_run (by decide +kernel)

private theorem box10569_11_gram5_run : box10569_11_gram3_right.bind (run row10569Orientation.signs 0 0x0) = box10569_11_gram3_right :=
  run_from_zero row10569Orientation.signs 0 box10569_11_gram3_right

private def box10569_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram3_right 0 0 7 8 (108911775327202) false).map Grid.toRows)
private def box10569_11_gram5_left : Option (Grid 12) := box10569_11_gram5_leftRows.map Grid.ofRows
private theorem box10569_11_gram5_left_eq : splitChild? row10569Orientation.signs box10569_11_gram3_right 0 0 7 8 (108911775327202) false = box10569_11_gram5_left := by decide +kernel

private def box10569_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram3_right 0 0 7 8 (108911775327202) true).map Grid.toRows)
private def box10569_11_gram5_right : Option (Grid 12) := box10569_11_gram5_rightRows.map Grid.ofRows
private theorem box10569_11_gram5_right_eq : splitChild? row10569Orientation.signs box10569_11_gram3_right 0 0 7 8 (108911775327202) true = box10569_11_gram5_right := by decide +kernel

private def box10569_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram5_left.bind (run row10569Orientation.signs 24 0x72b1b7917291923172902130321021b9b9a8b7a892b6b296b295b98498749031723098a793a7a387b184a87481747083))).map Grid.toRows)
private def box10569_11_gram6_run0 : Option (Grid 12) := box10569_11_gram6_run0Rows.map Grid.ofRows
private theorem box10569_11_gram6_run0_eq : (box10569_11_gram5_left.bind (run row10569Orientation.signs 24 0x72b1b7917291923172902130321021b9b9a8b7a892b6b296b295b98498749031723098a793a7a387b184a87481747083)) = box10569_11_gram6_run0 := by decide +kernel

private theorem box10569_11_gram6_run : box10569_11_gram5_left.bind (run row10569Orientation.signs 24 0x72b1b7917291923172902130321021b9b9a8b7a892b6b296b295b98498749031723098a793a7a387b184a87481747083) = box10569_11_gram6_run0 :=
  box10569_11_gram6_run0_eq

def box10569_11_gram6 : Tree 12 := .close 24 0x72b1b7917291923172902130321021b9b9a8b7a892b6b296b295b98498749031723098a793a7a387b184a87481747083
private theorem box10569_11_gram6_checked : box10569_11_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram6_run (by decide +kernel)

private def box10569_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram5_right.bind (run row10569Orientation.signs 20 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a4a17487a37183a38798748174a873))).map Grid.toRows)
private def box10569_11_gram7_run0 : Option (Grid 12) := box10569_11_gram7_run0Rows.map Grid.ofRows
private theorem box10569_11_gram7_run0_eq : (box10569_11_gram5_right.bind (run row10569Orientation.signs 20 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a4a17487a37183a38798748174a873)) = box10569_11_gram7_run0 := by decide +kernel

private theorem box10569_11_gram7_run : box10569_11_gram5_right.bind (run row10569Orientation.signs 20 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a4a17487a37183a38798748174a873) = box10569_11_gram7_run0 :=
  box10569_11_gram7_run0_eq

private def box10569_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram7_run0 0 0 4 11 (-137441661815782) false).map Grid.toRows)
private def box10569_11_gram7_left : Option (Grid 12) := box10569_11_gram7_leftRows.map Grid.ofRows
private theorem box10569_11_gram7_left_eq : splitChild? row10569Orientation.signs box10569_11_gram7_run0 0 0 4 11 (-137441661815782) false = box10569_11_gram7_left := by decide +kernel

private def box10569_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram7_run0 0 0 4 11 (-137441661815782) true).map Grid.toRows)
private def box10569_11_gram7_right : Option (Grid 12) := box10569_11_gram7_rightRows.map Grid.ofRows
private theorem box10569_11_gram7_right_eq : splitChild? row10569Orientation.signs box10569_11_gram7_run0 0 0 4 11 (-137441661815782) true = box10569_11_gram7_right := by decide +kernel

private def box10569_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram7_left.bind (run row10569Orientation.signs 29 0x40b8b062b2919260213060a890a4b984b17498a380a3903140313290923086ba43b8b3a893a8a3974397b9a4b7a490a4ba84b1849031403186a0))).map Grid.toRows)
private def box10569_11_gram8_run0 : Option (Grid 12) := box10569_11_gram8_run0Rows.map Grid.ofRows
private theorem box10569_11_gram8_run0_eq : (box10569_11_gram7_left.bind (run row10569Orientation.signs 29 0x40b8b062b2919260213060a890a4b984b17498a380a3903140313290923086ba43b8b3a893a8a3974397b9a4b7a490a4ba84b1849031403186a0)) = box10569_11_gram8_run0 := by decide +kernel

private theorem box10569_11_gram8_run : box10569_11_gram7_left.bind (run row10569Orientation.signs 29 0x40b8b062b2919260213060a890a4b984b17498a380a3903140313290923086ba43b8b3a893a8a3974397b9a4b7a490a4ba84b1849031403186a0) = box10569_11_gram8_run0 :=
  box10569_11_gram8_run0_eq

def box10569_11_gram8 : Tree 12 := .close 29 0x40b8b062b2919260213060a890a4b984b17498a380a3903140313290923086ba43b8b3a893a8a3974397b9a4b7a490a4ba84b1849031403186a0
private theorem box10569_11_gram8_checked : box10569_11_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram8_run (by decide +kernel)

private def box10569_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram7_right.bind (run row10569Orientation.signs 20 0x439787a3903193a893a7a39793a893a7a39793a893a7a39793a893a7a397b7a893a893a7a397b184))).map Grid.toRows)
private def box10569_11_gram9_run0 : Option (Grid 12) := box10569_11_gram9_run0Rows.map Grid.ofRows
private theorem box10569_11_gram9_run0_eq : (box10569_11_gram7_right.bind (run row10569Orientation.signs 20 0x439787a3903193a893a7a39793a893a7a39793a893a7a39793a893a7a397b7a893a893a7a397b184)) = box10569_11_gram9_run0 := by decide +kernel

private theorem box10569_11_gram9_run : box10569_11_gram7_right.bind (run row10569Orientation.signs 20 0x439787a3903193a893a7a39793a893a7a39793a893a7a39793a893a7a397b7a893a893a7a397b184) = box10569_11_gram9_run0 :=
  box10569_11_gram9_run0_eq

private def box10569_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram9_run0 0 0 4 11 (-126247092674714) false).map Grid.toRows)
private def box10569_11_gram9_left : Option (Grid 12) := box10569_11_gram9_leftRows.map Grid.ofRows
private theorem box10569_11_gram9_left_eq : splitChild? row10569Orientation.signs box10569_11_gram9_run0 0 0 4 11 (-126247092674714) false = box10569_11_gram9_left := by decide +kernel

private def box10569_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram9_run0 0 0 4 11 (-126247092674714) true).map Grid.toRows)
private def box10569_11_gram9_right : Option (Grid 12) := box10569_11_gram9_rightRows.map Grid.ofRows
private theorem box10569_11_gram9_right_eq : splitChild? row10569Orientation.signs box10569_11_gram9_run0 0 0 4 11 (-126247092674714) true = box10569_11_gram9_right := by decide +kernel

private def box10569_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291926332902130926363903290926063a860a886a0639086ba60a8b29590a4ba94b974b741403186a086ba43b8b3a8ba94b184b97480a3b7419230))).map Grid.toRows)
private def box10569_11_gram10_run0 : Option (Grid 12) := box10569_11_gram10_run0Rows.map Grid.ofRows
private theorem box10569_11_gram10_run0_eq : (box10569_11_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291926332902130926363903290926063a860a886a0639086ba60a8b29590a4ba94b974b741403186a086ba43b8b3a8ba94b184b97480a3b7419230)) = box10569_11_gram10_run0 := by decide +kernel

private theorem box10569_11_gram10_run : box10569_11_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291926332902130926363903290926063a860a886a0639086ba60a8b29590a4ba94b974b741403186a086ba43b8b3a8ba94b184b97480a3b7419230) = box10569_11_gram10_run0 :=
  box10569_11_gram10_run0_eq

def box10569_11_gram10 : Tree 12 := .close 32 0x40b8b062b291926332902130926363903290926063a860a886a0639086ba60a8b29590a4ba94b974b741403186a086ba43b8b3a8ba94b184b97480a3b7419230
private theorem box10569_11_gram10_checked : box10569_11_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram10_run (by decide +kernel)

private def box10569_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94))).map Grid.toRows)
private def box10569_11_gram11_run0 : Option (Grid 12) := box10569_11_gram11_run0Rows.map Grid.ofRows
private theorem box10569_11_gram11_run0_eq : (box10569_11_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94)) = box10569_11_gram11_run0 := by decide +kernel

private theorem box10569_11_gram11_run : box10569_11_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94) = box10569_11_gram11_run0 :=
  box10569_11_gram11_run0_eq

private def box10569_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram11_run0 0 0 7 8 (118437800740869) false).map Grid.toRows)
private def box10569_11_gram11_left : Option (Grid 12) := box10569_11_gram11_leftRows.map Grid.ofRows
private theorem box10569_11_gram11_left_eq : splitChild? row10569Orientation.signs box10569_11_gram11_run0 0 0 7 8 (118437800740869) false = box10569_11_gram11_left := by decide +kernel

private def box10569_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram11_run0 0 0 7 8 (118437800740869) true).map Grid.toRows)
private def box10569_11_gram11_right : Option (Grid 12) := box10569_11_gram11_rightRows.map Grid.ofRows
private theorem box10569_11_gram11_right_eq : splitChild? row10569Orientation.signs box10569_11_gram11_run0 0 0 7 8 (118437800740869) true = box10569_11_gram11_right := by decide +kernel

private def box10569_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram11_left.bind (run row10569Orientation.signs 10 0xb09690a4b984b0849874b062403160a898a74387))).map Grid.toRows)
private def box10569_11_gram12_run0 : Option (Grid 12) := box10569_11_gram12_run0Rows.map Grid.ofRows
private theorem box10569_11_gram12_run0_eq : (box10569_11_gram11_left.bind (run row10569Orientation.signs 10 0xb09690a4b984b0849874b062403160a898a74387)) = box10569_11_gram12_run0 := by decide +kernel

private theorem box10569_11_gram12_run : box10569_11_gram11_left.bind (run row10569Orientation.signs 10 0xb09690a4b984b0849874b062403160a898a74387) = box10569_11_gram12_run0 :=
  box10569_11_gram12_run0_eq

def box10569_11_gram12 : Tree 12 := .close 10 0xb09690a4b984b0849874b062403160a898a74387
private theorem box10569_11_gram12_checked : box10569_11_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram12_run (by decide +kernel)

private def box10569_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram11_right.bind (run row10569Orientation.signs 18 0xb09690a4b984b084987487a3b0629031403143a993a860a893a7a387438798a49874a873))).map Grid.toRows)
private def box10569_11_gram13_run0 : Option (Grid 12) := box10569_11_gram13_run0Rows.map Grid.ofRows
private theorem box10569_11_gram13_run0_eq : (box10569_11_gram11_right.bind (run row10569Orientation.signs 18 0xb09690a4b984b084987487a3b0629031403143a993a860a893a7a387438798a49874a873)) = box10569_11_gram13_run0 := by decide +kernel

private theorem box10569_11_gram13_run : box10569_11_gram11_right.bind (run row10569Orientation.signs 18 0xb09690a4b984b084987487a3b0629031403143a993a860a893a7a387438798a49874a873) = box10569_11_gram13_run0 :=
  box10569_11_gram13_run0_eq

def box10569_11_gram13 : Tree 12 := .close 18 0xb09690a4b984b084987487a3b0629031403143a993a860a893a7a387438798a49874a873
private theorem box10569_11_gram13_checked : box10569_11_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram13_run (by decide +kernel)

def box10569_11_gram11 : Tree 12 := .split 3 0x86ba86b4ba94 7 8 (118437800740869) box10569_11_gram12 box10569_11_gram13
private theorem box10569_11_gram11_checked : box10569_11_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram11_run box10569_11_gram11_left_eq box10569_11_gram11_right_eq box10569_11_gram12_checked box10569_11_gram13_checked

def box10569_11_gram9 : Tree 12 := .split 20 0x439787a3903193a893a7a39793a893a7a39793a893a7a39793a893a7a397b7a893a893a7a397b184 4 11 (-126247092674714) box10569_11_gram10 box10569_11_gram11
private theorem box10569_11_gram9_checked : box10569_11_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram9_run box10569_11_gram9_left_eq box10569_11_gram9_right_eq box10569_11_gram10_checked box10569_11_gram11_checked

def box10569_11_gram7 : Tree 12 := .split 20 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a4a17487a37183a38798748174a873 4 11 (-137441661815782) box10569_11_gram8 box10569_11_gram9
private theorem box10569_11_gram7_checked : box10569_11_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram7_run box10569_11_gram7_left_eq box10569_11_gram7_right_eq box10569_11_gram8_checked box10569_11_gram9_checked

def box10569_11_gram5 : Tree 12 := .split 0 0x0 7 8 (108911775327202) box10569_11_gram6 box10569_11_gram7
private theorem box10569_11_gram5_checked : box10569_11_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram5_run box10569_11_gram5_left_eq box10569_11_gram5_right_eq box10569_11_gram6_checked box10569_11_gram7_checked

def box10569_11_gram3 : Tree 12 := .split 7 0x87a34310a38790a4817440314310 4 11 (-159830800097918) box10569_11_gram4 box10569_11_gram5
private theorem box10569_11_gram3_checked : box10569_11_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram3_run box10569_11_gram3_left_eq box10569_11_gram3_right_eq box10569_11_gram4_checked box10569_11_gram5_checked

def box10569_11_gram1 : Tree 12 := .split 7 0x4380403143804310403143804031 7 8 (82988792298378) box10569_11_gram2 box10569_11_gram3
private theorem box10569_11_gram1_checked : box10569_11_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram1_run box10569_11_gram1_left_eq box10569_11_gram1_right_eq box10569_11_gram2_checked box10569_11_gram3_checked

private def box10569_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram0_right.bind (run row10569Orientation.signs 14 0x40314380431040314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10569_11_gram14_run0 : Option (Grid 12) := box10569_11_gram14_run0Rows.map Grid.ofRows
private theorem box10569_11_gram14_run0_eq : (box10569_11_gram0_right.bind (run row10569Orientation.signs 14 0x40314380431040314380431040314380431040314380431040314380)) = box10569_11_gram14_run0 := by decide +kernel

private theorem box10569_11_gram14_run : box10569_11_gram0_right.bind (run row10569Orientation.signs 14 0x40314380431040314380431040314380431040314380431040314380) = box10569_11_gram14_run0 :=
  box10569_11_gram14_run0_eq

private def box10569_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram14_run0 0 0 7 8 (82988792298378) false).map Grid.toRows)
private def box10569_11_gram14_left : Option (Grid 12) := box10569_11_gram14_leftRows.map Grid.ofRows
private theorem box10569_11_gram14_left_eq : splitChild? row10569Orientation.signs box10569_11_gram14_run0 0 0 7 8 (82988792298378) false = box10569_11_gram14_left := by decide +kernel

private def box10569_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram14_run0 0 0 7 8 (82988792298378) true).map Grid.toRows)
private def box10569_11_gram14_right : Option (Grid 12) := box10569_11_gram14_rightRows.map Grid.ofRows
private theorem box10569_11_gram14_right_eq : splitChild? row10569Orientation.signs box10569_11_gram14_run0 0 0 7 8 (82988792298378) true = box10569_11_gram14_right := by decide +kernel

private def box10569_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram14_left.bind (run row10569Orientation.signs 32 0x312021a882963296a29582959384814386a063a021a06390a38092306320431060a893849084a0744371804190317031403186a091a4a8949874a174718370834381a081431098a78174817340314310))).map Grid.toRows)
private def box10569_11_gram15_run0 : Option (Grid 12) := box10569_11_gram15_run0Rows.map Grid.ofRows
private theorem box10569_11_gram15_run0_eq : (box10569_11_gram14_left.bind (run row10569Orientation.signs 32 0x312021a882963296a29582959384814386a063a021a06390a38092306320431060a893849084a0744371804190317031403186a091a4a8949874a174718370834381a081431098a78174817340314310)) = box10569_11_gram15_run0 := by decide +kernel

private def box10569_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram15_run0.bind (run row10569Orientation.signs 8 0x312021a882963296a295829593848143))).map Grid.toRows)
private def box10569_11_gram15_run32 : Option (Grid 12) := box10569_11_gram15_run32Rows.map Grid.ofRows
private theorem box10569_11_gram15_run32_eq : (box10569_11_gram15_run0.bind (run row10569Orientation.signs 8 0x312021a882963296a295829593848143)) = box10569_11_gram15_run32 := by decide +kernel

private theorem box10569_11_gram15_run : box10569_11_gram14_left.bind (run row10569Orientation.signs 40 0x312021a882963296a29582959384814386a063a021a06390a38092306320431060a893849084a0744371804190317031403186a091a4a8949874a174718370834381a081431098a78174817340314310) = box10569_11_gram15_run32 :=
  run_from_eq row10569Orientation.signs 32 8 0x312021a882963296a29582959384814386a063a021a06390a38092306320431060a893849084a0744371804190317031403186a091a4a8949874a174718370834381a081431098a78174817340314310 box10569_11_gram15_run0_eq (box10569_11_gram15_run32_eq)

def box10569_11_gram15 : Tree 12 := .close 40 0x312021a882963296a29582959384814386a063a021a06390a38092306320431060a893849084a0744371804190317031403186a091a4a8949874a174718370834381a081431098a78174817340314310
private theorem box10569_11_gram15_checked : box10569_11_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram15_run (by decide +kernel)

private def box10569_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram14_right.bind (run row10569Orientation.signs 2 0x87a39874))).map Grid.toRows)
private def box10569_11_gram16_run0 : Option (Grid 12) := box10569_11_gram16_run0Rows.map Grid.ofRows
private theorem box10569_11_gram16_run0_eq : (box10569_11_gram14_right.bind (run row10569Orientation.signs 2 0x87a39874)) = box10569_11_gram16_run0 := by decide +kernel

private theorem box10569_11_gram16_run : box10569_11_gram14_right.bind (run row10569Orientation.signs 2 0x87a39874) = box10569_11_gram16_run0 :=
  box10569_11_gram16_run0_eq

private def box10569_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram16_run0 0 0 4 11 (-70274246969372) false).map Grid.toRows)
private def box10569_11_gram16_left : Option (Grid 12) := box10569_11_gram16_leftRows.map Grid.ofRows
private theorem box10569_11_gram16_left_eq : splitChild? row10569Orientation.signs box10569_11_gram16_run0 0 0 4 11 (-70274246969372) false = box10569_11_gram16_left := by decide +kernel

private def box10569_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram16_run0 0 0 4 11 (-70274246969372) true).map Grid.toRows)
private def box10569_11_gram16_right : Option (Grid 12) := box10569_11_gram16_rightRows.map Grid.ofRows
private theorem box10569_11_gram16_right_eq : splitChild? row10569Orientation.signs box10569_11_gram16_run0 0 0 4 11 (-70274246969372) true = box10569_11_gram16_right := by decide +kernel

private theorem box10569_11_gram17_run : box10569_11_gram16_left.bind (run row10569Orientation.signs 0 0x0) = box10569_11_gram16_left :=
  run_from_zero row10569Orientation.signs 0 box10569_11_gram16_left

private def box10569_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram16_left 0 0 7 8 (108911775327202) false).map Grid.toRows)
private def box10569_11_gram17_left : Option (Grid 12) := box10569_11_gram17_leftRows.map Grid.ofRows
private theorem box10569_11_gram17_left_eq : splitChild? row10569Orientation.signs box10569_11_gram16_left 0 0 7 8 (108911775327202) false = box10569_11_gram17_left := by decide +kernel

private def box10569_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram16_left 0 0 7 8 (108911775327202) true).map Grid.toRows)
private def box10569_11_gram17_right : Option (Grid 12) := box10569_11_gram17_rightRows.map Grid.ofRows
private theorem box10569_11_gram17_right_eq : splitChild? row10569Orientation.signs box10569_11_gram16_left 0 0 7 8 (108911775327202) true = box10569_11_gram17_right := by decide +kernel

private def box10569_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram17_left.bind (run row10569Orientation.signs 8 0x60a8a894987486a0b7a898a7a8748174))).map Grid.toRows)
private def box10569_11_gram18_run0 : Option (Grid 12) := box10569_11_gram18_run0Rows.map Grid.ofRows
private theorem box10569_11_gram18_run0_eq : (box10569_11_gram17_left.bind (run row10569Orientation.signs 8 0x60a8a894987486a0b7a898a7a8748174)) = box10569_11_gram18_run0 := by decide +kernel

private theorem box10569_11_gram18_run : box10569_11_gram17_left.bind (run row10569Orientation.signs 8 0x60a8a894987486a0b7a898a7a8748174) = box10569_11_gram18_run0 :=
  box10569_11_gram18_run0_eq

private def box10569_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram18_run0 0 0 4 11 (-92663385251509) false).map Grid.toRows)
private def box10569_11_gram18_left : Option (Grid 12) := box10569_11_gram18_leftRows.map Grid.ofRows
private theorem box10569_11_gram18_left_eq : splitChild? row10569Orientation.signs box10569_11_gram18_run0 0 0 4 11 (-92663385251509) false = box10569_11_gram18_left := by decide +kernel

private def box10569_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram18_run0 0 0 4 11 (-92663385251509) true).map Grid.toRows)
private def box10569_11_gram18_right : Option (Grid 12) := box10569_11_gram18_rightRows.map Grid.ofRows
private theorem box10569_11_gram18_right_eq : splitChild? row10569Orientation.signs box10569_11_gram18_run0 0 0 4 11 (-92663385251509) true = box10569_11_gram18_right := by decide +kernel

private def box10569_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram18_left.bind (run row10569Orientation.signs 13 0x312021b661a46184b291612064b921b992b6b295b984b184b174))).map Grid.toRows)
private def box10569_11_gram19_run0 : Option (Grid 12) := box10569_11_gram19_run0Rows.map Grid.ofRows
private theorem box10569_11_gram19_run0_eq : (box10569_11_gram18_left.bind (run row10569Orientation.signs 13 0x312021b661a46184b291612064b921b992b6b295b984b184b174)) = box10569_11_gram19_run0 := by decide +kernel

private theorem box10569_11_gram19_run : box10569_11_gram18_left.bind (run row10569Orientation.signs 13 0x312021b661a46184b291612064b921b992b6b295b984b184b174) = box10569_11_gram19_run0 :=
  box10569_11_gram19_run0_eq

def box10569_11_gram19 : Tree 12 := .close 13 0x312021b661a46184b291612064b921b992b6b295b984b184b174
private theorem box10569_11_gram19_checked : box10569_11_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram19_run (by decide +kernel)

private theorem box10569_11_gram20_run : box10569_11_gram18_right.bind (run row10569Orientation.signs 0 0x0) = box10569_11_gram18_right :=
  run_from_zero row10569Orientation.signs 0 box10569_11_gram18_right

private def box10569_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram18_right 0 0 7 8 (95950283812790) false).map Grid.toRows)
private def box10569_11_gram20_left : Option (Grid 12) := box10569_11_gram20_leftRows.map Grid.ofRows
private theorem box10569_11_gram20_left_eq : splitChild? row10569Orientation.signs box10569_11_gram18_right 0 0 7 8 (95950283812790) false = box10569_11_gram20_left := by decide +kernel

private def box10569_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram18_right 0 0 7 8 (95950283812790) true).map Grid.toRows)
private def box10569_11_gram20_right : Option (Grid 12) := box10569_11_gram20_rightRows.map Grid.ofRows
private theorem box10569_11_gram20_right_eq : splitChild? row10569Orientation.signs box10569_11_gram18_right 0 0 7 8 (95950283812790) true = box10569_11_gram20_right := by decide +kernel

private def box10569_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram20_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_11_gram21_run0 : Option (Grid 12) := box10569_11_gram21_run0Rows.map Grid.ofRows
private theorem box10569_11_gram21_run0_eq : (box10569_11_gram20_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_11_gram21_run0 := by decide +kernel

private theorem box10569_11_gram21_run : box10569_11_gram20_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_11_gram21_run0 :=
  box10569_11_gram21_run0_eq

def box10569_11_gram21 : Tree 12 := .close 2 0x30414387
private theorem box10569_11_gram21_checked : box10569_11_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram21_run (by decide +kernel)

private def box10569_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram20_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_11_gram22_run0 : Option (Grid 12) := box10569_11_gram22_run0Rows.map Grid.ofRows
private theorem box10569_11_gram22_run0_eq : (box10569_11_gram20_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_11_gram22_run0 := by decide +kernel

private theorem box10569_11_gram22_run : box10569_11_gram20_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_11_gram22_run0 :=
  box10569_11_gram22_run0_eq

def box10569_11_gram22 : Tree 12 := .close 2 0x30414387
private theorem box10569_11_gram22_checked : box10569_11_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram22_run (by decide +kernel)

def box10569_11_gram20 : Tree 12 := .split 0 0x0 7 8 (95950283812790) box10569_11_gram21 box10569_11_gram22
private theorem box10569_11_gram20_checked : box10569_11_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram20_run box10569_11_gram20_left_eq box10569_11_gram20_right_eq box10569_11_gram21_checked box10569_11_gram22_checked

def box10569_11_gram18 : Tree 12 := .split 8 0x60a8a894987486a0b7a898a7a8748174 4 11 (-92663385251509) box10569_11_gram19 box10569_11_gram20
private theorem box10569_11_gram18_checked : box10569_11_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram18_run box10569_11_gram18_left_eq box10569_11_gram18_right_eq box10569_11_gram19_checked box10569_11_gram20_checked

private def box10569_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram17_right.bind (run row10569Orientation.signs 30 0x4397b0a680a393a860a893a7a39793a870a893a7a397b791a04186a093a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873))).map Grid.toRows)
private def box10569_11_gram23_run0 : Option (Grid 12) := box10569_11_gram23_run0Rows.map Grid.ofRows
private theorem box10569_11_gram23_run0_eq : (box10569_11_gram17_right.bind (run row10569Orientation.signs 30 0x4397b0a680a393a860a893a7a39793a870a893a7a397b791a04186a093a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873)) = box10569_11_gram23_run0 := by decide +kernel

private theorem box10569_11_gram23_run : box10569_11_gram17_right.bind (run row10569Orientation.signs 30 0x4397b0a680a393a860a893a7a39793a870a893a7a397b791a04186a093a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873) = box10569_11_gram23_run0 :=
  box10569_11_gram23_run0_eq

private def box10569_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram23_run0 0 0 4 11 (-92663385251509) false).map Grid.toRows)
private def box10569_11_gram23_left : Option (Grid 12) := box10569_11_gram23_leftRows.map Grid.ofRows
private theorem box10569_11_gram23_left_eq : splitChild? row10569Orientation.signs box10569_11_gram23_run0 0 0 4 11 (-92663385251509) false = box10569_11_gram23_left := by decide +kernel

private def box10569_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram23_run0 0 0 4 11 (-92663385251509) true).map Grid.toRows)
private def box10569_11_gram23_right : Option (Grid 12) := box10569_11_gram23_rightRows.map Grid.ofRows
private theorem box10569_11_gram23_right_eq : splitChild? row10569Orientation.signs box10569_11_gram23_run0 0 0 4 11 (-92663385251509) true = box10569_11_gram23_right := by decide +kernel

private def box10569_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram23_left.bind (run row10569Orientation.signs 22 0x87a390314031431093a893a7a3974397403193a893a7a39793a893a7a39793a893a7a39793a893a7a39790a4))).map Grid.toRows)
private def box10569_11_gram24_run0 : Option (Grid 12) := box10569_11_gram24_run0Rows.map Grid.ofRows
private theorem box10569_11_gram24_run0_eq : (box10569_11_gram23_left.bind (run row10569Orientation.signs 22 0x87a390314031431093a893a7a3974397403193a893a7a39793a893a7a39793a893a7a39793a893a7a39790a4)) = box10569_11_gram24_run0 := by decide +kernel

private theorem box10569_11_gram24_run : box10569_11_gram23_left.bind (run row10569Orientation.signs 22 0x87a390314031431093a893a7a3974397403193a893a7a39793a893a7a39793a893a7a39793a893a7a39790a4) = box10569_11_gram24_run0 :=
  box10569_11_gram24_run0_eq

private def box10569_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram24_run0 0 0 4 11 (-103857954392577) false).map Grid.toRows)
private def box10569_11_gram24_left : Option (Grid 12) := box10569_11_gram24_leftRows.map Grid.ofRows
private theorem box10569_11_gram24_left_eq : splitChild? row10569Orientation.signs box10569_11_gram24_run0 0 0 4 11 (-103857954392577) false = box10569_11_gram24_left := by decide +kernel

private def box10569_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram24_run0 0 0 4 11 (-103857954392577) true).map Grid.toRows)
private def box10569_11_gram24_right : Option (Grid 12) := box10569_11_gram24_rightRows.map Grid.ofRows
private theorem box10569_11_gram24_right_eq : splitChild? row10569Orientation.signs box10569_11_gram24_run0 0 0 4 11 (-103857954392577) true = box10569_11_gram24_right := by decide +kernel

private def box10569_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram24_left.bind (run row10569Orientation.signs 3 0x90a440314310))).map Grid.toRows)
private def box10569_11_gram25_run0 : Option (Grid 12) := box10569_11_gram25_run0Rows.map Grid.ofRows
private theorem box10569_11_gram25_run0_eq : (box10569_11_gram24_left.bind (run row10569Orientation.signs 3 0x90a440314310)) = box10569_11_gram25_run0 := by decide +kernel

private theorem box10569_11_gram25_run : box10569_11_gram24_left.bind (run row10569Orientation.signs 3 0x90a440314310) = box10569_11_gram25_run0 :=
  box10569_11_gram25_run0_eq

private def box10569_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram25_run0 0 0 7 8 (118437800740869) false).map Grid.toRows)
private def box10569_11_gram25_left : Option (Grid 12) := box10569_11_gram25_leftRows.map Grid.ofRows
private theorem box10569_11_gram25_left_eq : splitChild? row10569Orientation.signs box10569_11_gram25_run0 0 0 7 8 (118437800740869) false = box10569_11_gram25_left := by decide +kernel

private def box10569_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram25_run0 0 0 7 8 (118437800740869) true).map Grid.toRows)
private def box10569_11_gram25_right : Option (Grid 12) := box10569_11_gram25_rightRows.map Grid.ofRows
private theorem box10569_11_gram25_right_eq : splitChild? row10569Orientation.signs box10569_11_gram25_run0 0 0 7 8 (118437800740869) true = box10569_11_gram25_right := by decide +kernel

private def box10569_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram25_left.bind (run row10569Orientation.signs 17 0xb09660b490a4b984b084987480a390318031403193a898a793a7a3874387a8748174))).map Grid.toRows)
private def box10569_11_gram26_run0 : Option (Grid 12) := box10569_11_gram26_run0Rows.map Grid.ofRows
private theorem box10569_11_gram26_run0_eq : (box10569_11_gram25_left.bind (run row10569Orientation.signs 17 0xb09660b490a4b984b084987480a390318031403193a898a793a7a3874387a8748174)) = box10569_11_gram26_run0 := by decide +kernel

private theorem box10569_11_gram26_run : box10569_11_gram25_left.bind (run row10569Orientation.signs 17 0xb09660b490a4b984b084987480a390318031403193a898a793a7a3874387a8748174) = box10569_11_gram26_run0 :=
  box10569_11_gram26_run0_eq

def box10569_11_gram26 : Tree 12 := .close 17 0xb09660b490a4b984b084987480a390318031403193a898a793a7a3874387a8748174
private theorem box10569_11_gram26_checked : box10569_11_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram26_run (by decide +kernel)

private def box10569_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram25_right.bind (run row10569Orientation.signs 32 0x312032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817487a3b2937183926363903290923063bab3a893a860a893a7a38798a481a4ba94ba84b9849874a17481747183a873))).map Grid.toRows)
private def box10569_11_gram27_run0 : Option (Grid 12) := box10569_11_gram27_run0Rows.map Grid.ofRows
private theorem box10569_11_gram27_run0_eq : (box10569_11_gram25_right.bind (run row10569Orientation.signs 32 0x312032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817487a3b2937183926363903290923063bab3a893a860a893a7a38798a481a4ba94ba84b9849874a17481747183a873)) = box10569_11_gram27_run0 := by decide +kernel

private def box10569_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram27_run0.bind (run row10569Orientation.signs 6 0x312032ba21b9b3a8a39792b6))).map Grid.toRows)
private def box10569_11_gram27_run32 : Option (Grid 12) := box10569_11_gram27_run32Rows.map Grid.ofRows
private theorem box10569_11_gram27_run32_eq : (box10569_11_gram27_run0.bind (run row10569Orientation.signs 6 0x312032ba21b9b3a8a39792b6)) = box10569_11_gram27_run32 := by decide +kernel

private theorem box10569_11_gram27_run : box10569_11_gram25_right.bind (run row10569Orientation.signs 38 0x312032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817487a3b2937183926363903290923063bab3a893a860a893a7a38798a481a4ba94ba84b9849874a17481747183a873) = box10569_11_gram27_run32 :=
  run_from_eq row10569Orientation.signs 32 6 0x312032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817487a3b2937183926363903290923063bab3a893a860a893a7a38798a481a4ba94ba84b9849874a17481747183a873 box10569_11_gram27_run0_eq (box10569_11_gram27_run32_eq)

def box10569_11_gram27 : Tree 12 := .close 38 0x312032ba21b9b3a8a39792b6b296a2b591a4ba94b984b1849874a174817487a3b2937183926363903290923063bab3a893a860a893a7a38798a481a4ba94ba84b9849874a17481747183a873
private theorem box10569_11_gram27_checked : box10569_11_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram27_run (by decide +kernel)

def box10569_11_gram25 : Tree 12 := .split 3 0x90a440314310 7 8 (118437800740869) box10569_11_gram26 box10569_11_gram27
private theorem box10569_11_gram25_checked : box10569_11_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram25_run box10569_11_gram25_left_eq box10569_11_gram25_right_eq box10569_11_gram26_checked box10569_11_gram27_checked

private def box10569_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram24_right.bind (run row10569Orientation.signs 8 0x213072a3329085ba90a4ba94b9849230))).map Grid.toRows)
private def box10569_11_gram28_run0 : Option (Grid 12) := box10569_11_gram28_run0Rows.map Grid.ofRows
private theorem box10569_11_gram28_run0_eq : (box10569_11_gram24_right.bind (run row10569Orientation.signs 8 0x213072a3329085ba90a4ba94b9849230)) = box10569_11_gram28_run0 := by decide +kernel

private theorem box10569_11_gram28_run : box10569_11_gram24_right.bind (run row10569Orientation.signs 8 0x213072a3329085ba90a4ba94b9849230) = box10569_11_gram28_run0 :=
  box10569_11_gram28_run0_eq

private def box10569_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram28_run0 0 0 7 8 (118437800740869) false).map Grid.toRows)
private def box10569_11_gram28_left : Option (Grid 12) := box10569_11_gram28_leftRows.map Grid.ofRows
private theorem box10569_11_gram28_left_eq : splitChild? row10569Orientation.signs box10569_11_gram28_run0 0 0 7 8 (118437800740869) false = box10569_11_gram28_left := by decide +kernel

private def box10569_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram28_run0 0 0 7 8 (118437800740869) true).map Grid.toRows)
private def box10569_11_gram28_right : Option (Grid 12) := box10569_11_gram28_rightRows.map Grid.ofRows
private theorem box10569_11_gram28_right_eq : splitChild? row10569Orientation.signs box10569_11_gram28_run0 0 0 7 8 (118437800740869) true = box10569_11_gram28_right := by decide +kernel

private def box10569_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram28_left.bind (run row10569Orientation.signs 26 0x21b992b6b296b984b18498748174b2a3a293718392b1b971b27132909230723093a898a793a7b387a387b784b184a87481747083))).map Grid.toRows)
private def box10569_11_gram29_run0 : Option (Grid 12) := box10569_11_gram29_run0Rows.map Grid.ofRows
private theorem box10569_11_gram29_run0_eq : (box10569_11_gram28_left.bind (run row10569Orientation.signs 26 0x21b992b6b296b984b18498748174b2a3a293718392b1b971b27132909230723093a898a793a7b387a387b784b184a87481747083)) = box10569_11_gram29_run0 := by decide +kernel

private theorem box10569_11_gram29_run : box10569_11_gram28_left.bind (run row10569Orientation.signs 26 0x21b992b6b296b984b18498748174b2a3a293718392b1b971b27132909230723093a898a793a7b387a387b784b184a87481747083) = box10569_11_gram29_run0 :=
  box10569_11_gram29_run0_eq

def box10569_11_gram29 : Tree 12 := .close 26 0x21b992b6b296b984b18498748174b2a3a293718392b1b971b27132909230723093a898a793a7b387a387b784b184a87481747083
private theorem box10569_11_gram29_checked : box10569_11_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram29_run (by decide +kernel)

private def box10569_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram28_right.bind (run row10569Orientation.signs 30 0xb062605250a860b4b08465a380a3b293a0939031403163903290923085ba63ba53ba43a9b3a893a863a853a893a7a3874387ba94ba84b9849874a873))).map Grid.toRows)
private def box10569_11_gram30_run0 : Option (Grid 12) := box10569_11_gram30_run0Rows.map Grid.ofRows
private theorem box10569_11_gram30_run0_eq : (box10569_11_gram28_right.bind (run row10569Orientation.signs 30 0xb062605250a860b4b08465a380a3b293a0939031403163903290923085ba63ba53ba43a9b3a893a863a853a893a7a3874387ba94ba84b9849874a873)) = box10569_11_gram30_run0 := by decide +kernel

private theorem box10569_11_gram30_run : box10569_11_gram28_right.bind (run row10569Orientation.signs 30 0xb062605250a860b4b08465a380a3b293a0939031403163903290923085ba63ba53ba43a9b3a893a863a853a893a7a3874387ba94ba84b9849874a873) = box10569_11_gram30_run0 :=
  box10569_11_gram30_run0_eq

def box10569_11_gram30 : Tree 12 := .close 30 0xb062605250a860b4b08465a380a3b293a0939031403163903290923085ba63ba53ba43a9b3a893a863a853a893a7a3874387ba94ba84b9849874a873
private theorem box10569_11_gram30_checked : box10569_11_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram30_run (by decide +kernel)

def box10569_11_gram28 : Tree 12 := .split 8 0x213072a3329085ba90a4ba94b9849230 7 8 (118437800740869) box10569_11_gram29 box10569_11_gram30
private theorem box10569_11_gram28_checked : box10569_11_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram28_run box10569_11_gram28_left_eq box10569_11_gram28_right_eq box10569_11_gram29_checked box10569_11_gram30_checked

def box10569_11_gram24 : Tree 12 := .split 22 0x87a390314031431093a893a7a3974397403193a893a7a39793a893a7a39793a893a7a39793a893a7a39790a4 4 11 (-103857954392577) box10569_11_gram25 box10569_11_gram28
private theorem box10569_11_gram24_checked : box10569_11_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram24_run box10569_11_gram24_left_eq box10569_11_gram24_right_eq box10569_11_gram25_checked box10569_11_gram28_checked

private def box10569_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram23_right.bind (run row10569Orientation.signs 15 0x439787a3903193a7a39785ba93a893a7a39790a4ba94b984b07470834031))).map Grid.toRows)
private def box10569_11_gram31_run0 : Option (Grid 12) := box10569_11_gram31_run0Rows.map Grid.ofRows
private theorem box10569_11_gram31_run0_eq : (box10569_11_gram23_right.bind (run row10569Orientation.signs 15 0x439787a3903193a7a39785ba93a893a7a39790a4ba94b984b07470834031)) = box10569_11_gram31_run0 := by decide +kernel

private theorem box10569_11_gram31_run : box10569_11_gram23_right.bind (run row10569Orientation.signs 15 0x439787a3903193a7a39785ba93a893a7a39790a4ba94b984b07470834031) = box10569_11_gram31_run0 :=
  box10569_11_gram31_run0_eq

private def box10569_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram31_run0 0 0 4 11 (-81468816110441) false).map Grid.toRows)
private def box10569_11_gram31_left : Option (Grid 12) := box10569_11_gram31_leftRows.map Grid.ofRows
private theorem box10569_11_gram31_left_eq : splitChild? row10569Orientation.signs box10569_11_gram31_run0 0 0 4 11 (-81468816110441) false = box10569_11_gram31_left := by decide +kernel

private def box10569_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram31_run0 0 0 4 11 (-81468816110441) true).map Grid.toRows)
private def box10569_11_gram31_right : Option (Grid 12) := box10569_11_gram31_rightRows.map Grid.ofRows
private theorem box10569_11_gram31_right_eq : splitChild? row10569Orientation.signs box10569_11_gram31_run0 0 0 4 11 (-81468816110441) true = box10569_11_gram31_right := by decide +kernel

private def box10569_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram31_left.bind (run row10569Orientation.signs 8 0x86ba85bab2a698b490a4ba9440314310))).map Grid.toRows)
private def box10569_11_gram32_run0 : Option (Grid 12) := box10569_11_gram32_run0Rows.map Grid.ofRows
private theorem box10569_11_gram32_run0_eq : (box10569_11_gram31_left.bind (run row10569Orientation.signs 8 0x86ba85bab2a698b490a4ba9440314310)) = box10569_11_gram32_run0 := by decide +kernel

private theorem box10569_11_gram32_run : box10569_11_gram31_left.bind (run row10569Orientation.signs 8 0x86ba85bab2a698b490a4ba9440314310) = box10569_11_gram32_run0 :=
  box10569_11_gram32_run0_eq

private def box10569_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram32_run0 0 0 7 8 (118437800740869) false).map Grid.toRows)
private def box10569_11_gram32_left : Option (Grid 12) := box10569_11_gram32_leftRows.map Grid.ofRows
private theorem box10569_11_gram32_left_eq : splitChild? row10569Orientation.signs box10569_11_gram32_run0 0 0 7 8 (118437800740869) false = box10569_11_gram32_left := by decide +kernel

private def box10569_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram32_run0 0 0 7 8 (118437800740869) true).map Grid.toRows)
private def box10569_11_gram32_right : Option (Grid 12) := box10569_11_gram32_rightRows.map Grid.ofRows
private theorem box10569_11_gram32_right_eq : splitChild? row10569Orientation.signs box10569_11_gram32_run0 0 0 7 8 (118437800740869) true = box10569_11_gram32_right := by decide +kernel

private def box10569_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram32_left.bind (run row10569Orientation.signs 17 0xb09690b460b490a4b084b06260528031403164b965a850a84387b984a87498748174))).map Grid.toRows)
private def box10569_11_gram33_run0 : Option (Grid 12) := box10569_11_gram33_run0Rows.map Grid.ofRows
private theorem box10569_11_gram33_run0_eq : (box10569_11_gram32_left.bind (run row10569Orientation.signs 17 0xb09690b460b490a4b084b06260528031403164b965a850a84387b984a87498748174)) = box10569_11_gram33_run0 := by decide +kernel

private theorem box10569_11_gram33_run : box10569_11_gram32_left.bind (run row10569Orientation.signs 17 0xb09690b460b490a4b084b06260528031403164b965a850a84387b984a87498748174) = box10569_11_gram33_run0 :=
  box10569_11_gram33_run0_eq

def box10569_11_gram33 : Tree 12 := .close 17 0xb09690b460b490a4b084b06260528031403164b965a850a84387b984a87498748174
private theorem box10569_11_gram33_checked : box10569_11_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram33_run (by decide +kernel)

private def box10569_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram32_right.bind (run row10569Orientation.signs 32 0x312021bab19832a6a2b591a49874a174817487a3b2a37183a25332a06390329053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873))).map Grid.toRows)
private def box10569_11_gram34_run0 : Option (Grid 12) := box10569_11_gram34_run0Rows.map Grid.ofRows
private theorem box10569_11_gram34_run0_eq : (box10569_11_gram32_right.bind (run row10569Orientation.signs 32 0x312021bab19832a6a2b591a49874a174817487a3b2a37183a25332a06390329053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873)) = box10569_11_gram34_run0 := by decide +kernel

private def box10569_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram34_run0.bind (run row10569Orientation.signs 1 0x3120))).map Grid.toRows)
private def box10569_11_gram34_run32 : Option (Grid 12) := box10569_11_gram34_run32Rows.map Grid.ofRows
private theorem box10569_11_gram34_run32_eq : (box10569_11_gram34_run0.bind (run row10569Orientation.signs 1 0x3120)) = box10569_11_gram34_run32 := by decide +kernel

private theorem box10569_11_gram34_run : box10569_11_gram32_right.bind (run row10569Orientation.signs 33 0x312021bab19832a6a2b591a49874a174817487a3b2a37183a25332a06390329053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873) = box10569_11_gram34_run32 :=
  run_from_eq row10569Orientation.signs 32 1 0x312021bab19832a6a2b591a49874a174817487a3b2a37183a25332a06390329053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873 box10569_11_gram34_run0_eq (box10569_11_gram34_run32_eq)

def box10569_11_gram34 : Tree 12 := .close 33 0x312021bab19832a6a2b591a49874a174817487a3b2a37183a25332a06390329053bab3a893a863a853a860a893a7a387a2b581a4ba94b9849874a17481747183a873
private theorem box10569_11_gram34_checked : box10569_11_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram34_run (by decide +kernel)

def box10569_11_gram32 : Tree 12 := .split 8 0x86ba85bab2a698b490a4ba9440314310 7 8 (118437800740869) box10569_11_gram33 box10569_11_gram34
private theorem box10569_11_gram32_checked : box10569_11_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram32_run box10569_11_gram32_left_eq box10569_11_gram32_right_eq box10569_11_gram33_checked box10569_11_gram34_checked

private def box10569_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram31_right.bind (run row10569Orientation.signs 32 0x82a6a2b582b5b2a5a26363a263a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b0844031431086ba85b9b387b2a698b4ba94b794b984b784))).map Grid.toRows)
private def box10569_11_gram35_run0 : Option (Grid 12) := box10569_11_gram35_run0Rows.map Grid.ofRows
private theorem box10569_11_gram35_run0_eq : (box10569_11_gram31_right.bind (run row10569Orientation.signs 32 0x82a6a2b582b5b2a5a26363a263a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b0844031431086ba85b9b387b2a698b4ba94b794b984b784)) = box10569_11_gram35_run0 := by decide +kernel

private def box10569_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram35_run0.bind (run row10569Orientation.signs 4 0x82a6a2b582b5b2a5))).map Grid.toRows)
private def box10569_11_gram35_run32 : Option (Grid 12) := box10569_11_gram35_run32Rows.map Grid.ofRows
private theorem box10569_11_gram35_run32_eq : (box10569_11_gram35_run0.bind (run row10569Orientation.signs 4 0x82a6a2b582b5b2a5)) = box10569_11_gram35_run32 := by decide +kernel

private theorem box10569_11_gram35_run : box10569_11_gram31_right.bind (run row10569Orientation.signs 36 0x82a6a2b582b5b2a5a26363a263a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b0844031431086ba85b9b387b2a698b4ba94b794b984b784) = box10569_11_gram35_run32 :=
  run_from_eq row10569Orientation.signs 32 4 0x82a6a2b582b5b2a5a26363a263a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b0844031431086ba85b9b387b2a698b4ba94b794b984b784 box10569_11_gram35_run0_eq (box10569_11_gram35_run32_eq)

def box10569_11_gram35 : Tree 12 := .close 36 0x82a6a2b582b5b2a5a26363a263a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b0844031431086ba85b9b387b2a698b4ba94b794b984b784
private theorem box10569_11_gram35_checked : box10569_11_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram35_run (by decide +kernel)

def box10569_11_gram31 : Tree 12 := .split 15 0x439787a3903193a7a39785ba93a893a7a39790a4ba94b984b07470834031 4 11 (-81468816110441) box10569_11_gram32 box10569_11_gram35
private theorem box10569_11_gram31_checked : box10569_11_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram31_run box10569_11_gram31_left_eq box10569_11_gram31_right_eq box10569_11_gram32_checked box10569_11_gram35_checked

def box10569_11_gram23 : Tree 12 := .split 30 0x4397b0a680a393a860a893a7a39793a870a893a7a397b791a04186a093a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873 4 11 (-92663385251509) box10569_11_gram24 box10569_11_gram31
private theorem box10569_11_gram23_checked : box10569_11_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram23_run box10569_11_gram23_left_eq box10569_11_gram23_right_eq box10569_11_gram24_checked box10569_11_gram31_checked

def box10569_11_gram17 : Tree 12 := .split 0 0x0 7 8 (108911775327202) box10569_11_gram18 box10569_11_gram23
private theorem box10569_11_gram17_checked : box10569_11_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram16_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram17_run box10569_11_gram17_left_eq box10569_11_gram17_right_eq box10569_11_gram18_checked box10569_11_gram23_checked

private def box10569_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184))).map Grid.toRows)
private def box10569_11_gram36_run0 : Option (Grid 12) := box10569_11_gram36_run0Rows.map Grid.ofRows
private theorem box10569_11_gram36_run0_eq : (box10569_11_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184)) = box10569_11_gram36_run0 := by decide +kernel

private theorem box10569_11_gram36_run : box10569_11_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184) = box10569_11_gram36_run0 :=
  box10569_11_gram36_run0_eq

private def box10569_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram36_run0 0 0 7 8 (108385421438562) false).map Grid.toRows)
private def box10569_11_gram36_left : Option (Grid 12) := box10569_11_gram36_leftRows.map Grid.ofRows
private theorem box10569_11_gram36_left_eq : splitChild? row10569Orientation.signs box10569_11_gram36_run0 0 0 7 8 (108385421438562) false = box10569_11_gram36_left := by decide +kernel

private def box10569_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram36_run0 0 0 7 8 (108385421438562) true).map Grid.toRows)
private def box10569_11_gram36_right : Option (Grid 12) := box10569_11_gram36_rightRows.map Grid.ofRows
private theorem box10569_11_gram36_right_eq : splitChild? row10569Orientation.signs box10569_11_gram36_run0 0 0 7 8 (108385421438562) true = box10569_11_gram36_right := by decide +kernel

private def box10569_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram36_left.bind (run row10569Orientation.signs 6 0xba8585baba85b198a8748174))).map Grid.toRows)
private def box10569_11_gram37_run0 : Option (Grid 12) := box10569_11_gram37_run0Rows.map Grid.ofRows
private theorem box10569_11_gram37_run0_eq : (box10569_11_gram36_left.bind (run row10569Orientation.signs 6 0xba8585baba85b198a8748174)) = box10569_11_gram37_run0 := by decide +kernel

private theorem box10569_11_gram37_run : box10569_11_gram36_left.bind (run row10569Orientation.signs 6 0xba8585baba85b198a8748174) = box10569_11_gram37_run0 :=
  box10569_11_gram37_run0_eq

private def box10569_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram37_run0 0 0 4 11 (-47885108687235) false).map Grid.toRows)
private def box10569_11_gram37_left : Option (Grid 12) := box10569_11_gram37_leftRows.map Grid.ofRows
private theorem box10569_11_gram37_left_eq : splitChild? row10569Orientation.signs box10569_11_gram37_run0 0 0 4 11 (-47885108687235) false = box10569_11_gram37_left := by decide +kernel

private def box10569_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram37_run0 0 0 4 11 (-47885108687235) true).map Grid.toRows)
private def box10569_11_gram37_right : Option (Grid 12) := box10569_11_gram37_rightRows.map Grid.ofRows
private theorem box10569_11_gram37_right_eq : splitChild? row10569Orientation.signs box10569_11_gram37_run0 0 0 4 11 (-47885108687235) true = box10569_11_gram37_right := by decide +kernel

private theorem box10569_11_gram38_run : box10569_11_gram37_left.bind (run row10569Orientation.signs 0 0x0) = box10569_11_gram37_left :=
  run_from_zero row10569Orientation.signs 0 box10569_11_gram37_left

private def box10569_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram37_left 0 0 7 8 (95687106868470) false).map Grid.toRows)
private def box10569_11_gram38_left : Option (Grid 12) := box10569_11_gram38_leftRows.map Grid.ofRows
private theorem box10569_11_gram38_left_eq : splitChild? row10569Orientation.signs box10569_11_gram37_left 0 0 7 8 (95687106868470) false = box10569_11_gram38_left := by decide +kernel

private def box10569_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_11_gram37_left 0 0 7 8 (95687106868470) true).map Grid.toRows)
private def box10569_11_gram38_right : Option (Grid 12) := box10569_11_gram38_rightRows.map Grid.ofRows
private theorem box10569_11_gram38_right_eq : splitChild? row10569Orientation.signs box10569_11_gram37_left 0 0 7 8 (95687106868470) true = box10569_11_gram38_right := by decide +kernel

private def box10569_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram38_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_11_gram39_run0 : Option (Grid 12) := box10569_11_gram39_run0Rows.map Grid.ofRows
private theorem box10569_11_gram39_run0_eq : (box10569_11_gram38_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_11_gram39_run0 := by decide +kernel

private theorem box10569_11_gram39_run : box10569_11_gram38_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_11_gram39_run0 :=
  box10569_11_gram39_run0_eq

def box10569_11_gram39 : Tree 12 := .close 2 0x30414387
private theorem box10569_11_gram39_checked : box10569_11_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box10569_11_gram39_run (by decide +kernel)

private def box10569_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram38_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_11_gram40_run0 : Option (Grid 12) := box10569_11_gram40_run0Rows.map Grid.ofRows
private theorem box10569_11_gram40_run0_eq : (box10569_11_gram38_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_11_gram40_run0 := by decide +kernel

private theorem box10569_11_gram40_run : box10569_11_gram38_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_11_gram40_run0 :=
  box10569_11_gram40_run0_eq

def box10569_11_gram40 : Tree 12 := .close 2 0x30414387
private theorem box10569_11_gram40_checked : box10569_11_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram40_run (by decide +kernel)

def box10569_11_gram38 : Tree 12 := .split 0 0x0 7 8 (95687106868470) box10569_11_gram39 box10569_11_gram40
private theorem box10569_11_gram38_checked : box10569_11_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram38_run box10569_11_gram38_left_eq box10569_11_gram38_right_eq box10569_11_gram39_checked box10569_11_gram40_checked

private def box10569_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram37_right.bind (run row10569Orientation.signs 22 0x321032a821a8a3878296a2b592b1b2a182a082302130321086ba21bab2a6a2b5b2a5b1a598b4b1a4ba94b984))).map Grid.toRows)
private def box10569_11_gram41_run0 : Option (Grid 12) := box10569_11_gram41_run0Rows.map Grid.ofRows
private theorem box10569_11_gram41_run0_eq : (box10569_11_gram37_right.bind (run row10569Orientation.signs 22 0x321032a821a8a3878296a2b592b1b2a182a082302130321086ba21bab2a6a2b5b2a5b1a598b4b1a4ba94b984)) = box10569_11_gram41_run0 := by decide +kernel

private theorem box10569_11_gram41_run : box10569_11_gram37_right.bind (run row10569Orientation.signs 22 0x321032a821a8a3878296a2b592b1b2a182a082302130321086ba21bab2a6a2b5b2a5b1a598b4b1a4ba94b984) = box10569_11_gram41_run0 :=
  box10569_11_gram41_run0_eq

def box10569_11_gram41 : Tree 12 := .close 22 0x321032a821a8a3878296a2b592b1b2a182a082302130321086ba21bab2a6a2b5b2a5b1a598b4b1a4ba94b984
private theorem box10569_11_gram41_checked : box10569_11_gram41.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram41_run (by decide +kernel)

def box10569_11_gram37 : Tree 12 := .split 6 0xba8585baba85b198a8748174 4 11 (-47885108687235) box10569_11_gram38 box10569_11_gram41
private theorem box10569_11_gram37_checked : box10569_11_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box10569_11_gram37_run box10569_11_gram37_left_eq box10569_11_gram37_right_eq box10569_11_gram38_checked box10569_11_gram41_checked

private def box10569_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_11_gram36_right.bind (run row10569Orientation.signs 21 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386b985b9b98498748174a873))).map Grid.toRows)
private def box10569_11_gram42_run0 : Option (Grid 12) := box10569_11_gram42_run0Rows.map Grid.ofRows
private theorem box10569_11_gram42_run0_eq : (box10569_11_gram36_right.bind (run row10569Orientation.signs 21 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386b985b9b98498748174a873)) = box10569_11_gram42_run0 := by decide +kernel

private theorem box10569_11_gram42_run : box10569_11_gram36_right.bind (run row10569Orientation.signs 21 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386b985b9b98498748174a873) = box10569_11_gram42_run0 :=
  box10569_11_gram42_run0_eq

def box10569_11_gram42 : Tree 12 := .close 21 0x605265a060a850a8a08550626052a04185b995a865a860a850a8a174718386b985b9b98498748174a873
private theorem box10569_11_gram42_checked : box10569_11_gram42.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box10569_11_gram42_run (by decide +kernel)

def box10569_11_gram36 : Tree 12 := .split 7 0x85baba85b2a698b4ba94b984b184 7 8 (108385421438562) box10569_11_gram37 box10569_11_gram42
private theorem box10569_11_gram36_checked : box10569_11_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram36_run box10569_11_gram36_left_eq box10569_11_gram36_right_eq box10569_11_gram37_checked box10569_11_gram42_checked

def box10569_11_gram16 : Tree 12 := .split 2 0x87a39874 4 11 (-70274246969372) box10569_11_gram17 box10569_11_gram36
private theorem box10569_11_gram16_checked : box10569_11_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram16_run box10569_11_gram16_left_eq box10569_11_gram16_right_eq box10569_11_gram17_checked box10569_11_gram36_checked

def box10569_11_gram14 : Tree 12 := .split 14 0x40314380431040314380431040314380431040314380431040314380 7 8 (82988792298378) box10569_11_gram15 box10569_11_gram16
private theorem box10569_11_gram14_checked : box10569_11_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_11_gram14_run box10569_11_gram14_left_eq box10569_11_gram14_right_eq box10569_11_gram15_checked box10569_11_gram16_checked

def box10569_11_gram0 : Tree 12 := .split 15 0x2130321021303210a0412130321091a451a4a1742130b4a8a19792a6a083 4 11 (-115052523533645) box10569_11_gram1 box10569_11_gram14
private theorem box10569_11_gram0_checked : box10569_11_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_11_start = true :=
  Tree.checkToFrom_split_eq box10569_11_gram0_run box10569_11_gram0_left_eq box10569_11_gram0_right_eq box10569_11_gram1_checked box10569_11_gram14_checked

def box10569_11 : CoherenceTree 12 := .box box10569_11_gram0

theorem box10569_11_checked : box10569_11.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10569_11_gram0)
    box10569_11_start_eq box10569_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram7_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_14_gram19_run0 : Option (Grid 12) := box5620_14_gram19_run0Rows.map Grid.ofRows
private theorem box5620_14_gram19_run0_eq : (box5620_14_gram7_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_14_gram19_run0 := by decide +kernel

private theorem box5620_14_gram19_run : box5620_14_gram7_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_14_gram19_run0 :=
  box5620_14_gram19_run0_eq

private def box5620_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram19_run0 0 0 1 9 (48900859468590) false).map Grid.toRows)
private def box5620_14_gram19_left : Option (Grid 12) := box5620_14_gram19_leftRows.map Grid.ofRows
private theorem box5620_14_gram19_left_eq : splitChild? row5620Orientation.signs box5620_14_gram19_run0 0 0 1 9 (48900859468590) false = box5620_14_gram19_left := by decide +kernel

private def box5620_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram19_run0 0 0 1 9 (48900859468590) true).map Grid.toRows)
private def box5620_14_gram19_right : Option (Grid 12) := box5620_14_gram19_rightRows.map Grid.ofRows
private theorem box5620_14_gram19_right_eq : splitChild? row5620Orientation.signs box5620_14_gram19_run0 0 0 1 9 (48900859468590) true = box5620_14_gram19_right := by decide +kernel

private def box5620_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram19_left.bind (run row5620Orientation.signs 1 0xa194))).map Grid.toRows)
private def box5620_14_gram20_run0 : Option (Grid 12) := box5620_14_gram20_run0Rows.map Grid.ofRows
private theorem box5620_14_gram20_run0_eq : (box5620_14_gram19_left.bind (run row5620Orientation.signs 1 0xa194)) = box5620_14_gram20_run0 := by decide +kernel

private theorem box5620_14_gram20_run : box5620_14_gram19_left.bind (run row5620Orientation.signs 1 0xa194) = box5620_14_gram20_run0 :=
  box5620_14_gram20_run0_eq

private def box5620_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram20_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram20_left : Option (Grid 12) := box5620_14_gram20_leftRows.map Grid.ofRows
private theorem box5620_14_gram20_left_eq : splitChild? row5620Orientation.signs box5620_14_gram20_run0 0 0 3 9 (-149939572190111) false = box5620_14_gram20_left := by decide +kernel

private def box5620_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram20_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram20_right : Option (Grid 12) := box5620_14_gram20_rightRows.map Grid.ofRows
private theorem box5620_14_gram20_right_eq : splitChild? row5620Orientation.signs box5620_14_gram20_run0 0 0 3 9 (-149939572190111) true = box5620_14_gram20_right := by decide +kernel

private def box5620_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram20_left.bind (run row5620Orientation.signs 6 0x926121907163769390639031))).map Grid.toRows)
private def box5620_14_gram21_run0 : Option (Grid 12) := box5620_14_gram21_run0Rows.map Grid.ofRows
private theorem box5620_14_gram21_run0_eq : (box5620_14_gram20_left.bind (run row5620Orientation.signs 6 0x926121907163769390639031)) = box5620_14_gram21_run0 := by decide +kernel

private theorem box5620_14_gram21_run : box5620_14_gram20_left.bind (run row5620Orientation.signs 6 0x926121907163769390639031) = box5620_14_gram21_run0 :=
  box5620_14_gram21_run0_eq

private def box5620_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram21_run0 0 0 7 9 (-175476098089295) false).map Grid.toRows)
private def box5620_14_gram21_left : Option (Grid 12) := box5620_14_gram21_leftRows.map Grid.ofRows
private theorem box5620_14_gram21_left_eq : splitChild? row5620Orientation.signs box5620_14_gram21_run0 0 0 7 9 (-175476098089295) false = box5620_14_gram21_left := by decide +kernel

private def box5620_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram21_run0 0 0 7 9 (-175476098089295) true).map Grid.toRows)
private def box5620_14_gram21_right : Option (Grid 12) := box5620_14_gram21_rightRows.map Grid.ofRows
private theorem box5620_14_gram21_right_eq : splitChild? row5620Orientation.signs box5620_14_gram21_run0 0 0 7 9 (-175476098089295) true = box5620_14_gram21_right := by decide +kernel

private def box5620_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram21_left.bind (run row5620Orientation.signs 8 0xa29595a2a176a193a063a697a3977693))).map Grid.toRows)
private def box5620_14_gram22_run0 : Option (Grid 12) := box5620_14_gram22_run0Rows.map Grid.ofRows
private theorem box5620_14_gram22_run0_eq : (box5620_14_gram21_left.bind (run row5620Orientation.signs 8 0xa29595a2a176a193a063a697a3977693)) = box5620_14_gram22_run0 := by decide +kernel

private theorem box5620_14_gram22_run : box5620_14_gram21_left.bind (run row5620Orientation.signs 8 0xa29595a2a176a193a063a697a3977693) = box5620_14_gram22_run0 :=
  box5620_14_gram22_run0_eq

private def box5620_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram22_run0 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram22_left : Option (Grid 12) := box5620_14_gram22_leftRows.map Grid.ofRows
private theorem box5620_14_gram22_left_eq : splitChild? row5620Orientation.signs box5620_14_gram22_run0 0 0 1 9 (38839610863650) false = box5620_14_gram22_left := by decide +kernel

private def box5620_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram22_run0 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram22_right : Option (Grid 12) := box5620_14_gram22_rightRows.map Grid.ofRows
private theorem box5620_14_gram22_right_eq : splitChild? row5620Orientation.signs box5620_14_gram22_run0 0 0 1 9 (38839610863650) true = box5620_14_gram22_right := by decide +kernel

private def box5620_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram22_left.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194a493814395a24391a291926190312190))).map Grid.toRows)
private def box5620_14_gram23_run0 : Option (Grid 12) := box5620_14_gram23_run0Rows.map Grid.ofRows
private theorem box5620_14_gram23_run0_eq : (box5620_14_gram22_left.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194a493814395a24391a291926190312190)) = box5620_14_gram23_run0 := by decide +kernel

private def box5620_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram23_run0.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194))).map Grid.toRows)
private def box5620_14_gram23_run8 : Option (Grid 12) := box5620_14_gram23_run8Rows.map Grid.ofRows
private theorem box5620_14_gram23_run8_eq : (box5620_14_gram23_run0.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194)) = box5620_14_gram23_run8 := by decide +kernel

private def box5620_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram23_run8.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091))).map Grid.toRows)
private def box5620_14_gram23_run16 : Option (Grid 12) := box5620_14_gram23_run16Rows.map Grid.ofRows
private theorem box5620_14_gram23_run16_eq : (box5620_14_gram23_run8.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091)) = box5620_14_gram23_run16 := by decide +kernel

private def box5620_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram23_run16.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a2918291926132619521219051203210))).map Grid.toRows)
private def box5620_14_gram23_run24 : Option (Grid 12) := box5620_14_gram23_run24Rows.map Grid.ofRows
private theorem box5620_14_gram23_run24_eq : (box5620_14_gram23_run16.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a2918291926132619521219051203210)) = box5620_14_gram23_run24 := by decide +kernel

private def box5620_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram23_run24.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032))).map Grid.toRows)
private def box5620_14_gram23_run32 : Option (Grid 12) := box5620_14_gram23_run32Rows.map Grid.ofRows
private theorem box5620_14_gram23_run32_eq : (box5620_14_gram23_run24.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032)) = box5620_14_gram23_run32 := by decide +kernel

private def box5620_14_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram23_run32.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a5))).map Grid.toRows)
private def box5620_14_gram23_run40 : Option (Grid 12) := box5620_14_gram23_run40Rows.map Grid.ofRows
private theorem box5620_14_gram23_run40_eq : (box5620_14_gram23_run32.bind (run row5620Orientation.signs 8 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a5)) = box5620_14_gram23_run40 := by decide +kernel

private def box5620_14_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram23_run40.bind (run row5620Orientation.signs 8 0x90a550435492a092536250626032952165212190))).map Grid.toRows)
private def box5620_14_gram23_run48 : Option (Grid 12) := box5620_14_gram23_run48Rows.map Grid.ofRows
private theorem box5620_14_gram23_run48_eq : (box5620_14_gram23_run40.bind (run row5620Orientation.signs 8 0x90a550435492a092536250626032952165212190)) = box5620_14_gram23_run48 := by decide +kernel

private def box5620_14_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram23_run48.bind (run row5620Orientation.signs 2 0x90a55043))).map Grid.toRows)
private def box5620_14_gram23_run56 : Option (Grid 12) := box5620_14_gram23_run56Rows.map Grid.ofRows
private theorem box5620_14_gram23_run56_eq : (box5620_14_gram23_run48.bind (run row5620Orientation.signs 2 0x90a55043)) = box5620_14_gram23_run56 := by decide +kernel

private theorem box5620_14_gram23_run : box5620_14_gram22_left.bind (run row5620Orientation.signs 58 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194a493814395a24391a291926190312190) = box5620_14_gram23_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194a493814395a24391a291926190312190 box5620_14_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 42 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194 box5620_14_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 34 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091 box5620_14_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 26 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a2918291926132619521219051203210 box5620_14_gram23_run24_eq (run_from_eq row5620Orientation.signs 8 18 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032 box5620_14_gram23_run32_eq (run_from_eq row5620Orientation.signs 8 10 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a5 box5620_14_gram23_run40_eq (run_from_eq row5620Orientation.signs 8 2 0x90a550435492a092536250626032952165212190 box5620_14_gram23_run48_eq (box5620_14_gram23_run56_eq)))))))

def box5620_14_gram23 : Tree 12 := .close 58 0x90a550435492a09253625062603295216521219042305120321054a953a951a9329692a590a5a295428395a2a0925062a1326032a291829192613261952121905120321051a9a29595a25062a1326032a2914091926132619041403121903210a295a194a493814395a24391a291926190312190
private theorem box5620_14_gram23_checked : box5620_14_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram23_run (by decide +kernel)

private def box5620_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram22_right.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a29550626032926132613210617395a2219051a9a1937193a29192619031))).map Grid.toRows)
private def box5620_14_gram24_run0 : Option (Grid 12) := box5620_14_gram24_run0Rows.map Grid.ofRows
private theorem box5620_14_gram24_run0_eq : (box5620_14_gram22_right.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a29550626032926132613210617395a2219051a9a1937193a29192619031)) = box5620_14_gram24_run0 := by decide +kernel

private def box5620_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram24_run0.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a295506260329261326132106173))).map Grid.toRows)
private def box5620_14_gram24_run8 : Option (Grid 12) := box5620_14_gram24_run8Rows.map Grid.ofRows
private theorem box5620_14_gram24_run8_eq : (box5620_14_gram24_run0.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a295506260329261326132106173)) = box5620_14_gram24_run8 := by decide +kernel

private def box5620_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram24_run8.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a291926195212190))).map Grid.toRows)
private def box5620_14_gram24_run16 : Option (Grid 12) := box5620_14_gram24_run16Rows.map Grid.ofRows
private theorem box5620_14_gram24_run16_eq : (box5620_14_gram24_run8.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a291926195212190)) = box5620_14_gram24_run16 := by decide +kernel

private def box5620_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram24_run16.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a2659295215021219051203210))).map Grid.toRows)
private def box5620_14_gram24_run24 : Option (Grid 12) := box5620_14_gram24_run24Rows.map Grid.ofRows
private theorem box5620_14_gram24_run24_eq : (box5620_14_gram24_run16.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a2659295215021219051203210)) = box5620_14_gram24_run24 := by decide +kernel

private def box5620_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram24_run24.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a9))).map Grid.toRows)
private def box5620_14_gram24_run32 : Option (Grid 12) := box5620_14_gram24_run32Rows.map Grid.ofRows
private theorem box5620_14_gram24_run32_eq : (box5620_14_gram24_run24.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a9)) = box5620_14_gram24_run32 := by decide +kernel

private def box5620_14_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram24_run32.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a291))).map Grid.toRows)
private def box5620_14_gram24_run40 : Option (Grid 12) := box5620_14_gram24_run40Rows.map Grid.ofRows
private theorem box5620_14_gram24_run40_eq : (box5620_14_gram24_run32.bind (run row5620Orientation.signs 8 0x21a9a17692a57163a2535362a1526152a291)) = box5620_14_gram24_run40 := by decide +kernel

private def box5620_14_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram24_run40.bind (run row5620Orientation.signs 1 0x21a9))).map Grid.toRows)
private def box5620_14_gram24_run48 : Option (Grid 12) := box5620_14_gram24_run48Rows.map Grid.ofRows
private theorem box5620_14_gram24_run48_eq : (box5620_14_gram24_run40.bind (run row5620Orientation.signs 1 0x21a9)) = box5620_14_gram24_run48 := by decide +kernel

private theorem box5620_14_gram24_run : box5620_14_gram22_right.bind (run row5620Orientation.signs 49 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a29550626032926132613210617395a2219051a9a1937193a29192619031) = box5620_14_gram24_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a29550626032926132613210617395a2219051a9a1937193a29192619031 box5620_14_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 33 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a295506260329261326132106173 box5620_14_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 25 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a291926195212190 box5620_14_gram24_run16_eq (run_from_eq row5620Orientation.signs 8 17 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a2659295215021219051203210 box5620_14_gram24_run24_eq (run_from_eq row5620Orientation.signs 8 9 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a9 box5620_14_gram24_run32_eq (run_from_eq row5620Orientation.signs 8 1 0x21a9a17692a57163a2535362a1526152a291 box5620_14_gram24_run40_eq (box5620_14_gram24_run48_eq))))))

def box5620_14_gram24 : Tree 12 := .close 49 0x21a9a17692a57163a2535362a1526152a29192613261952165212190512053a951a990a595a265929521502121905120321051a9a29595a2a092a2919261952121905120a29550626032926132613210617395a2219051a9a1937193a29192619031
private theorem box5620_14_gram24_checked : box5620_14_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram24_run (by decide +kernel)

def box5620_14_gram22 : Tree 12 := .split 8 0xa29595a2a176a193a063a697a3977693 1 9 (38839610863650) box5620_14_gram23 box5620_14_gram24
private theorem box5620_14_gram22_checked : box5620_14_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram22_run box5620_14_gram22_left_eq box5620_14_gram22_right_eq box5620_14_gram23_checked box5620_14_gram24_checked

private def box5620_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram21_right.bind (run row5620Orientation.signs 7 0xa176a1937163a063a697a3977693))).map Grid.toRows)
private def box5620_14_gram25_run0 : Option (Grid 12) := box5620_14_gram25_run0Rows.map Grid.ofRows
private theorem box5620_14_gram25_run0_eq : (box5620_14_gram21_right.bind (run row5620Orientation.signs 7 0xa176a1937163a063a697a3977693)) = box5620_14_gram25_run0 := by decide +kernel

private theorem box5620_14_gram25_run : box5620_14_gram21_right.bind (run row5620Orientation.signs 7 0xa176a1937163a063a697a3977693) = box5620_14_gram25_run0 :=
  box5620_14_gram25_run0_eq

private def box5620_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram25_run0 0 0 1 9 (38839610863650) false).map Grid.toRows)
private def box5620_14_gram25_left : Option (Grid 12) := box5620_14_gram25_leftRows.map Grid.ofRows
private theorem box5620_14_gram25_left_eq : splitChild? row5620Orientation.signs box5620_14_gram25_run0 0 0 1 9 (38839610863650) false = box5620_14_gram25_left := by decide +kernel

private def box5620_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram25_run0 0 0 1 9 (38839610863650) true).map Grid.toRows)
private def box5620_14_gram25_right : Option (Grid 12) := box5620_14_gram25_rightRows.map Grid.ofRows
private theorem box5620_14_gram25_right_eq : splitChild? row5620Orientation.signs box5620_14_gram25_run0 0 0 1 9 (38839610863650) true = box5620_14_gram25_right := by decide +kernel

private def box5620_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram25_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190))).map Grid.toRows)
private def box5620_14_gram26_run0 : Option (Grid 12) := box5620_14_gram26_run0Rows.map Grid.ofRows
private theorem box5620_14_gram26_run0_eq : (box5620_14_gram25_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190)) = box5620_14_gram26_run0 := by decide +kernel

private def box5620_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram26_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a2919261))).map Grid.toRows)
private def box5620_14_gram26_run8 : Option (Grid 12) := box5620_14_gram26_run8Rows.map Grid.ofRows
private theorem box5620_14_gram26_run8_eq : (box5620_14_gram26_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a2919261)) = box5620_14_gram26_run8 := by decide +kernel

private def box5620_14_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram26_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260323261952121905120))).map Grid.toRows)
private def box5620_14_gram26_run16 : Option (Grid 12) := box5620_14_gram26_run16Rows.map Grid.ofRows
private theorem box5620_14_gram26_run16_eq : (box5620_14_gram26_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a13260323261952121905120)) = box5620_14_gram26_run16 := by decide +kernel

private def box5620_14_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram26_run16.bind (run row5620Orientation.signs 4 0x92a5a29195215120))).map Grid.toRows)
private def box5620_14_gram26_run24 : Option (Grid 12) := box5620_14_gram26_run24Rows.map Grid.ofRows
private theorem box5620_14_gram26_run24_eq : (box5620_14_gram26_run16.bind (run row5620Orientation.signs 4 0x92a5a29195215120)) = box5620_14_gram26_run24 := by decide +kernel

private theorem box5620_14_gram26_run : box5620_14_gram25_left.bind (run row5620Orientation.signs 28 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190) = box5620_14_gram26_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190 box5620_14_gram26_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a2919261 box5620_14_gram26_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x92a5a2919521512051a95062a13260323261952121905120 box5620_14_gram26_run16_eq (box5620_14_gram26_run24_eq)))

def box5620_14_gram26 : Tree 12 := .close 28 0x92a5a2919521512051a95062a13260323261952121905120321051a9a29595a250626032a291926190414031219032104391926190312190
private theorem box5620_14_gram26_checked : box5620_14_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram26_run (by decide +kernel)

private def box5620_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram25_right.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031))).map Grid.toRows)
private def box5620_14_gram27_run0 : Option (Grid 12) := box5620_14_gram27_run0Rows.map Grid.ofRows
private theorem box5620_14_gram27_run0_eq : (box5620_14_gram25_right.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031)) = box5620_14_gram27_run0 := by decide +kernel

private def box5620_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram27_run0.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261))).map Grid.toRows)
private def box5620_14_gram27_run8 : Option (Grid 12) := box5620_14_gram27_run8Rows.map Grid.ofRows
private theorem box5620_14_gram27_run8_eq : (box5620_14_gram27_run0.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261)) = box5620_14_gram27_run8 := by decide +kernel

private def box5620_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram27_run8.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a96032952121905120))).map Grid.toRows)
private def box5620_14_gram27_run16 : Option (Grid 12) := box5620_14_gram27_run16Rows.map Grid.ofRows
private theorem box5620_14_gram27_run16_eq : (box5620_14_gram27_run8.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a96032952121905120)) = box5620_14_gram27_run16 := by decide +kernel

private def box5620_14_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram27_run16.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9))).map Grid.toRows)
private def box5620_14_gram27_run24 : Option (Grid 12) := box5620_14_gram27_run24Rows.map Grid.ofRows
private theorem box5620_14_gram27_run24_eq : (box5620_14_gram27_run16.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9)) = box5620_14_gram27_run24 := by decide +kernel

private def box5620_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram27_run24.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a5))).map Grid.toRows)
private def box5620_14_gram27_run32 : Option (Grid 12) := box5620_14_gram27_run32Rows.map Grid.ofRows
private theorem box5620_14_gram27_run32_eq : (box5620_14_gram27_run24.bind (run row5620Orientation.signs 8 0x2163615265212190512051a992a590a5)) = box5620_14_gram27_run32 := by decide +kernel

private theorem box5620_14_gram27_run : box5620_14_gram25_right.bind (run row5620Orientation.signs 40 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031) = box5620_14_gram27_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031 box5620_14_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261 box5620_14_gram27_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a96032952121905120 box5620_14_gram27_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9 box5620_14_gram27_run24_eq (box5620_14_gram27_run32_eq))))

def box5620_14_gram27 : Tree 12 := .close 40 0x2163615265212190512051a992a590a56592a0925062a15250919521502151a9a29595a2952151a960329521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031
private theorem box5620_14_gram27_checked : box5620_14_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram27_run (by decide +kernel)

def box5620_14_gram25 : Tree 12 := .split 7 0xa176a1937163a063a697a3977693 1 9 (38839610863650) box5620_14_gram26 box5620_14_gram27
private theorem box5620_14_gram25_checked : box5620_14_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram25_run box5620_14_gram25_left_eq box5620_14_gram25_right_eq box5620_14_gram26_checked box5620_14_gram27_checked

def box5620_14_gram21 : Tree 12 := .split 6 0x926121907163769390639031 7 9 (-175476098089295) box5620_14_gram22 box5620_14_gram25
private theorem box5620_14_gram21_checked : box5620_14_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram21_run box5620_14_gram21_left_eq box5620_14_gram21_right_eq box5620_14_gram22_checked box5620_14_gram25_checked

private def box5620_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram20_right.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210329692612130a3973296a693a293a193))).map Grid.toRows)
private def box5620_14_gram28_run0 : Option (Grid 12) := box5620_14_gram28_run0Rows.map Grid.ofRows
private theorem box5620_14_gram28_run0_eq : (box5620_14_gram20_right.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210329692612130a3973296a693a293a193)) = box5620_14_gram28_run0 := by decide +kernel

private def box5620_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run0.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210))).map Grid.toRows)
private def box5620_14_gram28_run8 : Option (Grid 12) := box5620_14_gram28_run8Rows.map Grid.ofRows
private theorem box5620_14_gram28_run8_eq : (box5620_14_gram28_run0.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210)) = box5620_14_gram28_run8 := by decide +kernel

private def box5620_14_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run8.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a292612130))).map Grid.toRows)
private def box5620_14_gram28_run16 : Option (Grid 12) := box5620_14_gram28_run16Rows.map Grid.ofRows
private theorem box5620_14_gram28_run16_eq : (box5620_14_gram28_run8.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a292612130)) = box5620_14_gram28_run16 := by decide +kernel

private def box5620_14_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run16.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261))).map Grid.toRows)
private def box5620_14_gram28_run24 : Option (Grid 12) := box5620_14_gram28_run24Rows.map Grid.ofRows
private theorem box5620_14_gram28_run24_eq : (box5620_14_gram28_run16.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261)) = box5620_14_gram28_run24 := by decide +kernel

private def box5620_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run24.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261))).map Grid.toRows)
private def box5620_14_gram28_run32 : Option (Grid 12) := box5620_14_gram28_run32Rows.map Grid.ofRows
private theorem box5620_14_gram28_run32_eq : (box5620_14_gram28_run24.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261)) = box5620_14_gram28_run32 := by decide +kernel

private def box5620_14_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run32.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296))).map Grid.toRows)
private def box5620_14_gram28_run40 : Option (Grid 12) := box5620_14_gram28_run40Rows.map Grid.ofRows
private theorem box5620_14_gram28_run40_eq : (box5620_14_gram28_run32.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296)) = box5620_14_gram28_run40 := by decide +kernel

private def box5620_14_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run40.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a132))).map Grid.toRows)
private def box5620_14_gram28_run48 : Option (Grid 12) := box5620_14_gram28_run48Rows.map Grid.ofRows
private theorem box5620_14_gram28_run48_eq : (box5620_14_gram28_run40.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a132)) = box5620_14_gram28_run48 := by decide +kernel

private def box5620_14_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run48.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a132603292619521213051203210))).map Grid.toRows)
private def box5620_14_gram28_run56 : Option (Grid 12) := box5620_14_gram28_run56Rows.map Grid.ofRows
private theorem box5620_14_gram28_run56_eq : (box5620_14_gram28_run48.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a132603292619521213051203210)) = box5620_14_gram28_run56 := by decide +kernel

private def box5620_14_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run56.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a2))).map Grid.toRows)
private def box5620_14_gram28_run64 : Option (Grid 12) := box5620_14_gram28_run64Rows.map Grid.ofRows
private theorem box5620_14_gram28_run64_eq : (box5620_14_gram28_run56.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a2)) = box5620_14_gram28_run64 := by decide +kernel

private def box5620_14_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run64.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a1326032926195212130))).map Grid.toRows)
private def box5620_14_gram28_run72 : Option (Grid 12) := box5620_14_gram28_run72Rows.map Grid.ofRows
private theorem box5620_14_gram28_run72_eq : (box5620_14_gram28_run64.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a1326032926195212130)) = box5620_14_gram28_run72 := by decide +kernel

private def box5620_14_gram28_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run72.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296))).map Grid.toRows)
private def box5620_14_gram28_run80 : Option (Grid 12) := box5620_14_gram28_run80Rows.map Grid.ofRows
private theorem box5620_14_gram28_run80_eq : (box5620_14_gram28_run72.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296)) = box5620_14_gram28_run80 := by decide +kernel

private def box5620_14_gram28_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run80.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062))).map Grid.toRows)
private def box5620_14_gram28_run88 : Option (Grid 12) := box5620_14_gram28_run88Rows.map Grid.ofRows
private theorem box5620_14_gram28_run88_eq : (box5620_14_gram28_run80.bind (run row5620Orientation.signs 8 0x51a9a295a132952151a9a295a29395a29521512051a95062)) = box5620_14_gram28_run88 := by decide +kernel

private def box5620_14_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_run88.bind (run row5620Orientation.signs 4 0x51a9a295a1329521))).map Grid.toRows)
private def box5620_14_gram28_run96 : Option (Grid 12) := box5620_14_gram28_run96Rows.map Grid.ofRows
private theorem box5620_14_gram28_run96_eq : (box5620_14_gram28_run88.bind (run row5620Orientation.signs 4 0x51a9a295a1329521)) = box5620_14_gram28_run96 := by decide +kernel

private theorem box5620_14_gram28_run : box5620_14_gram20_right.bind (run row5620Orientation.signs 100 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210329692612130a3973296a693a293a193) = box5620_14_gram28_run96 :=
  run_from_eq row5620Orientation.signs 8 92 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210329692612130a3973296a693a293a193 box5620_14_gram28_run0_eq (run_from_eq row5620Orientation.signs 8 84 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210 box5620_14_gram28_run8_eq (run_from_eq row5620Orientation.signs 8 76 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a292612130 box5620_14_gram28_run16_eq (run_from_eq row5620Orientation.signs 8 68 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261 box5620_14_gram28_run24_eq (run_from_eq row5620Orientation.signs 8 60 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261 box5620_14_gram28_run32_eq (run_from_eq row5620Orientation.signs 8 52 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296 box5620_14_gram28_run40_eq (run_from_eq row5620Orientation.signs 8 44 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a132 box5620_14_gram28_run48_eq (run_from_eq row5620Orientation.signs 8 36 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a132603292619521213051203210 box5620_14_gram28_run56_eq (run_from_eq row5620Orientation.signs 8 28 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a2 box5620_14_gram28_run64_eq (run_from_eq row5620Orientation.signs 8 20 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a1326032926195212130 box5620_14_gram28_run72_eq (run_from_eq row5620Orientation.signs 8 12 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296 box5620_14_gram28_run80_eq (run_from_eq row5620Orientation.signs 8 4 0x51a9a295a132952151a9a295a29395a29521512051a95062 box5620_14_gram28_run88_eq (box5620_14_gram28_run96_eq))))))))))))

private def box5620_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram28_run96 0 0 7 9 (-175476098089295) false).map Grid.toRows)
private def box5620_14_gram28_left : Option (Grid 12) := box5620_14_gram28_leftRows.map Grid.ofRows
private theorem box5620_14_gram28_left_eq : splitChild? row5620Orientation.signs box5620_14_gram28_run96 0 0 7 9 (-175476098089295) false = box5620_14_gram28_left := by decide +kernel

private def box5620_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram28_run96 0 0 7 9 (-175476098089295) true).map Grid.toRows)
private def box5620_14_gram28_right : Option (Grid 12) := box5620_14_gram28_rightRows.map Grid.ofRows
private theorem box5620_14_gram28_right_eq : splitChild? row5620Orientation.signs box5620_14_gram28_run96 0 0 7 9 (-175476098089295) true = box5620_14_gram28_right := by decide +kernel

private def box5620_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_left.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a1529521652153a951a9a2936592a132952151a9a397a29595a29521))).map Grid.toRows)
private def box5620_14_gram29_run0 : Option (Grid 12) := box5620_14_gram29_run0Rows.map Grid.ofRows
private theorem box5620_14_gram29_run0_eq : (box5620_14_gram28_left.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a1529521652153a951a9a2936592a132952151a9a397a29595a29521)) = box5620_14_gram29_run0 := by decide +kernel

private def box5620_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram29_run0.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a1529521652153a951a9a293))).map Grid.toRows)
private def box5620_14_gram29_run8 : Option (Grid 12) := box5620_14_gram29_run8Rows.map Grid.ofRows
private theorem box5620_14_gram29_run8_eq : (box5620_14_gram29_run0.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a1529521652153a951a9a293)) = box5620_14_gram29_run8 := by decide +kernel

private def box5620_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram29_run8.bind (run row5620Orientation.signs 2 0x21a992a5))).map Grid.toRows)
private def box5620_14_gram29_run16 : Option (Grid 12) := box5620_14_gram29_run16Rows.map Grid.ofRows
private theorem box5620_14_gram29_run16_eq : (box5620_14_gram29_run8.bind (run row5620Orientation.signs 2 0x21a992a5)) = box5620_14_gram29_run16 := by decide +kernel

private theorem box5620_14_gram29_run : box5620_14_gram28_left.bind (run row5620Orientation.signs 18 0x21a992a5a2535362a1529521652153a951a9a2936592a132952151a9a397a29595a29521) = box5620_14_gram29_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x21a992a5a2535362a1529521652153a951a9a2936592a132952151a9a397a29595a29521 box5620_14_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x21a992a5a2535362a1529521652153a951a9a293 box5620_14_gram29_run8_eq (box5620_14_gram29_run16_eq))

def box5620_14_gram29 : Tree 12 := .close 18 0x21a992a5a2535362a1529521652153a951a9a2936592a132952151a9a397a29595a29521
private theorem box5620_14_gram29_checked : box5620_14_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram29_run (by decide +kernel)

private def box5620_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram28_right.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a25062a132603292619521719021303210))).map Grid.toRows)
private def box5620_14_gram30_run0 : Option (Grid 12) := box5620_14_gram30_run0Rows.map Grid.ofRows
private theorem box5620_14_gram30_run0_eq : (box5620_14_gram28_right.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a25062a132603292619521719021303210)) = box5620_14_gram30_run0 := by decide +kernel

private def box5620_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram30_run0.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a2))).map Grid.toRows)
private def box5620_14_gram30_run8 : Option (Grid 12) := box5620_14_gram30_run8Rows.map Grid.ofRows
private theorem box5620_14_gram30_run8_eq : (box5620_14_gram30_run0.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a2)) = box5620_14_gram30_run8 := by decide +kernel

private def box5620_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram30_run8.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a13260329521213051203210))).map Grid.toRows)
private def box5620_14_gram30_run16 : Option (Grid 12) := box5620_14_gram30_run16Rows.map Grid.ofRows
private theorem box5620_14_gram30_run16_eq : (box5620_14_gram30_run8.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a13260329521213051203210)) = box5620_14_gram30_run16 := by decide +kernel

private def box5620_14_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram30_run16.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a2937163))).map Grid.toRows)
private def box5620_14_gram30_run24 : Option (Grid 12) := box5620_14_gram30_run24Rows.map Grid.ofRows
private theorem box5620_14_gram30_run24_eq : (box5620_14_gram30_run16.bind (run row5620Orientation.signs 8 0x321032a921a992a5a29595a2a1529521512051a9a176a295a2937163)) = box5620_14_gram30_run24 := by decide +kernel

private def box5620_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram30_run24.bind (run row5620Orientation.signs 6 0x321032a921a992a5a29595a2))).map Grid.toRows)
private def box5620_14_gram30_run32 : Option (Grid 12) := box5620_14_gram30_run32Rows.map Grid.ofRows
private theorem box5620_14_gram30_run32_eq : (box5620_14_gram30_run24.bind (run row5620Orientation.signs 6 0x321032a921a992a5a29595a2)) = box5620_14_gram30_run32 := by decide +kernel

private theorem box5620_14_gram30_run : box5620_14_gram28_right.bind (run row5620Orientation.signs 38 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a25062a132603292619521719021303210) = box5620_14_gram30_run32 :=
  run_from_eq row5620Orientation.signs 8 30 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a25062a132603292619521719021303210 box5620_14_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 22 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a2 box5620_14_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 14 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a13260329521213051203210 box5620_14_gram30_run16_eq (run_from_eq row5620Orientation.signs 8 6 0x321032a921a992a5a29595a2a1529521512051a9a176a295a2937163 box5620_14_gram30_run24_eq (box5620_14_gram30_run32_eq))))

def box5620_14_gram30 : Tree 12 := .close 38 0x321032a921a992a5a29595a2a1529521512051a9a176a295a293716395a25062a1326032952121305120321051a9a697a3973296a176a295769395a25062a132603292619521719021303210
private theorem box5620_14_gram30_checked : box5620_14_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram30_run (by decide +kernel)

def box5620_14_gram28 : Tree 12 := .split 100 0x51a9a295a132952151a9a295a29395a29521512051a95062a1326032952121305120321051a93296a29595a25062a13260329261952121305120321051a93296a295a293906395a25062a13260329261952121305120321051a93296a295a29395a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a29395a29261213032103296a295a29395a2926121303210329692612130a3973296a693a293a193 7 9 (-175476098089295) box5620_14_gram29 box5620_14_gram30
private theorem box5620_14_gram28_checked : box5620_14_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram28_run box5620_14_gram28_left_eq box5620_14_gram28_right_eq box5620_14_gram29_checked box5620_14_gram30_checked

def box5620_14_gram20 : Tree 12 := .split 1 0xa194 3 9 (-149939572190111) box5620_14_gram21 box5620_14_gram28
private theorem box5620_14_gram20_checked : box5620_14_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram20_run box5620_14_gram20_left_eq box5620_14_gram20_right_eq box5620_14_gram21_checked box5620_14_gram28_checked

private def box5620_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_14_gram31_run0 : Option (Grid 12) := box5620_14_gram31_run0Rows.map Grid.ofRows
private theorem box5620_14_gram31_run0_eq : (box5620_14_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_14_gram31_run0 := by decide +kernel

private theorem box5620_14_gram31_run : box5620_14_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_14_gram31_run0 :=
  box5620_14_gram31_run0_eq

private def box5620_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram31_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5620_14_gram31_left : Option (Grid 12) := box5620_14_gram31_leftRows.map Grid.ofRows
private theorem box5620_14_gram31_left_eq : splitChild? row5620Orientation.signs box5620_14_gram31_run0 0 0 3 9 (-149939572190111) false = box5620_14_gram31_left := by decide +kernel

private def box5620_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram31_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5620_14_gram31_right : Option (Grid 12) := box5620_14_gram31_rightRows.map Grid.ofRows
private theorem box5620_14_gram31_right_eq : splitChild? row5620Orientation.signs box5620_14_gram31_run0 0 0 3 9 (-149939572190111) true = box5620_14_gram31_right := by decide +kernel

private def box5620_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram31_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_14_gram32_run0 : Option (Grid 12) := box5620_14_gram32_run0Rows.map Grid.ofRows
private theorem box5620_14_gram32_run0_eq : (box5620_14_gram31_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_14_gram32_run0 := by decide +kernel

private theorem box5620_14_gram32_run : box5620_14_gram31_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_14_gram32_run0 :=
  box5620_14_gram32_run0_eq

def box5620_14_gram32 : Tree 12 := .close 1 0x9031
private theorem box5620_14_gram32_checked : box5620_14_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram32_run (by decide +kernel)

private def box5620_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram31_right.bind (run row5620Orientation.signs 8 0x803132102130321021303210429021303296a1939063))).map Grid.toRows)
private def box5620_14_gram33_run0 : Option (Grid 12) := box5620_14_gram33_run0Rows.map Grid.ofRows
private theorem box5620_14_gram33_run0_eq : (box5620_14_gram31_right.bind (run row5620Orientation.signs 8 0x803132102130321021303210429021303296a1939063)) = box5620_14_gram33_run0 := by decide +kernel

private def box5620_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram33_run0.bind (run row5620Orientation.signs 3 0x803132102130))).map Grid.toRows)
private def box5620_14_gram33_run8 : Option (Grid 12) := box5620_14_gram33_run8Rows.map Grid.ofRows
private theorem box5620_14_gram33_run8_eq : (box5620_14_gram33_run0.bind (run row5620Orientation.signs 3 0x803132102130)) = box5620_14_gram33_run8 := by decide +kernel

private theorem box5620_14_gram33_run : box5620_14_gram31_right.bind (run row5620Orientation.signs 11 0x803132102130321021303210429021303296a1939063) = box5620_14_gram33_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x803132102130321021303210429021303296a1939063 box5620_14_gram33_run0_eq (box5620_14_gram33_run8_eq)

private def box5620_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram33_run8 0 0 7 9 (-175476098089295) false).map Grid.toRows)
private def box5620_14_gram33_left : Option (Grid 12) := box5620_14_gram33_leftRows.map Grid.ofRows
private theorem box5620_14_gram33_left_eq : splitChild? row5620Orientation.signs box5620_14_gram33_run8 0 0 7 9 (-175476098089295) false = box5620_14_gram33_left := by decide +kernel

private def box5620_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram33_run8 0 0 7 9 (-175476098089295) true).map Grid.toRows)
private def box5620_14_gram33_right : Option (Grid 12) := box5620_14_gram33_rightRows.map Grid.ofRows
private theorem box5620_14_gram33_right_eq : splitChild? row5620Orientation.signs box5620_14_gram33_run8 0 0 7 9 (-175476098089295) true = box5620_14_gram33_right := by decide +kernel

private def box5620_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram33_left.bind (run row5620Orientation.signs 4 0xba73a397b3878793))).map Grid.toRows)
private def box5620_14_gram34_run0 : Option (Grid 12) := box5620_14_gram34_run0Rows.map Grid.ofRows
private theorem box5620_14_gram34_run0_eq : (box5620_14_gram33_left.bind (run row5620Orientation.signs 4 0xba73a397b3878793)) = box5620_14_gram34_run0 := by decide +kernel

private theorem box5620_14_gram34_run : box5620_14_gram33_left.bind (run row5620Orientation.signs 4 0xba73a397b3878793) = box5620_14_gram34_run0 :=
  box5620_14_gram34_run0_eq

private def box5620_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram34_run0 0 0 1 9 (58962108073530) false).map Grid.toRows)
private def box5620_14_gram34_left : Option (Grid 12) := box5620_14_gram34_leftRows.map Grid.ofRows
private theorem box5620_14_gram34_left_eq : splitChild? row5620Orientation.signs box5620_14_gram34_run0 0 0 1 9 (58962108073530) false = box5620_14_gram34_left := by decide +kernel

private def box5620_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram34_run0 0 0 1 9 (58962108073530) true).map Grid.toRows)
private def box5620_14_gram34_right : Option (Grid 12) := box5620_14_gram34_rightRows.map Grid.ofRows
private theorem box5620_14_gram34_right_eq : splitChild? row5620Orientation.signs box5620_14_gram34_run0 0 0 1 9 (58962108073530) true = box5620_14_gram34_right := by decide +kernel

private theorem box5620_14_gram35_run : box5620_14_gram34_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram34_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram34_left

private def box5620_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram34_left 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram35_left : Option (Grid 12) := box5620_14_gram35_leftRows.map Grid.ofRows
private theorem box5620_14_gram35_left_eq : splitChild? row5620Orientation.signs box5620_14_gram34_left 0 0 3 9 (-140041263931378) false = box5620_14_gram35_left := by decide +kernel

private def box5620_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram34_left 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram35_right : Option (Grid 12) := box5620_14_gram35_rightRows.map Grid.ofRows
private theorem box5620_14_gram35_right_eq : splitChild? row5620Orientation.signs box5620_14_gram34_left 0 0 3 9 (-140041263931378) true = box5620_14_gram35_right := by decide +kernel

private def box5620_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram35_left.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493a293a193609390639843439140919031))).map Grid.toRows)
private def box5620_14_gram36_run0 : Option (Grid 12) := box5620_14_gram36_run0Rows.map Grid.ofRows
private theorem box5620_14_gram36_run0_eq : (box5620_14_gram35_left.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493a293a193609390639843439140919031)) = box5620_14_gram36_run0 := by decide +kernel

private def box5620_14_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493))).map Grid.toRows)
private def box5620_14_gram36_run8 : Option (Grid 12) := box5620_14_gram36_run8Rows.map Grid.ofRows
private theorem box5620_14_gram36_run8_eq : (box5620_14_gram36_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493)) = box5620_14_gram36_run8 := by decide +kernel

private def box5620_14_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190))).map Grid.toRows)
private def box5620_14_gram36_run16 : Option (Grid 12) := box5620_14_gram36_run16Rows.map Grid.ofRows
private theorem box5620_14_gram36_run16_eq : (box5620_14_gram36_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190)) = box5620_14_gram36_run16 := by decide +kernel

private def box5620_14_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843))).map Grid.toRows)
private def box5620_14_gram36_run24 : Option (Grid 12) := box5620_14_gram36_run24Rows.map Grid.ofRows
private theorem box5620_14_gram36_run24_eq : (box5620_14_gram36_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843)) = box5620_14_gram36_run24 := by decide +kernel

private def box5620_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176))).map Grid.toRows)
private def box5620_14_gram36_run32 : Option (Grid 12) := box5620_14_gram36_run32Rows.map Grid.ofRows
private theorem box5620_14_gram36_run32_eq : (box5620_14_gram36_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176)) = box5620_14_gram36_run32 := by decide +kernel

private def box5620_14_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a2))).map Grid.toRows)
private def box5620_14_gram36_run40 : Option (Grid 12) := box5620_14_gram36_run40Rows.map Grid.ofRows
private theorem box5620_14_gram36_run40_eq : (box5620_14_gram36_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a2)) = box5620_14_gram36_run40 := by decide +kernel

private def box5620_14_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run40.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a2914291409195216521542121905320))).map Grid.toRows)
private def box5620_14_gram36_run48 : Option (Grid 12) := box5620_14_gram36_run48Rows.map Grid.ofRows
private theorem box5620_14_gram36_run48_eq : (box5620_14_gram36_run40.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032a2914291409195216521542121905320)) = box5620_14_gram36_run48 := by decide +kernel

private def box5620_14_gram36_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run48.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032))).map Grid.toRows)
private def box5620_14_gram36_run56 : Option (Grid 12) := box5620_14_gram36_run56Rows.map Grid.ofRows
private theorem box5620_14_gram36_run56_eq : (box5620_14_gram36_run48.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032)) = box5620_14_gram36_run56 := by decide +kernel

private def box5620_14_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram36_run56.bind (run row5620Orientation.signs 5 0x90a5a083a8435043a492))).map Grid.toRows)
private def box5620_14_gram36_run64 : Option (Grid 12) := box5620_14_gram36_run64Rows.map Grid.ofRows
private theorem box5620_14_gram36_run64_eq : (box5620_14_gram36_run56.bind (run row5620Orientation.signs 5 0x90a5a083a8435043a492)) = box5620_14_gram36_run64 := by decide +kernel

private theorem box5620_14_gram36_run : box5620_14_gram35_left.bind (run row5620Orientation.signs 69 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493a293a193609390639843439140919031) = box5620_14_gram36_run64 :=
  run_from_eq row5620Orientation.signs 8 61 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493a293a193609390639843439140919031 box5620_14_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 53 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493 box5620_14_gram36_run8_eq (run_from_eq row5620Orientation.signs 8 45 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190 box5620_14_gram36_run16_eq (run_from_eq row5620Orientation.signs 8 37 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843 box5620_14_gram36_run24_eq (run_from_eq row5620Orientation.signs 8 29 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176 box5620_14_gram36_run32_eq (run_from_eq row5620Orientation.signs 8 21 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a2 box5620_14_gram36_run40_eq (run_from_eq row5620Orientation.signs 8 13 0x90a5a083a8435043a4925492a092536280625062a83254326032a2914291409195216521542121905320 box5620_14_gram36_run48_eq (run_from_eq row5620Orientation.signs 8 5 0x90a5a083a8435043a4925492a092536280625062a83254326032 box5620_14_gram36_run56_eq (box5620_14_gram36_run64_eq))))))))

def box5620_14_gram36 : Tree 12 := .close 69 0x90a5a083a8435043a4925492a092536280625062a83254326032a291429140919521652154212190532053a951a983963296928690a5a29595a26582856298419521813051203210a176a2958294a2934283a8737163a063a843804395a2806250628291429140912190423051a9a697a397839681947693a493a293a193609390639843439140919031
private theorem box5620_14_gram36_checked : box5620_14_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram36_run (by decide +kernel)

private def box5620_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram35_right.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397b3873296b2a5a89387937693a2938293))).map Grid.toRows)
private def box5620_14_gram37_run0 : Option (Grid 12) := box5620_14_gram37_run0Rows.map Grid.ofRows
private theorem box5620_14_gram37_run0_eq : (box5620_14_gram35_right.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397b3873296b2a5a89387937693a2938293)) = box5620_14_gram37_run0 := by decide +kernel

private def box5620_14_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram37_run0.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397))).map Grid.toRows)
private def box5620_14_gram37_run8 : Option (Grid 12) := box5620_14_gram37_run8Rows.map Grid.ofRows
private theorem box5620_14_gram37_run8_eq : (box5620_14_gram37_run0.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397)) = box5620_14_gram37_run8 := by decide +kernel

private def box5620_14_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram37_run8.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b062))).map Grid.toRows)
private def box5620_14_gram37_run16 : Option (Grid 12) := box5620_14_gram37_run16Rows.map Grid.ofRows
private theorem box5620_14_gram37_run16_eq : (box5620_14_gram37_run8.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b062)) = box5620_14_gram37_run16 := by decide +kernel

private def box5620_14_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram37_run16.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3))).map Grid.toRows)
private def box5620_14_gram37_run24 : Option (Grid 12) := box5620_14_gram37_run24Rows.map Grid.ofRows
private theorem box5620_14_gram37_run24_eq : (box5620_14_gram37_run16.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3)) = box5620_14_gram37_run24 := by decide +kernel

private def box5620_14_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram37_run24.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120))).map Grid.toRows)
private def box5620_14_gram37_run32 : Option (Grid 12) := box5620_14_gram37_run32Rows.map Grid.ofRows
private theorem box5620_14_gram37_run32_eq : (box5620_14_gram37_run24.bind (run row5620Orientation.signs 8 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120)) = box5620_14_gram37_run32 := by decide +kernel

private def box5620_14_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram37_run32.bind (run row5620Orientation.signs 4 0x21a9a2b592a5b293))).map Grid.toRows)
private def box5620_14_gram37_run40 : Option (Grid 12) := box5620_14_gram37_run40Rows.map Grid.ofRows
private theorem box5620_14_gram37_run40_eq : (box5620_14_gram37_run32.bind (run row5620Orientation.signs 4 0x21a9a2b592a5b293)) = box5620_14_gram37_run40 := by decide +kernel

private theorem box5620_14_gram37_run : box5620_14_gram35_right.bind (run row5620Orientation.signs 44 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397b3873296b2a5a89387937693a2938293) = box5620_14_gram37_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397b3873296b2a5a89387937693a2938293 box5620_14_gram37_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397 box5620_14_gram37_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b062 box5620_14_gram37_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3 box5620_14_gram37_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120 box5620_14_gram37_run32_eq (box5620_14_gram37_run40_eq)))))

def box5620_14_gram37 : Tree 12 := .close 44 0x21a9a2b592a5b293a293ba73b392a1329521b97021305120321051a9b9a7b387a176b2a5a29587a3a293ba73b07371639063706395a2b0625062a832a13260322130b6a7a697a397b3873296b2a5a89387937693a2938293
private theorem box5620_14_gram37_checked : box5620_14_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram37_run (by decide +kernel)

def box5620_14_gram35 : Tree 12 := .split 0 0x0 3 9 (-140041263931378) box5620_14_gram36 box5620_14_gram37
private theorem box5620_14_gram35_checked : box5620_14_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram35_run box5620_14_gram35_left_eq box5620_14_gram35_right_eq box5620_14_gram36_checked box5620_14_gram37_checked

private def box5620_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram34_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031))).map Grid.toRows)
private def box5620_14_gram38_run0 : Option (Grid 12) := box5620_14_gram38_run0Rows.map Grid.ofRows
private theorem box5620_14_gram38_run0_eq : (box5620_14_gram34_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031)) = box5620_14_gram38_run0 := by decide +kernel

private def box5620_14_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram38_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130))).map Grid.toRows)
private def box5620_14_gram38_run8 : Option (Grid 12) := box5620_14_gram38_run8Rows.map Grid.ofRows
private theorem box5620_14_gram38_run8_eq : (box5620_14_gram38_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130)) = box5620_14_gram38_run8 := by decide +kernel

private def box5620_14_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram38_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294))).map Grid.toRows)
private def box5620_14_gram38_run16 : Option (Grid 12) := box5620_14_gram38_run16Rows.map Grid.ofRows
private theorem box5620_14_gram38_run16_eq : (box5620_14_gram38_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294)) = box5620_14_gram38_run16 := by decide +kernel

private def box5620_14_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram38_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291))).map Grid.toRows)
private def box5620_14_gram38_run24 : Option (Grid 12) := box5620_14_gram38_run24Rows.map Grid.ofRows
private theorem box5620_14_gram38_run24_eq : (box5620_14_gram38_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291)) = box5620_14_gram38_run24 := by decide +kernel

private theorem box5620_14_gram38_run : box5620_14_gram34_right.bind (run row5620Orientation.signs 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031) = box5620_14_gram38_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031 box5620_14_gram38_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130 box5620_14_gram38_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x3210219492844283429198419821813021308396329692868294 box5620_14_gram38_run16_eq (box5620_14_gram38_run24_eq)))

def box5620_14_gram38 : Tree 12 := .close 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031
private theorem box5620_14_gram38_checked : box5620_14_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram38_run (by decide +kernel)

def box5620_14_gram34 : Tree 12 := .split 4 0xba73a397b3878793 1 9 (58962108073530) box5620_14_gram35 box5620_14_gram38
private theorem box5620_14_gram34_checked : box5620_14_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram34_run box5620_14_gram34_left_eq box5620_14_gram34_right_eq box5620_14_gram35_checked box5620_14_gram38_checked

private def box5620_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram33_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397))).map Grid.toRows)
private def box5620_14_gram39_run0 : Option (Grid 12) := box5620_14_gram39_run0Rows.map Grid.ofRows
private theorem box5620_14_gram39_run0_eq : (box5620_14_gram33_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397)) = box5620_14_gram39_run0 := by decide +kernel

private theorem box5620_14_gram39_run : box5620_14_gram33_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397) = box5620_14_gram39_run0 :=
  box5620_14_gram39_run0_eq

private def box5620_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram39_run0 0 0 1 9 (58962108073530) false).map Grid.toRows)
private def box5620_14_gram39_left : Option (Grid 12) := box5620_14_gram39_leftRows.map Grid.ofRows
private theorem box5620_14_gram39_left_eq : splitChild? row5620Orientation.signs box5620_14_gram39_run0 0 0 1 9 (58962108073530) false = box5620_14_gram39_left := by decide +kernel

private def box5620_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram39_run0 0 0 1 9 (58962108073530) true).map Grid.toRows)
private def box5620_14_gram39_right : Option (Grid 12) := box5620_14_gram39_rightRows.map Grid.ofRows
private theorem box5620_14_gram39_right_eq : splitChild? row5620Orientation.signs box5620_14_gram39_run0 0 0 1 9 (58962108073530) true = box5620_14_gram39_right := by decide +kernel

private theorem box5620_14_gram40_run : box5620_14_gram39_left.bind (run row5620Orientation.signs 0 0x0) = box5620_14_gram39_left :=
  run_from_zero row5620Orientation.signs 0 box5620_14_gram39_left

private def box5620_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram39_left 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5620_14_gram40_left : Option (Grid 12) := box5620_14_gram40_leftRows.map Grid.ofRows
private theorem box5620_14_gram40_left_eq : splitChild? row5620Orientation.signs box5620_14_gram39_left 0 0 3 9 (-140041263931378) false = box5620_14_gram40_left := by decide +kernel

private def box5620_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram39_left 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5620_14_gram40_right : Option (Grid 12) := box5620_14_gram40_rightRows.map Grid.ofRows
private theorem box5620_14_gram40_right_eq : splitChild? row5620Orientation.signs box5620_14_gram39_left 0 0 3 9 (-140041263931378) true = box5620_14_gram40_right := by decide +kernel

private def box5620_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram40_left.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a397839681947693a193719360939063984343919031))).map Grid.toRows)
private def box5620_14_gram41_run0 : Option (Grid 12) := box5620_14_gram41_run0Rows.map Grid.ofRows
private theorem box5620_14_gram41_run0_eq : (box5620_14_gram40_left.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a397839681947693a193719360939063984343919031)) = box5620_14_gram41_run0 := by decide +kernel

private def box5620_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram41_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a39783968194))).map Grid.toRows)
private def box5620_14_gram41_run8 : Option (Grid 12) := box5620_14_gram41_run8Rows.map Grid.ofRows
private theorem box5620_14_gram41_run8_eq : (box5620_14_gram41_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a39783968194)) = box5620_14_gram41_run8 := by decide +kernel

private def box5620_14_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram41_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130a17661737163a063804380625062))).map Grid.toRows)
private def box5620_14_gram41_run16 : Option (Grid 12) := box5620_14_gram41_run16Rows.map Grid.ofRows
private theorem box5620_14_gram41_run16_eq : (box5620_14_gram41_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130a17661737163a063804380625062)) = box5620_14_gram41_run16 := by decide +kernel

private def box5620_14_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram41_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a0))).map Grid.toRows)
private def box5620_14_gram41_run24 : Option (Grid 12) := box5620_14_gram41_run24Rows.map Grid.ofRows
private theorem box5620_14_gram41_run24_eq : (box5620_14_gram41_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a0)) = box5620_14_gram41_run24 := by decide +kernel

private def box5620_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram41_run24.bind (run row5620Orientation.signs 2 0x92a5a291))).map Grid.toRows)
private def box5620_14_gram41_run32 : Option (Grid 12) := box5620_14_gram41_run32Rows.map Grid.ofRows
private theorem box5620_14_gram41_run32_eq : (box5620_14_gram41_run24.bind (run row5620Orientation.signs 2 0x92a5a291)) = box5620_14_gram41_run32 := by decide +kernel

private theorem box5620_14_gram41_run : box5620_14_gram40_left.bind (run row5620Orientation.signs 34 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a397839681947693a193719360939063984343919031) = box5620_14_gram41_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a397839681947693a193719360939063984343919031 box5620_14_gram41_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a39783968194 box5620_14_gram41_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x92a5a2919521213051a9329692869841952151a08130a17661737163a063804380625062 box5620_14_gram41_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x92a5a2919521213051a9329692869841952151a0 box5620_14_gram41_run24_eq (box5620_14_gram41_run32_eq))))

def box5620_14_gram41 : Tree 12 := .close 34 0x92a5a2919521213051a9329692869841952151a08130a17661737163a06380438062506282914091219051a9a697a397839681947693a193719360939063984343919031
private theorem box5620_14_gram41_checked : box5620_14_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram41_run (by decide +kernel)

private def box5620_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram40_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9a295a29395a25062a13260322130a3973296a293))).map Grid.toRows)
private def box5620_14_gram42_run0 : Option (Grid 12) := box5620_14_gram42_run0Rows.map Grid.ofRows
private theorem box5620_14_gram42_run0_eq : (box5620_14_gram40_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9a295a29395a25062a13260322130a3973296a293)) = box5620_14_gram42_run0 := by decide +kernel

private def box5620_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram42_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9a295a293))).map Grid.toRows)
private def box5620_14_gram42_run8 : Option (Grid 12) := box5620_14_gram42_run8Rows.map Grid.ofRows
private theorem box5620_14_gram42_run8_eq : (box5620_14_gram42_run0.bind (run row5620Orientation.signs 8 0x32a992a5a295a29395a2952121305120321051a9a295a293)) = box5620_14_gram42_run8 := by decide +kernel

private def box5620_14_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram42_run8.bind (run row5620Orientation.signs 4 0x32a992a5a295a293))).map Grid.toRows)
private def box5620_14_gram42_run16 : Option (Grid 12) := box5620_14_gram42_run16Rows.map Grid.ofRows
private theorem box5620_14_gram42_run16_eq : (box5620_14_gram42_run8.bind (run row5620Orientation.signs 4 0x32a992a5a295a293)) = box5620_14_gram42_run16 := by decide +kernel

private theorem box5620_14_gram42_run : box5620_14_gram40_right.bind (run row5620Orientation.signs 20 0x32a992a5a295a29395a2952121305120321051a9a295a29395a25062a13260322130a3973296a293) = box5620_14_gram42_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x32a992a5a295a29395a2952121305120321051a9a295a29395a25062a13260322130a3973296a293 box5620_14_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x32a992a5a295a29395a2952121305120321051a9a295a293 box5620_14_gram42_run8_eq (box5620_14_gram42_run16_eq))

def box5620_14_gram42 : Tree 12 := .close 20 0x32a992a5a295a29395a2952121305120321051a9a295a29395a25062a13260322130a3973296a293
private theorem box5620_14_gram42_checked : box5620_14_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram42_run (by decide +kernel)

def box5620_14_gram40 : Tree 12 := .split 0 0x0 3 9 (-140041263931378) box5620_14_gram41 box5620_14_gram42
private theorem box5620_14_gram40_checked : box5620_14_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram40_run box5620_14_gram40_left_eq box5620_14_gram40_right_eq box5620_14_gram41_checked box5620_14_gram42_checked

private def box5620_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram39_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031))).map Grid.toRows)
private def box5620_14_gram43_run0 : Option (Grid 12) := box5620_14_gram43_run0Rows.map Grid.ofRows
private theorem box5620_14_gram43_run0_eq : (box5620_14_gram39_right.bind (run row5620Orientation.signs 8 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031)) = box5620_14_gram43_run0 := by decide +kernel

private def box5620_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram43_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130))).map Grid.toRows)
private def box5620_14_gram43_run8 : Option (Grid 12) := box5620_14_gram43_run8Rows.map Grid.ofRows
private theorem box5620_14_gram43_run8_eq : (box5620_14_gram43_run0.bind (run row5620Orientation.signs 8 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130)) = box5620_14_gram43_run8 := by decide +kernel

private def box5620_14_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram43_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294))).map Grid.toRows)
private def box5620_14_gram43_run16 : Option (Grid 12) := box5620_14_gram43_run16Rows.map Grid.ofRows
private theorem box5620_14_gram43_run16_eq : (box5620_14_gram43_run8.bind (run row5620Orientation.signs 8 0x3210219492844283429198419821813021308396329692868294)) = box5620_14_gram43_run16 := by decide +kernel

private def box5620_14_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram43_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291))).map Grid.toRows)
private def box5620_14_gram43_run24 : Option (Grid 12) := box5620_14_gram43_run24Rows.map Grid.ofRows
private theorem box5620_14_gram43_run24_eq : (box5620_14_gram43_run16.bind (run row5620Orientation.signs 5 0x32102194928442834291)) = box5620_14_gram43_run24 := by decide +kernel

private theorem box5620_14_gram43_run : box5620_14_gram39_right.bind (run row5620Orientation.signs 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031) = box5620_14_gram43_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031 box5620_14_gram43_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x321021949284428342919841982181302130839632969286829481944283806282914291984142308130 box5620_14_gram43_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x3210219492844283429198419821813021308396329692868294 box5620_14_gram43_run16_eq (box5620_14_gram43_run24_eq)))

def box5620_14_gram43 : Tree 12 := .close 29 0x32102194928442834291984198218130213083963296928682948194428380628291429198414230813081948043806243918291809140919031
private theorem box5620_14_gram43_checked : box5620_14_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram43_run (by decide +kernel)

def box5620_14_gram39 : Tree 12 := .split 4 0xa29595a2a293a397 1 9 (58962108073530) box5620_14_gram40 box5620_14_gram43
private theorem box5620_14_gram39_checked : box5620_14_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram39_run box5620_14_gram39_left_eq box5620_14_gram39_right_eq box5620_14_gram40_checked box5620_14_gram43_checked

def box5620_14_gram33 : Tree 12 := .split 11 0x803132102130321021303210429021303296a1939063 7 9 (-175476098089295) box5620_14_gram34 box5620_14_gram39
private theorem box5620_14_gram33_checked : box5620_14_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram33_run box5620_14_gram33_left_eq box5620_14_gram33_right_eq box5620_14_gram34_checked box5620_14_gram39_checked

def box5620_14_gram31 : Tree 12 := .split 3 0x403181944391 3 9 (-149939572190111) box5620_14_gram32 box5620_14_gram33
private theorem box5620_14_gram31_checked : box5620_14_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram31_run box5620_14_gram31_left_eq box5620_14_gram31_right_eq box5620_14_gram32_checked box5620_14_gram33_checked

def box5620_14_gram19 : Tree 12 := .split 1 0xa397 1 9 (48900859468590) box5620_14_gram20 box5620_14_gram31
theorem box5620_14_gram19_checked : box5620_14_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram19_run box5620_14_gram19_left_eq box5620_14_gram19_right_eq box5620_14_gram20_checked box5620_14_gram31_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

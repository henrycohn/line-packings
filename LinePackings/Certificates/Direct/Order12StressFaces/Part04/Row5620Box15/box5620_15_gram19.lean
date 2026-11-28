module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram7_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_15_gram19_run0 : Option (Grid 12) := box5620_15_gram19_run0Rows.map Grid.ofRows
private theorem box5620_15_gram19_run0_eq : (box5620_15_gram7_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_15_gram19_run0 := by decide +kernel

private theorem box5620_15_gram19_run : box5620_15_gram7_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_15_gram19_run0 :=
  box5620_15_gram19_run0_eq

private def box5620_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram19_run0 0 0 1 9 (49814668364048) false).map Grid.toRows)
private def box5620_15_gram19_left : Option (Grid 12) := box5620_15_gram19_leftRows.map Grid.ofRows
private theorem box5620_15_gram19_left_eq : splitChild? row5620Orientation.signs box5620_15_gram19_run0 0 0 1 9 (49814668364048) false = box5620_15_gram19_left := by decide +kernel

private def box5620_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram19_run0 0 0 1 9 (49814668364048) true).map Grid.toRows)
private def box5620_15_gram19_right : Option (Grid 12) := box5620_15_gram19_rightRows.map Grid.ofRows
private theorem box5620_15_gram19_right_eq : splitChild? row5620Orientation.signs box5620_15_gram19_run0 0 0 1 9 (49814668364048) true = box5620_15_gram19_right := by decide +kernel

private def box5620_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram19_left.bind (run row5620Orientation.signs 1 0xa194))).map Grid.toRows)
private def box5620_15_gram20_run0 : Option (Grid 12) := box5620_15_gram20_run0Rows.map Grid.ofRows
private theorem box5620_15_gram20_run0_eq : (box5620_15_gram19_left.bind (run row5620Orientation.signs 1 0xa194)) = box5620_15_gram20_run0 := by decide +kernel

private theorem box5620_15_gram20_run : box5620_15_gram19_left.bind (run row5620Orientation.signs 1 0xa194) = box5620_15_gram20_run0 :=
  box5620_15_gram20_run0_eq

private def box5620_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram20_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram20_left : Option (Grid 12) := box5620_15_gram20_leftRows.map Grid.ofRows
private theorem box5620_15_gram20_left_eq : splitChild? row5620Orientation.signs box5620_15_gram20_run0 0 0 3 9 (-150257105227325) false = box5620_15_gram20_left := by decide +kernel

private def box5620_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram20_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram20_right : Option (Grid 12) := box5620_15_gram20_rightRows.map Grid.ofRows
private theorem box5620_15_gram20_right_eq : splitChild? row5620Orientation.signs box5620_15_gram20_run0 0 0 3 9 (-150257105227325) true = box5620_15_gram20_right := by decide +kernel

private def box5620_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram20_left.bind (run row5620Orientation.signs 4 0x7163769390639031))).map Grid.toRows)
private def box5620_15_gram21_run0 : Option (Grid 12) := box5620_15_gram21_run0Rows.map Grid.ofRows
private theorem box5620_15_gram21_run0_eq : (box5620_15_gram20_left.bind (run row5620Orientation.signs 4 0x7163769390639031)) = box5620_15_gram21_run0 := by decide +kernel

private theorem box5620_15_gram21_run : box5620_15_gram20_left.bind (run row5620Orientation.signs 4 0x7163769390639031) = box5620_15_gram21_run0 :=
  box5620_15_gram21_run0_eq

private def box5620_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram21_run0 0 0 7 9 (-175982141581470) false).map Grid.toRows)
private def box5620_15_gram21_left : Option (Grid 12) := box5620_15_gram21_leftRows.map Grid.ofRows
private theorem box5620_15_gram21_left_eq : splitChild? row5620Orientation.signs box5620_15_gram21_run0 0 0 7 9 (-175982141581470) false = box5620_15_gram21_left := by decide +kernel

private def box5620_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram21_run0 0 0 7 9 (-175982141581470) true).map Grid.toRows)
private def box5620_15_gram21_right : Option (Grid 12) := box5620_15_gram21_rightRows.map Grid.ofRows
private theorem box5620_15_gram21_right_eq : splitChild? row5620Orientation.signs box5620_15_gram21_run0 0 0 7 9 (-175982141581470) true = box5620_15_gram21_right := by decide +kernel

private def box5620_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram21_left.bind (run row5620Orientation.signs 5 0xa193a063a697a3977693))).map Grid.toRows)
private def box5620_15_gram22_run0 : Option (Grid 12) := box5620_15_gram22_run0Rows.map Grid.ofRows
private theorem box5620_15_gram22_run0_eq : (box5620_15_gram21_left.bind (run row5620Orientation.signs 5 0xa193a063a697a3977693)) = box5620_15_gram22_run0 := by decide +kernel

private theorem box5620_15_gram22_run : box5620_15_gram21_left.bind (run row5620Orientation.signs 5 0xa193a063a697a3977693) = box5620_15_gram22_run0 :=
  box5620_15_gram22_run0_eq

private def box5620_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram22_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram22_left : Option (Grid 12) := box5620_15_gram22_leftRows.map Grid.ofRows
private theorem box5620_15_gram22_left_eq : splitChild? row5620Orientation.signs box5620_15_gram22_run0 0 0 1 9 (39845520158825) false = box5620_15_gram22_left := by decide +kernel

private def box5620_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram22_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram22_right : Option (Grid 12) := box5620_15_gram22_rightRows.map Grid.ofRows
private theorem box5620_15_gram22_right_eq : splitChild? row5620Orientation.signs box5620_15_gram22_run0 0 0 1 9 (39845520158825) true = box5620_15_gram22_right := by decide +kernel

private def box5620_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram22_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a29192613261904140312190321074a951a9a194a4934391926190312190))).map Grid.toRows)
private def box5620_15_gram23_run0 : Option (Grid 12) := box5620_15_gram23_run0Rows.map Grid.ofRows
private theorem box5620_15_gram23_run0_eq : (box5620_15_gram22_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a29192613261904140312190321074a951a9a194a4934391926190312190)) = box5620_15_gram23_run0 := by decide +kernel

private def box5620_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram23_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a291926132619041403121903210))).map Grid.toRows)
private def box5620_15_gram23_run8 : Option (Grid 12) := box5620_15_gram23_run8Rows.map Grid.ofRows
private theorem box5620_15_gram23_run8_eq : (box5620_15_gram23_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a291926132619041403121903210)) = box5620_15_gram23_run8 := by decide +kernel

private def box5620_15_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram23_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a25062))).map Grid.toRows)
private def box5620_15_gram23_run16 : Option (Grid 12) := box5620_15_gram23_run16Rows.map Grid.ofRows
private theorem box5620_15_gram23_run16_eq : (box5620_15_gram23_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a25062)) = box5620_15_gram23_run16 := by decide +kernel

private def box5620_15_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram23_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521))).map Grid.toRows)
private def box5620_15_gram23_run24 : Option (Grid 12) := box5620_15_gram23_run24Rows.map Grid.ofRows
private theorem box5620_15_gram23_run24_eq : (box5620_15_gram23_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521)) = box5620_15_gram23_run24 := by decide +kernel

private def box5620_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram23_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a295))).map Grid.toRows)
private def box5620_15_gram23_run32 : Option (Grid 12) := box5620_15_gram23_run32Rows.map Grid.ofRows
private theorem box5620_15_gram23_run32_eq : (box5620_15_gram23_run24.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a295)) = box5620_15_gram23_run32 := by decide +kernel

private def box5620_15_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram23_run32.bind (run row5620Orientation.signs 4 0x72a992a5a2957293))).map Grid.toRows)
private def box5620_15_gram23_run40 : Option (Grid 12) := box5620_15_gram23_run40Rows.map Grid.ofRows
private theorem box5620_15_gram23_run40_eq : (box5620_15_gram23_run32.bind (run row5620Orientation.signs 4 0x72a992a5a2957293)) = box5620_15_gram23_run40 := by decide +kernel

private theorem box5620_15_gram23_run : box5620_15_gram22_left.bind (run row5620Orientation.signs 44 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a29192613261904140312190321074a951a9a194a4934391926190312190) = box5620_15_gram23_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a29192613261904140312190321074a951a9a194a4934391926190312190 box5620_15_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a291926132619041403121903210 box5620_15_gram23_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a25062 box5620_15_gram23_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521 box5620_15_gram23_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x72a992a5a295729395a2a291952121905120321051a9a295 box5620_15_gram23_run32_eq (box5620_15_gram23_run40_eq)))))

def box5620_15_gram23 : Tree 12 := .close 44 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062a1326032a291926132619521219051203210a2956173714395a250626032a29192613261904140312190321074a951a9a194a4934391926190312190
private theorem box5620_15_gram23_checked : box5620_15_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram23_run (by decide +kernel)

private def box5620_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram22_right.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2a2919261219051a9a176a19371939031))).map Grid.toRows)
private def box5620_15_gram24_run0 : Option (Grid 12) := box5620_15_gram24_run0Rows.map Grid.ofRows
private theorem box5620_15_gram24_run0_eq : (box5620_15_gram22_right.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2a2919261219051a9a176a19371939031)) = box5620_15_gram24_run0 := by decide +kernel

private def box5620_15_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram24_run0.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2))).map Grid.toRows)
private def box5620_15_gram24_run8 : Option (Grid 12) := box5620_15_gram24_run8Rows.map Grid.ofRows
private theorem box5620_15_gram24_run8_eq : (box5620_15_gram24_run0.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2)) = box5620_15_gram24_run8 := by decide +kernel

private def box5620_15_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram24_run8.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a9506260329261326195212190512032105062))).map Grid.toRows)
private def box5620_15_gram24_run16 : Option (Grid 12) := box5620_15_gram24_run16Rows.map Grid.ofRows
private theorem box5620_15_gram24_run16_eq : (box5620_15_gram24_run8.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a9506260329261326195212190512032105062)) = box5620_15_gram24_run16 := by decide +kernel

private def box5620_15_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram24_run16.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a95062))).map Grid.toRows)
private def box5620_15_gram24_run24 : Option (Grid 12) := box5620_15_gram24_run24Rows.map Grid.ofRows
private theorem box5620_15_gram24_run24_eq : (box5620_15_gram24_run16.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a95062)) = box5620_15_gram24_run24 := by decide +kernel

private def box5620_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram24_run24.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a295))).map Grid.toRows)
private def box5620_15_gram24_run32 : Option (Grid 12) := box5620_15_gram24_run32Rows.map Grid.ofRows
private theorem box5620_15_gram24_run32_eq : (box5620_15_gram24_run24.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a295)) = box5620_15_gram24_run32 := by decide +kernel

private def box5620_15_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram24_run32.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592))).map Grid.toRows)
private def box5620_15_gram24_run40 : Option (Grid 12) := box5620_15_gram24_run40Rows.map Grid.ofRows
private theorem box5620_15_gram24_run40_eq : (box5620_15_gram24_run32.bind (run row5620Orientation.signs 8 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592)) = box5620_15_gram24_run40 := by decide +kernel

private def box5620_15_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram24_run40.bind (run row5620Orientation.signs 7 0x21a5a1737163516321635362a152))).map Grid.toRows)
private def box5620_15_gram24_run48 : Option (Grid 12) := box5620_15_gram24_run48Rows.map Grid.ofRows
private theorem box5620_15_gram24_run48_eq : (box5620_15_gram24_run40.bind (run row5620Orientation.signs 7 0x21a5a1737163516321635362a152)) = box5620_15_gram24_run48 := by decide +kernel

private theorem box5620_15_gram24_run : box5620_15_gram22_right.bind (run row5620Orientation.signs 55 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2a2919261219051a9a176a19371939031) = box5620_15_gram24_run48 :=
  run_from_eq row5620Orientation.signs 8 47 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2a2919261219051a9a176a19371939031 box5620_15_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 39 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2 box5620_15_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 31 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a9506260329261326195212190512032105062 box5620_15_gram24_run16_eq (run_from_eq row5620Orientation.signs 8 23 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a95062 box5620_15_gram24_run24_eq (run_from_eq row5620Orientation.signs 8 15 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a295 box5620_15_gram24_run32_eq (run_from_eq row5620Orientation.signs 8 7 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592 box5620_15_gram24_run40_eq (box5620_15_gram24_run48_eq))))))

def box5620_15_gram24 : Tree 12 := .close 55 0x21a5a1737163516321635362a1526152a29192616521219051a990a56592a092a152a29195215021512051a9a29550626032952121905120321051a950626032926132619521219051203210506260329261326121903210a176617395a2a2919261219051a9a176a19371939031
private theorem box5620_15_gram24_checked : box5620_15_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram24_run (by decide +kernel)

def box5620_15_gram22 : Tree 12 := .split 5 0xa193a063a697a3977693 1 9 (39845520158825) box5620_15_gram23 box5620_15_gram24
private theorem box5620_15_gram22_checked : box5620_15_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram22_run box5620_15_gram22_left_eq box5620_15_gram22_right_eq box5620_15_gram23_checked box5620_15_gram24_checked

private def box5620_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram21_right.bind (run row5620Orientation.signs 6 0xa176a1937163a697a3977693))).map Grid.toRows)
private def box5620_15_gram25_run0 : Option (Grid 12) := box5620_15_gram25_run0Rows.map Grid.ofRows
private theorem box5620_15_gram25_run0_eq : (box5620_15_gram21_right.bind (run row5620Orientation.signs 6 0xa176a1937163a697a3977693)) = box5620_15_gram25_run0 := by decide +kernel

private theorem box5620_15_gram25_run : box5620_15_gram21_right.bind (run row5620Orientation.signs 6 0xa176a1937163a697a3977693) = box5620_15_gram25_run0 :=
  box5620_15_gram25_run0_eq

private def box5620_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram25_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram25_left : Option (Grid 12) := box5620_15_gram25_leftRows.map Grid.ofRows
private theorem box5620_15_gram25_left_eq : splitChild? row5620Orientation.signs box5620_15_gram25_run0 0 0 1 9 (39845520158825) false = box5620_15_gram25_left := by decide +kernel

private def box5620_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram25_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram25_right : Option (Grid 12) := box5620_15_gram25_rightRows.map Grid.ofRows
private theorem box5620_15_gram25_right_eq : splitChild? row5620Orientation.signs box5620_15_gram25_run0 0 0 1 9 (39845520158825) true = box5620_15_gram25_right := by decide +kernel

private def box5620_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram25_left.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a25062603292613261904140312190321051a94391a291926190312190))).map Grid.toRows)
private def box5620_15_gram26_run0 : Option (Grid 12) := box5620_15_gram26_run0Rows.map Grid.ofRows
private theorem box5620_15_gram26_run0_eq : (box5620_15_gram25_left.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a25062603292613261904140312190321051a94391a291926190312190)) = box5620_15_gram26_run0 := by decide +kernel

private def box5620_15_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram26_run0.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a2506260329261326190414031))).map Grid.toRows)
private def box5620_15_gram26_run8 : Option (Grid 12) := box5620_15_gram26_run8Rows.map Grid.ofRows
private theorem box5620_15_gram26_run8_eq : (box5620_15_gram26_run0.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a2506260329261326190414031)) = box5620_15_gram26_run8 := by decide +kernel

private def box5620_15_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram26_run8.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210))).map Grid.toRows)
private def box5620_15_gram26_run16 : Option (Grid 12) := box5620_15_gram26_run16Rows.map Grid.ofRows
private theorem box5620_15_gram26_run16_eq : (box5620_15_gram26_run8.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210)) = box5620_15_gram26_run16 := by decide +kernel

private def box5620_15_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram26_run16.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062))).map Grid.toRows)
private def box5620_15_gram26_run24 : Option (Grid 12) := box5620_15_gram26_run24Rows.map Grid.ofRows
private theorem box5620_15_gram26_run24_eq : (box5620_15_gram26_run16.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062)) = box5620_15_gram26_run24 := by decide +kernel

private def box5620_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram26_run24.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a9))).map Grid.toRows)
private def box5620_15_gram26_run32 : Option (Grid 12) := box5620_15_gram26_run32Rows.map Grid.ofRows
private theorem box5620_15_gram26_run32_eq : (box5620_15_gram26_run24.bind (run row5620Orientation.signs 8 0x21a992a5a2535362a152a2919521652153a951a9)) = box5620_15_gram26_run32 := by decide +kernel

private def box5620_15_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram26_run32.bind (run row5620Orientation.signs 2 0x21a992a5))).map Grid.toRows)
private def box5620_15_gram26_run40 : Option (Grid 12) := box5620_15_gram26_run40Rows.map Grid.ofRows
private theorem box5620_15_gram26_run40_eq : (box5620_15_gram26_run32.bind (run row5620Orientation.signs 2 0x21a992a5)) = box5620_15_gram26_run40 := by decide +kernel

private theorem box5620_15_gram26_run : box5620_15_gram25_left.bind (run row5620Orientation.signs 42 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a25062603292613261904140312190321051a94391a291926190312190) = box5620_15_gram26_run40 :=
  run_from_eq row5620Orientation.signs 8 34 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a25062603292613261904140312190321051a94391a291926190312190 box5620_15_gram26_run0_eq (run_from_eq row5620Orientation.signs 8 26 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a2506260329261326190414031 box5620_15_gram26_run8_eq (run_from_eq row5620Orientation.signs 8 18 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210 box5620_15_gram26_run16_eq (run_from_eq row5620Orientation.signs 8 10 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062 box5620_15_gram26_run24_eq (run_from_eq row5620Orientation.signs 8 2 0x21a992a5a2535362a152a2919521652153a951a9 box5620_15_gram26_run32_eq (box5620_15_gram26_run40_eq)))))

def box5620_15_gram26 : Tree 12 := .close 42 0x21a992a5a2535362a152a2919521652153a951a995215120321051a9a29595a265925062a1326032a29192619521219051203210a29595a25062603292613261904140312190321051a94391a291926190312190
private theorem box5620_15_gram26_checked : box5620_15_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram26_run (by decide +kernel)

private def box5620_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram25_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram27_run0 : Option (Grid 12) := box5620_15_gram27_run0Rows.map Grid.ofRows
private theorem box5620_15_gram27_run0_eq : (box5620_15_gram25_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram27_run0 := by decide +kernel

private theorem box5620_15_gram27_run : box5620_15_gram25_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram27_run0 :=
  box5620_15_gram27_run0_eq

private def box5620_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram27_run0 0 0 3 9 (-160164063964344) false).map Grid.toRows)
private def box5620_15_gram27_left : Option (Grid 12) := box5620_15_gram27_leftRows.map Grid.ofRows
private theorem box5620_15_gram27_left_eq : splitChild? row5620Orientation.signs box5620_15_gram27_run0 0 0 3 9 (-160164063964344) false = box5620_15_gram27_left := by decide +kernel

private def box5620_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram27_run0 0 0 3 9 (-160164063964344) true).map Grid.toRows)
private def box5620_15_gram27_right : Option (Grid 12) := box5620_15_gram27_rightRows.map Grid.ofRows
private theorem box5620_15_gram27_right_eq : splitChild? row5620Orientation.signs box5620_15_gram27_run0 0 0 3 9 (-160164063964344) true = box5620_15_gram27_right := by decide +kernel

private def box5620_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram27_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram28_run0 : Option (Grid 12) := box5620_15_gram28_run0Rows.map Grid.ofRows
private theorem box5620_15_gram28_run0_eq : (box5620_15_gram27_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram28_run0 := by decide +kernel

private theorem box5620_15_gram28_run : box5620_15_gram27_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram28_run0 :=
  box5620_15_gram28_run0_eq

def box5620_15_gram28 : Tree 12 := .close 1 0x9031
private theorem box5620_15_gram28_checked : box5620_15_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram28_run (by decide +kernel)

private def box5620_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram27_right.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163a0636592506292612190a697a397769360939063))).map Grid.toRows)
private def box5620_15_gram29_run0 : Option (Grid 12) := box5620_15_gram29_run0Rows.map Grid.ofRows
private theorem box5620_15_gram29_run0_eq : (box5620_15_gram27_right.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163a0636592506292612190a697a397769360939063)) = box5620_15_gram29_run0 := by decide +kernel

private def box5620_15_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram29_run0.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163a0636592))).map Grid.toRows)
private def box5620_15_gram29_run8 : Option (Grid 12) := box5620_15_gram29_run8Rows.map Grid.ofRows
private theorem box5620_15_gram29_run8_eq : (box5620_15_gram29_run0.bind (run row5620Orientation.signs 8 0x90a550629521652151a051a9a176a1937163a0636592)) = box5620_15_gram29_run8 := by decide +kernel

private def box5620_15_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram29_run8.bind (run row5620Orientation.signs 3 0x90a550629521))).map Grid.toRows)
private def box5620_15_gram29_run16 : Option (Grid 12) := box5620_15_gram29_run16Rows.map Grid.ofRows
private theorem box5620_15_gram29_run16_eq : (box5620_15_gram29_run8.bind (run row5620Orientation.signs 3 0x90a550629521)) = box5620_15_gram29_run16 := by decide +kernel

private theorem box5620_15_gram29_run : box5620_15_gram27_right.bind (run row5620Orientation.signs 19 0x90a550629521652151a051a9a176a1937163a0636592506292612190a697a397769360939063) = box5620_15_gram29_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x90a550629521652151a051a9a176a1937163a0636592506292612190a697a397769360939063 box5620_15_gram29_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x90a550629521652151a051a9a176a1937163a0636592 box5620_15_gram29_run8_eq (box5620_15_gram29_run16_eq))

def box5620_15_gram29 : Tree 12 := .close 19 0x90a550629521652151a051a9a176a1937163a0636592506292612190a697a397769360939063
private theorem box5620_15_gram29_checked : box5620_15_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram29_run (by decide +kernel)

def box5620_15_gram27 : Tree 12 := .split 1 0x9031 3 9 (-160164063964344) box5620_15_gram28 box5620_15_gram29
private theorem box5620_15_gram27_checked : box5620_15_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram27_run box5620_15_gram27_left_eq box5620_15_gram27_right_eq box5620_15_gram28_checked box5620_15_gram29_checked

def box5620_15_gram25 : Tree 12 := .split 6 0xa176a1937163a697a3977693 1 9 (39845520158825) box5620_15_gram26 box5620_15_gram27
private theorem box5620_15_gram25_checked : box5620_15_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram25_run box5620_15_gram25_left_eq box5620_15_gram25_right_eq box5620_15_gram26_checked box5620_15_gram27_checked

def box5620_15_gram21 : Tree 12 := .split 4 0x7163769390639031 7 9 (-175982141581470) box5620_15_gram22 box5620_15_gram25
private theorem box5620_15_gram21_checked : box5620_15_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram21_run box5620_15_gram21_left_eq box5620_15_gram21_right_eq box5620_15_gram22_checked box5620_15_gram25_checked

private def box5620_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram20_right.bind (run row5620Orientation.signs 8 0x329692612130321021303296926121303210329692612130321021303296a193))).map Grid.toRows)
private def box5620_15_gram30_run0 : Option (Grid 12) := box5620_15_gram30_run0Rows.map Grid.ofRows
private theorem box5620_15_gram30_run0_eq : (box5620_15_gram20_right.bind (run row5620Orientation.signs 8 0x329692612130321021303296926121303210329692612130321021303296a193)) = box5620_15_gram30_run0 := by decide +kernel

private def box5620_15_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram30_run0.bind (run row5620Orientation.signs 8 0x32969261213032102130329692612130))).map Grid.toRows)
private def box5620_15_gram30_run8 : Option (Grid 12) := box5620_15_gram30_run8Rows.map Grid.ofRows
private theorem box5620_15_gram30_run8_eq : (box5620_15_gram30_run0.bind (run row5620Orientation.signs 8 0x32969261213032102130329692612130)) = box5620_15_gram30_run8 := by decide +kernel

private theorem box5620_15_gram30_run : box5620_15_gram20_right.bind (run row5620Orientation.signs 16 0x329692612130321021303296926121303210329692612130321021303296a193) = box5620_15_gram30_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x329692612130321021303296926121303210329692612130321021303296a193 box5620_15_gram30_run0_eq (box5620_15_gram30_run8_eq)

private def box5620_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram30_run8 0 0 7 9 (-175982141581470) false).map Grid.toRows)
private def box5620_15_gram30_left : Option (Grid 12) := box5620_15_gram30_leftRows.map Grid.ofRows
private theorem box5620_15_gram30_left_eq : splitChild? row5620Orientation.signs box5620_15_gram30_run8 0 0 7 9 (-175982141581470) false = box5620_15_gram30_left := by decide +kernel

private def box5620_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram30_run8 0 0 7 9 (-175982141581470) true).map Grid.toRows)
private def box5620_15_gram30_right : Option (Grid 12) := box5620_15_gram30_rightRows.map Grid.ofRows
private theorem box5620_15_gram30_right_eq : splitChild? row5620Orientation.signs box5620_15_gram30_run8 0 0 7 9 (-175982141581470) true = box5620_15_gram30_right := by decide +kernel

private def box5620_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram30_left.bind (run row5620Orientation.signs 7 0xa29595a23210a29321303210a397))).map Grid.toRows)
private def box5620_15_gram31_run0 : Option (Grid 12) := box5620_15_gram31_run0Rows.map Grid.ofRows
private theorem box5620_15_gram31_run0_eq : (box5620_15_gram30_left.bind (run row5620Orientation.signs 7 0xa29595a23210a29321303210a397)) = box5620_15_gram31_run0 := by decide +kernel

private theorem box5620_15_gram31_run : box5620_15_gram30_left.bind (run row5620Orientation.signs 7 0xa29595a23210a29321303210a397) = box5620_15_gram31_run0 :=
  box5620_15_gram31_run0_eq

private def box5620_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram31_run0 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram31_left : Option (Grid 12) := box5620_15_gram31_leftRows.map Grid.ofRows
private theorem box5620_15_gram31_left_eq : splitChild? row5620Orientation.signs box5620_15_gram31_run0 0 0 1 9 (39845520158825) false = box5620_15_gram31_left := by decide +kernel

private def box5620_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram31_run0 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram31_right : Option (Grid 12) := box5620_15_gram31_rightRows.map Grid.ofRows
private theorem box5620_15_gram31_right_eq : splitChild? row5620Orientation.signs box5620_15_gram31_run0 0 0 1 9 (39845520158825) true = box5620_15_gram31_right := by decide +kernel

private def box5620_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram31_left.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a95062a132603232919261))).map Grid.toRows)
private def box5620_15_gram32_run0 : Option (Grid 12) := box5620_15_gram32_run0Rows.map Grid.ofRows
private theorem box5620_15_gram32_run0_eq : (box5620_15_gram31_left.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a95062a132603232919261)) = box5620_15_gram32_run0 := by decide +kernel

private def box5620_15_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram32_run0.bind (run row5620Orientation.signs 3 0x92a5a2939521))).map Grid.toRows)
private def box5620_15_gram32_run8 : Option (Grid 12) := box5620_15_gram32_run8Rows.map Grid.ofRows
private theorem box5620_15_gram32_run8_eq : (box5620_15_gram32_run0.bind (run row5620Orientation.signs 3 0x92a5a2939521)) = box5620_15_gram32_run8 := by decide +kernel

private theorem box5620_15_gram32_run : box5620_15_gram31_left.bind (run row5620Orientation.signs 11 0x92a5a29395212130512051a95062a132603232919261) = box5620_15_gram32_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x92a5a29395212130512051a95062a132603232919261 box5620_15_gram32_run0_eq (box5620_15_gram32_run8_eq)

def box5620_15_gram32 : Tree 12 := .close 11 0x92a5a29395212130512051a95062a132603232919261
private theorem box5620_15_gram32_checked : box5620_15_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram32_run (by decide +kernel)

private def box5620_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram31_right.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a1326032926121303296a295a29395a29261))).map Grid.toRows)
private def box5620_15_gram33_run0 : Option (Grid 12) := box5620_15_gram33_run0Rows.map Grid.ofRows
private theorem box5620_15_gram33_run0_eq : (box5620_15_gram31_right.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a1326032926121303296a295a29395a29261)) = box5620_15_gram33_run0 := by decide +kernel

private def box5620_15_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram33_run0.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a132))).map Grid.toRows)
private def box5620_15_gram33_run8 : Option (Grid 12) := box5620_15_gram33_run8Rows.map Grid.ofRows
private theorem box5620_15_gram33_run8_eq : (box5620_15_gram33_run0.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a132)) = box5620_15_gram33_run8 := by decide +kernel

private def box5620_15_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram33_run8.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a132603292619521213051203210))).map Grid.toRows)
private def box5620_15_gram33_run16 : Option (Grid 12) := box5620_15_gram33_run16Rows.map Grid.ofRows
private theorem box5620_15_gram33_run16_eq : (box5620_15_gram33_run8.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a132603292619521213051203210)) = box5620_15_gram33_run16 := by decide +kernel

private def box5620_15_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram33_run16.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a2))).map Grid.toRows)
private def box5620_15_gram33_run24 : Option (Grid 12) := box5620_15_gram33_run24Rows.map Grid.ofRows
private theorem box5620_15_gram33_run24_eq : (box5620_15_gram33_run16.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a2)) = box5620_15_gram33_run24 := by decide +kernel

private def box5620_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram33_run24.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a132603292619521))).map Grid.toRows)
private def box5620_15_gram33_run32 : Option (Grid 12) := box5620_15_gram33_run32Rows.map Grid.ofRows
private theorem box5620_15_gram33_run32_eq : (box5620_15_gram33_run24.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a132603292619521)) = box5620_15_gram33_run32 := by decide +kernel

private def box5620_15_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram33_run32.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a1529521))).map Grid.toRows)
private def box5620_15_gram33_run40 : Option (Grid 12) := box5620_15_gram33_run40Rows.map Grid.ofRows
private theorem box5620_15_gram33_run40_eq : (box5620_15_gram33_run32.bind (run row5620Orientation.signs 8 0x329692a5a2939521213051a9329692a5a293a1529521)) = box5620_15_gram33_run40 := by decide +kernel

private def box5620_15_gram33_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram33_run40.bind (run row5620Orientation.signs 3 0x329692a5a293))).map Grid.toRows)
private def box5620_15_gram33_run48 : Option (Grid 12) := box5620_15_gram33_run48Rows.map Grid.ofRows
private theorem box5620_15_gram33_run48_eq : (box5620_15_gram33_run40.bind (run row5620Orientation.signs 3 0x329692a5a293)) = box5620_15_gram33_run48 := by decide +kernel

private theorem box5620_15_gram33_run : box5620_15_gram31_right.bind (run row5620Orientation.signs 51 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a1326032926121303296a295a29395a29261) = box5620_15_gram33_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a1326032926121303296a295a29395a29261 box5620_15_gram33_run0_eq (run_from_eq row5620Orientation.signs 8 35 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a132 box5620_15_gram33_run8_eq (run_from_eq row5620Orientation.signs 8 27 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a132603292619521213051203210 box5620_15_gram33_run16_eq (run_from_eq row5620Orientation.signs 8 19 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a2 box5620_15_gram33_run24_eq (run_from_eq row5620Orientation.signs 8 11 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a132603292619521 box5620_15_gram33_run32_eq (run_from_eq row5620Orientation.signs 8 3 0x329692a5a2939521213051a9329692a5a293a1529521 box5620_15_gram33_run40_eq (box5620_15_gram33_run48_eq))))))

def box5620_15_gram33 : Tree 12 := .close 51 0x329692a5a2939521213051a9329692a5a293a15295215120321051a95062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a265925062a1326032926121303296a295a29395a29261
private theorem box5620_15_gram33_checked : box5620_15_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram33_run (by decide +kernel)

def box5620_15_gram31 : Tree 12 := .split 7 0xa29595a23210a29321303210a397 1 9 (39845520158825) box5620_15_gram32 box5620_15_gram33
private theorem box5620_15_gram31_checked : box5620_15_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram31_run box5620_15_gram31_left_eq box5620_15_gram31_right_eq box5620_15_gram32_checked box5620_15_gram33_checked

private def box5620_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram30_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a23210a176a293716321303210a697a39732967693926121303210))).map Grid.toRows)
private def box5620_15_gram34_run0 : Option (Grid 12) := box5620_15_gram34_run0Rows.map Grid.ofRows
private theorem box5620_15_gram34_run0_eq : (box5620_15_gram30_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a23210a176a293716321303210a697a39732967693926121303210)) = box5620_15_gram34_run0 := by decide +kernel

private def box5620_15_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram34_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a23210a176a29371632130))).map Grid.toRows)
private def box5620_15_gram34_run8 : Option (Grid 12) := box5620_15_gram34_run8Rows.map Grid.ofRows
private theorem box5620_15_gram34_run8_eq : (box5620_15_gram34_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a29595a23210a176a29371632130)) = box5620_15_gram34_run8 := by decide +kernel

private def box5620_15_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram34_run8.bind (run row5620Orientation.signs 5 0xa29595a2a29595a2a295))).map Grid.toRows)
private def box5620_15_gram34_run16 : Option (Grid 12) := box5620_15_gram34_run16Rows.map Grid.ofRows
private theorem box5620_15_gram34_run16_eq : (box5620_15_gram34_run8.bind (run row5620Orientation.signs 5 0xa29595a2a29595a2a295)) = box5620_15_gram34_run16 := by decide +kernel

private theorem box5620_15_gram34_run : box5620_15_gram30_right.bind (run row5620Orientation.signs 21 0xa29595a2a29595a2a29595a2a29595a23210a176a293716321303210a697a39732967693926121303210) = box5620_15_gram34_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0xa29595a2a29595a2a29595a2a29595a23210a176a293716321303210a697a39732967693926121303210 box5620_15_gram34_run0_eq (run_from_eq row5620Orientation.signs 8 5 0xa29595a2a29595a2a29595a2a29595a23210a176a29371632130 box5620_15_gram34_run8_eq (box5620_15_gram34_run16_eq))

private def box5620_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram34_run16 0 0 1 9 (39845520158825) false).map Grid.toRows)
private def box5620_15_gram34_left : Option (Grid 12) := box5620_15_gram34_leftRows.map Grid.ofRows
private theorem box5620_15_gram34_left_eq : splitChild? row5620Orientation.signs box5620_15_gram34_run16 0 0 1 9 (39845520158825) false = box5620_15_gram34_left := by decide +kernel

private def box5620_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram34_run16 0 0 1 9 (39845520158825) true).map Grid.toRows)
private def box5620_15_gram34_right : Option (Grid 12) := box5620_15_gram34_rightRows.map Grid.ofRows
private theorem box5620_15_gram34_right_eq : splitChild? row5620Orientation.signs box5620_15_gram34_run16 0 0 1 9 (39845520158825) true = box5620_15_gram34_right := by decide +kernel

private def box5620_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram34_left.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a2935062a132603232919261))).map Grid.toRows)
private def box5620_15_gram35_run0 : Option (Grid 12) := box5620_15_gram35_run0Rows.map Grid.ofRows
private theorem box5620_15_gram35_run0_eq : (box5620_15_gram34_left.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a2935062a132603232919261)) = box5620_15_gram35_run0 := by decide +kernel

private def box5620_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram35_run0.bind (run row5620Orientation.signs 3 0x92a595212130))).map Grid.toRows)
private def box5620_15_gram35_run8 : Option (Grid 12) := box5620_15_gram35_run8Rows.map Grid.ofRows
private theorem box5620_15_gram35_run8_eq : (box5620_15_gram35_run0.bind (run row5620Orientation.signs 3 0x92a595212130)) = box5620_15_gram35_run8 := by decide +kernel

private theorem box5620_15_gram35_run : box5620_15_gram34_left.bind (run row5620Orientation.signs 11 0x92a595212130512051a9a2935062a132603232919261) = box5620_15_gram35_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x92a595212130512051a9a2935062a132603232919261 box5620_15_gram35_run0_eq (box5620_15_gram35_run8_eq)

def box5620_15_gram35 : Tree 12 := .close 11 0x92a595212130512051a9a2935062a132603232919261
private theorem box5620_15_gram35_checked : box5620_15_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram35_run (by decide +kernel)

private def box5620_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram34_right.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a26592926121303296a295a29395a29261))).map Grid.toRows)
private def box5620_15_gram36_run0 : Option (Grid 12) := box5620_15_gram36_run0Rows.map Grid.ofRows
private theorem box5620_15_gram36_run0_eq : (box5620_15_gram34_right.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a26592926121303296a295a29395a29261)) = box5620_15_gram36_run0 := by decide +kernel

private def box5620_15_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run0.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a2))).map Grid.toRows)
private def box5620_15_gram36_run8 : Option (Grid 12) := box5620_15_gram36_run8Rows.map Grid.ofRows
private theorem box5620_15_gram36_run8_eq : (box5620_15_gram36_run0.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a2)) = box5620_15_gram36_run8 := by decide +kernel

private def box5620_15_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run8.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a132))).map Grid.toRows)
private def box5620_15_gram36_run16 : Option (Grid 12) := box5620_15_gram36_run16Rows.map Grid.ofRows
private theorem box5620_15_gram36_run16_eq : (box5620_15_gram36_run8.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a132)) = box5620_15_gram36_run16 := by decide +kernel

private def box5620_15_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run16.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120))).map Grid.toRows)
private def box5620_15_gram36_run24 : Option (Grid 12) := box5620_15_gram36_run24Rows.map Grid.ofRows
private theorem box5620_15_gram36_run24_eq : (box5620_15_gram36_run16.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120)) = box5620_15_gram36_run24 := by decide +kernel

private def box5620_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run24.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a293))).map Grid.toRows)
private def box5620_15_gram36_run32 : Option (Grid 12) := box5620_15_gram36_run32Rows.map Grid.ofRows
private theorem box5620_15_gram36_run32_eq : (box5620_15_gram36_run24.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a293)) = box5620_15_gram36_run32 := by decide +kernel

private def box5620_15_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run32.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261))).map Grid.toRows)
private def box5620_15_gram36_run40 : Option (Grid 12) := box5620_15_gram36_run40Rows.map Grid.ofRows
private theorem box5620_15_gram36_run40_eq : (box5620_15_gram36_run32.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261)) = box5620_15_gram36_run40 := by decide +kernel

private def box5620_15_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run40.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a9))).map Grid.toRows)
private def box5620_15_gram36_run48 : Option (Grid 12) := box5620_15_gram36_run48Rows.map Grid.ofRows
private theorem box5620_15_gram36_run48_eq : (box5620_15_gram36_run40.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a9)) = box5620_15_gram36_run48 := by decide +kernel

private def box5620_15_gram36_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run48.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062))).map Grid.toRows)
private def box5620_15_gram36_run56 : Option (Grid 12) := box5620_15_gram36_run56Rows.map Grid.ofRows
private theorem box5620_15_gram36_run56_eq : (box5620_15_gram36_run48.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062)) = box5620_15_gram36_run56 := by decide +kernel

private def box5620_15_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run56.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a152))).map Grid.toRows)
private def box5620_15_gram36_run64 : Option (Grid 12) := box5620_15_gram36_run64Rows.map Grid.ofRows
private theorem box5620_15_gram36_run64_eq : (box5620_15_gram36_run56.bind (run row5620Orientation.signs 8 0x92a5a29395212130512051a9329692a5a2935062a152)) = box5620_15_gram36_run64 := by decide +kernel

private def box5620_15_gram36_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram36_run64.bind (run row5620Orientation.signs 3 0x92a5a2939521))).map Grid.toRows)
private def box5620_15_gram36_run72 : Option (Grid 12) := box5620_15_gram36_run72Rows.map Grid.ofRows
private theorem box5620_15_gram36_run72_eq : (box5620_15_gram36_run64.bind (run row5620Orientation.signs 3 0x92a5a2939521)) = box5620_15_gram36_run72 := by decide +kernel

private theorem box5620_15_gram36_run : box5620_15_gram34_right.bind (run row5620Orientation.signs 75 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a26592926121303296a295a29395a29261) = box5620_15_gram36_run72 :=
  run_from_eq row5620Orientation.signs 8 67 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a26592926121303296a295a29395a29261 box5620_15_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 59 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a2 box5620_15_gram36_run8_eq (run_from_eq row5620Orientation.signs 8 51 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a132 box5620_15_gram36_run16_eq (run_from_eq row5620Orientation.signs 8 43 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120 box5620_15_gram36_run24_eq (run_from_eq row5620Orientation.signs 8 35 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a293 box5620_15_gram36_run32_eq (run_from_eq row5620Orientation.signs 8 27 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261 box5620_15_gram36_run40_eq (run_from_eq row5620Orientation.signs 8 19 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a9 box5620_15_gram36_run48_eq (run_from_eq row5620Orientation.signs 8 11 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062 box5620_15_gram36_run56_eq (run_from_eq row5620Orientation.signs 8 3 0x92a5a29395212130512051a9329692a5a2935062a152 box5620_15_gram36_run64_eq (box5620_15_gram36_run72_eq)))))))))

def box5620_15_gram36 : Tree 12 := .close 75 0x92a5a29395212130512051a9329692a5a2935062a1526032952121305120321051a932965062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295a29395a25062a13260329261213032103296a295a29395a26592926121303296a295a29395a29261
private theorem box5620_15_gram36_checked : box5620_15_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram36_run (by decide +kernel)

def box5620_15_gram34 : Tree 12 := .split 21 0xa29595a2a29595a2a29595a2a29595a23210a176a293716321303210a697a39732967693926121303210 1 9 (39845520158825) box5620_15_gram35 box5620_15_gram36
private theorem box5620_15_gram34_checked : box5620_15_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram34_run box5620_15_gram34_left_eq box5620_15_gram34_right_eq box5620_15_gram35_checked box5620_15_gram36_checked

def box5620_15_gram30 : Tree 12 := .split 16 0x329692612130321021303296926121303210329692612130321021303296a193 7 9 (-175982141581470) box5620_15_gram31 box5620_15_gram34
private theorem box5620_15_gram30_checked : box5620_15_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram30_run box5620_15_gram30_left_eq box5620_15_gram30_right_eq box5620_15_gram31_checked box5620_15_gram34_checked

def box5620_15_gram20 : Tree 12 := .split 1 0xa194 3 9 (-150257105227325) box5620_15_gram21 box5620_15_gram30
private theorem box5620_15_gram20_checked : box5620_15_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram20_run box5620_15_gram20_left_eq box5620_15_gram20_right_eq box5620_15_gram21_checked box5620_15_gram30_checked

private def box5620_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_15_gram37_run0 : Option (Grid 12) := box5620_15_gram37_run0Rows.map Grid.ofRows
private theorem box5620_15_gram37_run0_eq : (box5620_15_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_15_gram37_run0 := by decide +kernel

private theorem box5620_15_gram37_run : box5620_15_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_15_gram37_run0 :=
  box5620_15_gram37_run0_eq

private def box5620_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram37_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram37_left : Option (Grid 12) := box5620_15_gram37_leftRows.map Grid.ofRows
private theorem box5620_15_gram37_left_eq : splitChild? row5620Orientation.signs box5620_15_gram37_run0 0 0 3 9 (-150257105227325) false = box5620_15_gram37_left := by decide +kernel

private def box5620_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram37_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram37_right : Option (Grid 12) := box5620_15_gram37_rightRows.map Grid.ofRows
private theorem box5620_15_gram37_right_eq : splitChild? row5620Orientation.signs box5620_15_gram37_run0 0 0 3 9 (-150257105227325) true = box5620_15_gram37_right := by decide +kernel

private def box5620_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram37_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram38_run0 : Option (Grid 12) := box5620_15_gram38_run0Rows.map Grid.ofRows
private theorem box5620_15_gram38_run0_eq : (box5620_15_gram37_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram38_run0 := by decide +kernel

private theorem box5620_15_gram38_run : box5620_15_gram37_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram38_run0 :=
  box5620_15_gram38_run0_eq

def box5620_15_gram38 : Tree 12 := .close 1 0x9031
private theorem box5620_15_gram38_checked : box5620_15_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram38_run (by decide +kernel)

private def box5620_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram37_right.bind (run row5620Orientation.signs 8 0x321080312130321021303210429021303296a1939063))).map Grid.toRows)
private def box5620_15_gram39_run0 : Option (Grid 12) := box5620_15_gram39_run0Rows.map Grid.ofRows
private theorem box5620_15_gram39_run0_eq : (box5620_15_gram37_right.bind (run row5620Orientation.signs 8 0x321080312130321021303210429021303296a1939063)) = box5620_15_gram39_run0 := by decide +kernel

private def box5620_15_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram39_run0.bind (run row5620Orientation.signs 3 0x321080312130))).map Grid.toRows)
private def box5620_15_gram39_run8 : Option (Grid 12) := box5620_15_gram39_run8Rows.map Grid.ofRows
private theorem box5620_15_gram39_run8_eq : (box5620_15_gram39_run0.bind (run row5620Orientation.signs 3 0x321080312130)) = box5620_15_gram39_run8 := by decide +kernel

private theorem box5620_15_gram39_run : box5620_15_gram37_right.bind (run row5620Orientation.signs 11 0x321080312130321021303210429021303296a1939063) = box5620_15_gram39_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x321080312130321021303210429021303296a1939063 box5620_15_gram39_run0_eq (box5620_15_gram39_run8_eq)

private def box5620_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram39_run8 0 0 7 9 (-175982141581470) false).map Grid.toRows)
private def box5620_15_gram39_left : Option (Grid 12) := box5620_15_gram39_leftRows.map Grid.ofRows
private theorem box5620_15_gram39_left_eq : splitChild? row5620Orientation.signs box5620_15_gram39_run8 0 0 7 9 (-175982141581470) false = box5620_15_gram39_left := by decide +kernel

private def box5620_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram39_run8 0 0 7 9 (-175982141581470) true).map Grid.toRows)
private def box5620_15_gram39_right : Option (Grid 12) := box5620_15_gram39_rightRows.map Grid.ofRows
private theorem box5620_15_gram39_right_eq : splitChild? row5620Orientation.signs box5620_15_gram39_run8 0 0 7 9 (-175982141581470) true = box5620_15_gram39_right := by decide +kernel

private def box5620_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram39_left.bind (run row5620Orientation.signs 8 0x806282a3a83282a3a29595a2a893a293a873a397))).map Grid.toRows)
private def box5620_15_gram40_run0 : Option (Grid 12) := box5620_15_gram40_run0Rows.map Grid.ofRows
private theorem box5620_15_gram40_run0_eq : (box5620_15_gram39_left.bind (run row5620Orientation.signs 8 0x806282a3a83282a3a29595a2a893a293a873a397)) = box5620_15_gram40_run0 := by decide +kernel

private def box5620_15_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram40_run0.bind (run row5620Orientation.signs 2 0x806282a3))).map Grid.toRows)
private def box5620_15_gram40_run8 : Option (Grid 12) := box5620_15_gram40_run8Rows.map Grid.ofRows
private theorem box5620_15_gram40_run8_eq : (box5620_15_gram40_run0.bind (run row5620Orientation.signs 2 0x806282a3)) = box5620_15_gram40_run8 := by decide +kernel

private theorem box5620_15_gram40_run : box5620_15_gram39_left.bind (run row5620Orientation.signs 10 0x806282a3a83282a3a29595a2a893a293a873a397) = box5620_15_gram40_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x806282a3a83282a3a29595a2a893a293a873a397 box5620_15_gram40_run0_eq (box5620_15_gram40_run8_eq)

private def box5620_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram40_run8 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram40_left : Option (Grid 12) := box5620_15_gram40_leftRows.map Grid.ofRows
private theorem box5620_15_gram40_left_eq : splitChild? row5620Orientation.signs box5620_15_gram40_run8 0 0 1 9 (59783816569271) false = box5620_15_gram40_left := by decide +kernel

private def box5620_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram40_run8 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram40_right : Option (Grid 12) := box5620_15_gram40_rightRows.map Grid.ofRows
private theorem box5620_15_gram40_right_eq : splitChild? row5620Orientation.signs box5620_15_gram40_run8 0 0 1 9 (59783816569271) true = box5620_15_gram40_right := by decide +kernel

private theorem box5620_15_gram41_run : box5620_15_gram40_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram40_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram40_left

private def box5620_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram40_left 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram41_left : Option (Grid 12) := box5620_15_gram41_leftRows.map Grid.ofRows
private theorem box5620_15_gram41_left_eq : splitChild? row5620Orientation.signs box5620_15_gram40_left 0 0 3 9 (-140350146490306) false = box5620_15_gram41_left := by decide +kernel

private def box5620_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram40_left 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram41_right : Option (Grid 12) := box5620_15_gram41_rightRows.map Grid.ofRows
private theorem box5620_15_gram41_right_eq : splitChild? row5620Orientation.signs box5620_15_gram40_left 0 0 3 9 (-140350146490306) true = box5620_15_gram41_right := by decide +kernel

private def box5620_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram41_left.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293a1936093906398438043439140919031))).map Grid.toRows)
private def box5620_15_gram42_run0 : Option (Grid 12) := box5620_15_gram42_run0Rows.map Grid.ofRows
private theorem box5620_15_gram42_run0_eq : (box5620_15_gram41_left.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293a1936093906398438043439140919031)) = box5620_15_gram42_run0 := by decide +kernel

private def box5620_15_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293))).map Grid.toRows)
private def box5620_15_gram42_run8 : Option (Grid 12) := box5620_15_gram42_run8Rows.map Grid.ofRows
private theorem box5620_15_gram42_run8_eq : (box5620_15_gram42_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293)) = box5620_15_gram42_run8 := by decide +kernel

private def box5620_15_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a28062506282914291409198412190))).map Grid.toRows)
private def box5620_15_gram42_run16 : Option (Grid 12) := box5620_15_gram42_run16Rows.map Grid.ofRows
private theorem box5620_15_gram42_run16_eq : (box5620_15_gram42_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a28062506282914291409198412190)) = box5620_15_gram42_run16 := by decide +kernel

private def box5620_15_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a6934283716382438043))).map Grid.toRows)
private def box5620_15_gram42_run24 : Option (Grid 12) := box5620_15_gram42_run24Rows.map Grid.ofRows
private theorem box5620_15_gram42_run24_eq : (box5620_15_gram42_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a6934283716382438043)) = box5620_15_gram42_run24 := by decide +kernel

private def box5620_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176))).map Grid.toRows)
private def box5620_15_gram42_run32 : Option (Grid 12) := box5620_15_gram42_run32Rows.map Grid.ofRows
private theorem box5620_15_gram42_run32_eq : (box5620_15_gram42_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176)) = box5620_15_gram42_run32 := by decide +kernel

private def box5620_15_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a98396329692866582856298419521))).map Grid.toRows)
private def box5620_15_gram42_run40 : Option (Grid 12) := box5620_15_gram42_run40Rows.map Grid.ofRows
private theorem box5620_15_gram42_run40_eq : (box5620_15_gram42_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a98396329692866582856298419521)) = box5620_15_gram42_run40 := by decide +kernel

private def box5620_15_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run40.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a9))).map Grid.toRows)
private def box5620_15_gram42_run48 : Option (Grid 12) := box5620_15_gram42_run48Rows.map Grid.ofRows
private theorem box5620_15_gram42_run48_eq : (box5620_15_gram42_run40.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a9)) = box5620_15_gram42_run48 := by decide +kernel

private def box5620_15_gram42_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run48.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062))).map Grid.toRows)
private def box5620_15_gram42_run56 : Option (Grid 12) := box5620_15_gram42_run56Rows.map Grid.ofRows
private theorem box5620_15_gram42_run56_eq : (box5620_15_gram42_run48.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062)) = box5620_15_gram42_run56 := by decide +kernel

private def box5620_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram42_run56.bind (run row5620Orientation.signs 2 0x90a5a083))).map Grid.toRows)
private def box5620_15_gram42_run64 : Option (Grid 12) := box5620_15_gram42_run64Rows.map Grid.ofRows
private theorem box5620_15_gram42_run64_eq : (box5620_15_gram42_run56.bind (run row5620Orientation.signs 2 0x90a5a083)) = box5620_15_gram42_run64 := by decide +kernel

private theorem box5620_15_gram42_run : box5620_15_gram41_left.bind (run row5620Orientation.signs 66 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293a1936093906398438043439140919031) = box5620_15_gram42_run64 :=
  run_from_eq row5620Orientation.signs 8 58 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293a1936093906398438043439140919031 box5620_15_gram42_run0_eq (run_from_eq row5620Orientation.signs 8 50 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293 box5620_15_gram42_run8_eq (run_from_eq row5620Orientation.signs 8 42 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a28062506282914291409198412190 box5620_15_gram42_run16_eq (run_from_eq row5620Orientation.signs 8 34 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a6934283716382438043 box5620_15_gram42_run24_eq (run_from_eq row5620Orientation.signs 8 26 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176 box5620_15_gram42_run32_eq (run_from_eq row5620Orientation.signs 8 18 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a98396329692866582856298419521 box5620_15_gram42_run40_eq (run_from_eq row5620Orientation.signs 8 10 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a9 box5620_15_gram42_run48_eq (run_from_eq row5620Orientation.signs 8 2 0x90a5a083a8435043a4925492a092536280625062 box5620_15_gram42_run56_eq (box5620_15_gram42_run64_eq))))))))

def box5620_15_gram42 : Tree 12 := .close 66 0x90a5a083a8435043a4925492a0925362806250625432a2914291952165212130532053a951a983963296928665828562984195215421219081305120321083969286a176a29582948194a693428371638243804395a280625062829142914091984121904230813051a9a397839681947693a293a1936093906398438043439140919031
private theorem box5620_15_gram42_checked : box5620_15_gram42.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram42_run (by decide +kernel)

private def box5620_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram41_right.bind (run row5620Orientation.signs 8 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062a832a13260322130a397b38732968793))).map Grid.toRows)
private def box5620_15_gram43_run0 : Option (Grid 12) := box5620_15_gram43_run0Rows.map Grid.ofRows
private theorem box5620_15_gram43_run0_eq : (box5620_15_gram41_right.bind (run row5620Orientation.signs 8 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062a832a13260322130a397b38732968793)) = box5620_15_gram43_run0 := by decide +kernel

private def box5620_15_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram43_run0.bind (run row5620Orientation.signs 8 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062))).map Grid.toRows)
private def box5620_15_gram43_run8 : Option (Grid 12) := box5620_15_gram43_run8Rows.map Grid.ofRows
private theorem box5620_15_gram43_run8_eq : (box5620_15_gram43_run0.bind (run row5620Orientation.signs 8 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062)) = box5620_15_gram43_run8 := by decide +kernel

private def box5620_15_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram43_run8.bind (run row5620Orientation.signs 8 0x32a9a2b592a5b293a293ba7395212130))).map Grid.toRows)
private def box5620_15_gram43_run16 : Option (Grid 12) := box5620_15_gram43_run16Rows.map Grid.ofRows
private theorem box5620_15_gram43_run16_eq : (box5620_15_gram43_run8.bind (run row5620Orientation.signs 8 0x32a9a2b592a5b293a293ba7395212130)) = box5620_15_gram43_run16 := by decide +kernel

private theorem box5620_15_gram43_run : box5620_15_gram41_right.bind (run row5620Orientation.signs 24 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062a832a13260322130a397b38732968793) = box5620_15_gram43_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062a832a13260322130a397b38732968793 box5620_15_gram43_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062 box5620_15_gram43_run8_eq (box5620_15_gram43_run16_eq))

def box5620_15_gram43 : Tree 12 := .close 24 0x32a9a2b592a5b293a293ba73952121305120321051a9b9a7b38787a3ba735062a832a13260322130a397b38732968793
private theorem box5620_15_gram43_checked : box5620_15_gram43.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram43_run (by decide +kernel)

def box5620_15_gram41 : Tree 12 := .split 0 0x0 3 9 (-140350146490306) box5620_15_gram42 box5620_15_gram43
private theorem box5620_15_gram41_checked : box5620_15_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram41_run box5620_15_gram41_left_eq box5620_15_gram41_right_eq box5620_15_gram42_checked box5620_15_gram43_checked

private def box5620_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram40_right.bind (run row5620Orientation.signs 8 0x3210219432844283429121308396329692868294429198414230813081948043439140919031))).map Grid.toRows)
private def box5620_15_gram44_run0 : Option (Grid 12) := box5620_15_gram44_run0Rows.map Grid.ofRows
private theorem box5620_15_gram44_run0_eq : (box5620_15_gram40_right.bind (run row5620Orientation.signs 8 0x3210219432844283429121308396329692868294429198414230813081948043439140919031)) = box5620_15_gram44_run0 := by decide +kernel

private def box5620_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram44_run0.bind (run row5620Orientation.signs 8 0x32102194328442834291213083963296928682944291))).map Grid.toRows)
private def box5620_15_gram44_run8 : Option (Grid 12) := box5620_15_gram44_run8Rows.map Grid.ofRows
private theorem box5620_15_gram44_run8_eq : (box5620_15_gram44_run0.bind (run row5620Orientation.signs 8 0x32102194328442834291213083963296928682944291)) = box5620_15_gram44_run8 := by decide +kernel

private def box5620_15_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram44_run8.bind (run row5620Orientation.signs 3 0x321021943284))).map Grid.toRows)
private def box5620_15_gram44_run16 : Option (Grid 12) := box5620_15_gram44_run16Rows.map Grid.ofRows
private theorem box5620_15_gram44_run16_eq : (box5620_15_gram44_run8.bind (run row5620Orientation.signs 3 0x321021943284)) = box5620_15_gram44_run16 := by decide +kernel

private theorem box5620_15_gram44_run : box5620_15_gram40_right.bind (run row5620Orientation.signs 19 0x3210219432844283429121308396329692868294429198414230813081948043439140919031) = box5620_15_gram44_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x3210219432844283429121308396329692868294429198414230813081948043439140919031 box5620_15_gram44_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x32102194328442834291213083963296928682944291 box5620_15_gram44_run8_eq (box5620_15_gram44_run16_eq))

def box5620_15_gram44 : Tree 12 := .close 19 0x3210219432844283429121308396329692868294429198414230813081948043439140919031
private theorem box5620_15_gram44_checked : box5620_15_gram44.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram44_run (by decide +kernel)

def box5620_15_gram40 : Tree 12 := .split 10 0x806282a3a83282a3a29595a2a893a293a873a397 1 9 (59783816569271) box5620_15_gram41 box5620_15_gram44
private theorem box5620_15_gram40_checked : box5620_15_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram40_run box5620_15_gram40_left_eq box5620_15_gram40_right_eq box5620_15_gram41_checked box5620_15_gram44_checked

private def box5620_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram39_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_15_gram45_run0 : Option (Grid 12) := box5620_15_gram45_run0Rows.map Grid.ofRows
private theorem box5620_15_gram45_run0_eq : (box5620_15_gram39_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_15_gram45_run0 := by decide +kernel

private theorem box5620_15_gram45_run : box5620_15_gram39_right.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_15_gram45_run0 :=
  box5620_15_gram45_run0_eq

private def box5620_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram45_run0 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram45_left : Option (Grid 12) := box5620_15_gram45_leftRows.map Grid.ofRows
private theorem box5620_15_gram45_left_eq : splitChild? row5620Orientation.signs box5620_15_gram45_run0 0 0 1 9 (59783816569271) false = box5620_15_gram45_left := by decide +kernel

private def box5620_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram45_run0 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram45_right : Option (Grid 12) := box5620_15_gram45_rightRows.map Grid.ofRows
private theorem box5620_15_gram45_right_eq : splitChild? row5620Orientation.signs box5620_15_gram45_run0 0 0 1 9 (59783816569271) true = box5620_15_gram45_right := by decide +kernel

private theorem box5620_15_gram46_run : box5620_15_gram45_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram45_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram45_left

private def box5620_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram45_left 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram46_left : Option (Grid 12) := box5620_15_gram46_leftRows.map Grid.ofRows
private theorem box5620_15_gram46_left_eq : splitChild? row5620Orientation.signs box5620_15_gram45_left 0 0 3 9 (-140350146490306) false = box5620_15_gram46_left := by decide +kernel

private def box5620_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram45_left 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram46_right : Option (Grid 12) := box5620_15_gram46_rightRows.map Grid.ofRows
private theorem box5620_15_gram46_right_eq : splitChild? row5620Orientation.signs box5620_15_gram45_left 0 0 3 9 (-140350146490306) true = box5620_15_gram46_right := by decide +kernel

private def box5620_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram46_left.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693a1937193609390639843439140919031))).map Grid.toRows)
private def box5620_15_gram47_run0 : Option (Grid 12) := box5620_15_gram47_run0Rows.map Grid.ofRows
private theorem box5620_15_gram47_run0_eq : (box5620_15_gram46_left.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693a1937193609390639843439140919031)) = box5620_15_gram47_run0 := by decide +kernel

private def box5620_15_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram47_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693))).map Grid.toRows)
private def box5620_15_gram47_run8 : Option (Grid 12) := box5620_15_gram47_run8Rows.map Grid.ofRows
private theorem box5620_15_gram47_run8_eq : (box5620_15_gram47_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693)) = box5620_15_gram47_run8 := by decide +kernel

private def box5620_15_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram47_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a063804380625062))).map Grid.toRows)
private def box5620_15_gram47_run16 : Option (Grid 12) := box5620_15_gram47_run16Rows.map Grid.ofRows
private theorem box5620_15_gram47_run16_eq : (box5620_15_gram47_run8.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a063804380625062)) = box5620_15_gram47_run16 := by decide +kernel

private def box5620_15_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram47_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130))).map Grid.toRows)
private def box5620_15_gram47_run24 : Option (Grid 12) := box5620_15_gram47_run24Rows.map Grid.ofRows
private theorem box5620_15_gram47_run24_eq : (box5620_15_gram47_run16.bind (run row5620Orientation.signs 8 0x92a5a2919521213051a9329692869841952151a08130)) = box5620_15_gram47_run24 := by decide +kernel

private def box5620_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram47_run24.bind (run row5620Orientation.signs 3 0x92a5a2919521))).map Grid.toRows)
private def box5620_15_gram47_run32 : Option (Grid 12) := box5620_15_gram47_run32Rows.map Grid.ofRows
private theorem box5620_15_gram47_run32_eq : (box5620_15_gram47_run24.bind (run row5620Orientation.signs 3 0x92a5a2919521)) = box5620_15_gram47_run32 := by decide +kernel

private theorem box5620_15_gram47_run : box5620_15_gram46_left.bind (run row5620Orientation.signs 35 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693a1937193609390639843439140919031) = box5620_15_gram47_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693a1937193609390639843439140919031 box5620_15_gram47_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693 box5620_15_gram47_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a063804380625062 box5620_15_gram47_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x92a5a2919521213051a9329692869841952151a08130 box5620_15_gram47_run24_eq (box5620_15_gram47_run32_eq))))

def box5620_15_gram47 : Tree 12 := .close 35 0x92a5a2919521213051a9329692869841952151a081303210a17661737163a0638043806250628291219051a9a697a397839681947693a1937193609390639843439140919031
private theorem box5620_15_gram47_checked : box5620_15_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram47_run (by decide +kernel)

private def box5620_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram46_right.bind (run row5620Orientation.signs 8 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a29395a25062a13260322130a3973296a293))).map Grid.toRows)
private def box5620_15_gram48_run0 : Option (Grid 12) := box5620_15_gram48_run0Rows.map Grid.ofRows
private theorem box5620_15_gram48_run0_eq : (box5620_15_gram46_right.bind (run row5620Orientation.signs 8 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a29395a25062a13260322130a3973296a293)) = box5620_15_gram48_run0 := by decide +kernel

private def box5620_15_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram48_run0.bind (run row5620Orientation.signs 8 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a293))).map Grid.toRows)
private def box5620_15_gram48_run8 : Option (Grid 12) := box5620_15_gram48_run8Rows.map Grid.ofRows
private theorem box5620_15_gram48_run8_eq : (box5620_15_gram48_run0.bind (run row5620Orientation.signs 8 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a293)) = box5620_15_gram48_run8 := by decide +kernel

private def box5620_15_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram48_run8.bind (run row5620Orientation.signs 8 0x21636152513265212130321053a951a9329692a5a29395a2))).map Grid.toRows)
private def box5620_15_gram48_run16 : Option (Grid 12) := box5620_15_gram48_run16Rows.map Grid.ofRows
private theorem box5620_15_gram48_run16_eq : (box5620_15_gram48_run8.bind (run row5620Orientation.signs 8 0x21636152513265212130321053a951a9329692a5a29395a2)) = box5620_15_gram48_run16 := by decide +kernel

private def box5620_15_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram48_run16.bind (run row5620Orientation.signs 4 0x2163615251326521))).map Grid.toRows)
private def box5620_15_gram48_run24 : Option (Grid 12) := box5620_15_gram48_run24Rows.map Grid.ofRows
private theorem box5620_15_gram48_run24_eq : (box5620_15_gram48_run16.bind (run row5620Orientation.signs 4 0x2163615251326521)) = box5620_15_gram48_run24 := by decide +kernel

private theorem box5620_15_gram48_run : box5620_15_gram46_right.bind (run row5620Orientation.signs 28 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a29395a25062a13260322130a3973296a293) = box5620_15_gram48_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a29395a25062a13260322130a3973296a293 box5620_15_gram48_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a293 box5620_15_gram48_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x21636152513265212130321053a951a9329692a5a29395a2 box5620_15_gram48_run16_eq (box5620_15_gram48_run24_eq)))

def box5620_15_gram48 : Tree 12 := .close 28 0x21636152513265212130321053a951a9329692a5a29395a29521213053205120321051a9a295a29395a25062a13260322130a3973296a293
private theorem box5620_15_gram48_checked : box5620_15_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram48_run (by decide +kernel)

def box5620_15_gram46 : Tree 12 := .split 0 0x0 3 9 (-140350146490306) box5620_15_gram47 box5620_15_gram48
private theorem box5620_15_gram46_checked : box5620_15_gram46.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram46_run box5620_15_gram46_left_eq box5620_15_gram46_right_eq box5620_15_gram47_checked box5620_15_gram48_checked

private def box5620_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram45_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031))).map Grid.toRows)
private def box5620_15_gram49_run0 : Option (Grid 12) := box5620_15_gram49_run0Rows.map Grid.ofRows
private theorem box5620_15_gram49_run0_eq : (box5620_15_gram45_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031)) = box5620_15_gram49_run0 := by decide +kernel

private def box5620_15_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram49_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230))).map Grid.toRows)
private def box5620_15_gram49_run8 : Option (Grid 12) := box5620_15_gram49_run8Rows.map Grid.ofRows
private theorem box5620_15_gram49_run8_eq : (box5620_15_gram49_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230)) = box5620_15_gram49_run8 := by decide +kernel

private def box5620_15_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram49_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296))).map Grid.toRows)
private def box5620_15_gram49_run16 : Option (Grid 12) := box5620_15_gram49_run16Rows.map Grid.ofRows
private theorem box5620_15_gram49_run16_eq : (box5620_15_gram49_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296)) = box5620_15_gram49_run16 := by decide +kernel

private def box5620_15_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram49_run16.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_15_gram49_run24 : Option (Grid 12) := box5620_15_gram49_run24Rows.map Grid.ofRows
private theorem box5620_15_gram49_run24_eq : (box5620_15_gram49_run16.bind (run row5620Orientation.signs 1 0x3120)) = box5620_15_gram49_run24 := by decide +kernel

private theorem box5620_15_gram49_run : box5620_15_gram45_right.bind (run row5620Orientation.signs 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031) = box5620_15_gram49_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031 box5620_15_gram49_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984181308396329692868294428380628291429198414230 box5620_15_gram49_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841813083963296 box5620_15_gram49_run16_eq (box5620_15_gram49_run24_eq)))

def box5620_15_gram49 : Tree 12 := .close 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031
private theorem box5620_15_gram49_checked : box5620_15_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram49_run (by decide +kernel)

def box5620_15_gram45 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 1 9 (59783816569271) box5620_15_gram46 box5620_15_gram49
private theorem box5620_15_gram45_checked : box5620_15_gram45.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram45_run box5620_15_gram45_left_eq box5620_15_gram45_right_eq box5620_15_gram46_checked box5620_15_gram49_checked

def box5620_15_gram39 : Tree 12 := .split 11 0x321080312130321021303210429021303296a1939063 7 9 (-175982141581470) box5620_15_gram40 box5620_15_gram45
private theorem box5620_15_gram39_checked : box5620_15_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram39_run box5620_15_gram39_left_eq box5620_15_gram39_right_eq box5620_15_gram40_checked box5620_15_gram45_checked

def box5620_15_gram37 : Tree 12 := .split 3 0x403181944391 3 9 (-150257105227325) box5620_15_gram38 box5620_15_gram39
private theorem box5620_15_gram37_checked : box5620_15_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram37_run box5620_15_gram37_left_eq box5620_15_gram37_right_eq box5620_15_gram38_checked box5620_15_gram39_checked

def box5620_15_gram19 : Tree 12 := .split 1 0xa397 1 9 (49814668364048) box5620_15_gram20 box5620_15_gram37
theorem box5620_15_gram19_checked : box5620_15_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram19_run box5620_15_gram19_left_eq box5620_15_gram19_right_eq box5620_15_gram20_checked box5620_15_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

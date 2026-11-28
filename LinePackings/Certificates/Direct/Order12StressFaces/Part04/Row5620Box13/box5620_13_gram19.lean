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
private def box5620_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram7_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_13_gram19_run0 : Option (Grid 12) := box5620_13_gram19_run0Rows.map Grid.ofRows
private theorem box5620_13_gram19_run0_eq : (box5620_13_gram7_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_13_gram19_run0 := by decide +kernel

private theorem box5620_13_gram19_run : box5620_13_gram7_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_13_gram19_run0 :=
  box5620_13_gram19_run0_eq

private def box5620_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram19_run0 0 0 1 9 (47988577691840) false).map Grid.toRows)
private def box5620_13_gram19_left : Option (Grid 12) := box5620_13_gram19_leftRows.map Grid.ofRows
private theorem box5620_13_gram19_left_eq : splitChild? row5620Orientation.signs box5620_13_gram19_run0 0 0 1 9 (47988577691840) false = box5620_13_gram19_left := by decide +kernel

private def box5620_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram19_run0 0 0 1 9 (47988577691840) true).map Grid.toRows)
private def box5620_13_gram19_right : Option (Grid 12) := box5620_13_gram19_rightRows.map Grid.ofRows
private theorem box5620_13_gram19_right_eq : splitChild? row5620Orientation.signs box5620_13_gram19_run0 0 0 1 9 (47988577691840) true = box5620_13_gram19_right := by decide +kernel

private def box5620_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram19_left.bind (run row5620Orientation.signs 2 0xa1949261))).map Grid.toRows)
private def box5620_13_gram20_run0 : Option (Grid 12) := box5620_13_gram20_run0Rows.map Grid.ofRows
private theorem box5620_13_gram20_run0_eq : (box5620_13_gram19_left.bind (run row5620Orientation.signs 2 0xa1949261)) = box5620_13_gram20_run0 := by decide +kernel

private theorem box5620_13_gram20_run : box5620_13_gram19_left.bind (run row5620Orientation.signs 2 0xa1949261) = box5620_13_gram20_run0 :=
  box5620_13_gram20_run0_eq

private def box5620_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram20_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram20_left : Option (Grid 12) := box5620_13_gram20_leftRows.map Grid.ofRows
private theorem box5620_13_gram20_left_eq : splitChild? row5620Orientation.signs box5620_13_gram20_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram20_left := by decide +kernel

private def box5620_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram20_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram20_right : Option (Grid 12) := box5620_13_gram20_rightRows.map Grid.ofRows
private theorem box5620_13_gram20_right_eq : splitChild? row5620Orientation.signs box5620_13_gram20_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram20_right := by decide +kernel

private def box5620_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram20_left.bind (run row5620Orientation.signs 8 0x90636032926132613210716321907693a19390639031))).map Grid.toRows)
private def box5620_13_gram21_run0 : Option (Grid 12) := box5620_13_gram21_run0Rows.map Grid.ofRows
private theorem box5620_13_gram21_run0_eq : (box5620_13_gram20_left.bind (run row5620Orientation.signs 8 0x90636032926132613210716321907693a19390639031)) = box5620_13_gram21_run0 := by decide +kernel

private def box5620_13_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram21_run0.bind (run row5620Orientation.signs 3 0x906360329261))).map Grid.toRows)
private def box5620_13_gram21_run8 : Option (Grid 12) := box5620_13_gram21_run8Rows.map Grid.ofRows
private theorem box5620_13_gram21_run8_eq : (box5620_13_gram21_run0.bind (run row5620Orientation.signs 3 0x906360329261)) = box5620_13_gram21_run8 := by decide +kernel

private theorem box5620_13_gram21_run : box5620_13_gram20_left.bind (run row5620Orientation.signs 11 0x90636032926132613210716321907693a19390639031) = box5620_13_gram21_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x90636032926132613210716321907693a19390639031 box5620_13_gram21_run0_eq (box5620_13_gram21_run8_eq)

private def box5620_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram21_run8 0 0 7 9 (-174970418260590) false).map Grid.toRows)
private def box5620_13_gram21_left : Option (Grid 12) := box5620_13_gram21_leftRows.map Grid.ofRows
private theorem box5620_13_gram21_left_eq : splitChild? row5620Orientation.signs box5620_13_gram21_run8 0 0 7 9 (-174970418260590) false = box5620_13_gram21_left := by decide +kernel

private def box5620_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram21_run8 0 0 7 9 (-174970418260590) true).map Grid.toRows)
private def box5620_13_gram21_right : Option (Grid 12) := box5620_13_gram21_rightRows.map Grid.ofRows
private theorem box5620_13_gram21_right_eq : splitChild? row5620Orientation.signs box5620_13_gram21_run8 0 0 7 9 (-174970418260590) true = box5620_13_gram21_right := by decide +kernel

private def box5620_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram21_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a693906360329261326121903210a397769392612190))).map Grid.toRows)
private def box5620_13_gram22_run0 : Option (Grid 12) := box5620_13_gram22_run0Rows.map Grid.ofRows
private theorem box5620_13_gram22_run0_eq : (box5620_13_gram21_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a693906360329261326121903210a397769392612190)) = box5620_13_gram22_run0 := by decide +kernel

private def box5620_13_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram22_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a69390636032))).map Grid.toRows)
private def box5620_13_gram22_run8 : Option (Grid 12) := box5620_13_gram22_run8Rows.map Grid.ofRows
private theorem box5620_13_gram22_run8_eq : (box5620_13_gram22_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a69390636032)) = box5620_13_gram22_run8 := by decide +kernel

private def box5620_13_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram22_run8.bind (run row5620Orientation.signs 8 0x3210a29595a2a1322190a29390636032926121903210a063))).map Grid.toRows)
private def box5620_13_gram22_run16 : Option (Grid 12) := box5620_13_gram22_run16Rows.map Grid.ofRows
private theorem box5620_13_gram22_run16_eq : (box5620_13_gram22_run8.bind (run row5620Orientation.signs 8 0x3210a29595a2a1322190a29390636032926121903210a063)) = box5620_13_gram22_run16 := by decide +kernel

private def box5620_13_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram22_run16.bind (run row5620Orientation.signs 4 0x3210a29595a2a132))).map Grid.toRows)
private def box5620_13_gram22_run24 : Option (Grid 12) := box5620_13_gram22_run24Rows.map Grid.ofRows
private theorem box5620_13_gram22_run24_eq : (box5620_13_gram22_run16.bind (run row5620Orientation.signs 4 0x3210a29595a2a132)) = box5620_13_gram22_run24 := by decide +kernel

private theorem box5620_13_gram22_run : box5620_13_gram21_left.bind (run row5620Orientation.signs 28 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a693906360329261326121903210a397769392612190) = box5620_13_gram22_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a693906360329261326121903210a397769392612190 box5620_13_gram22_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a69390636032 box5620_13_gram22_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x3210a29595a2a1322190a29390636032926121903210a063 box5620_13_gram22_run16_eq (box5620_13_gram22_run24_eq)))

private def box5620_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram22_run24 0 0 1 9 (37835434897084) false).map Grid.toRows)
private def box5620_13_gram22_left : Option (Grid 12) := box5620_13_gram22_leftRows.map Grid.ofRows
private theorem box5620_13_gram22_left_eq : splitChild? row5620Orientation.signs box5620_13_gram22_run24 0 0 1 9 (37835434897084) false = box5620_13_gram22_left := by decide +kernel

private def box5620_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram22_run24 0 0 1 9 (37835434897084) true).map Grid.toRows)
private def box5620_13_gram22_right : Option (Grid 12) := box5620_13_gram22_rightRows.map Grid.ofRows
private theorem box5620_13_gram22_right_eq : splitChild? row5620Orientation.signs box5620_13_gram22_run24 0 0 1 9 (37835434897084) true = box5620_13_gram22_right := by decide +kernel

private def box5620_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram22_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a1945062926190312190))).map Grid.toRows)
private def box5620_13_gram23_run0 : Option (Grid 12) := box5620_13_gram23_run0Rows.map Grid.ofRows
private theorem box5620_13_gram23_run0_eq : (box5620_13_gram22_left.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a1326032952121905120321051a9a1945062926190312190)) = box5620_13_gram23_run0 := by decide +kernel

private def box5620_13_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram23_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a132603295212190))).map Grid.toRows)
private def box5620_13_gram23_run8 : Option (Grid 12) := box5620_13_gram23_run8Rows.map Grid.ofRows
private theorem box5620_13_gram23_run8_eq : (box5620_13_gram23_run0.bind (run row5620Orientation.signs 8 0x92a5a2919521512051a95062a132603295212190)) = box5620_13_gram23_run8 := by decide +kernel

private def box5620_13_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram23_run8.bind (run row5620Orientation.signs 2 0x92a5a291))).map Grid.toRows)
private def box5620_13_gram23_run16 : Option (Grid 12) := box5620_13_gram23_run16Rows.map Grid.ofRows
private theorem box5620_13_gram23_run16_eq : (box5620_13_gram23_run8.bind (run row5620Orientation.signs 2 0x92a5a291)) = box5620_13_gram23_run16 := by decide +kernel

private theorem box5620_13_gram23_run : box5620_13_gram22_left.bind (run row5620Orientation.signs 18 0x92a5a2919521512051a95062a1326032952121905120321051a9a1945062926190312190) = box5620_13_gram23_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x92a5a2919521512051a95062a1326032952121905120321051a9a1945062926190312190 box5620_13_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x92a5a2919521512051a95062a132603295212190 box5620_13_gram23_run8_eq (box5620_13_gram23_run16_eq))

def box5620_13_gram23 : Tree 12 := .close 18 0x92a5a2919521512051a95062a1326032952121905120321051a9a1945062926190312190
private theorem box5620_13_gram23_checked : box5620_13_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram23_run (by decide +kernel)

private def box5620_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram22_right.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261219051a9a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_13_gram24_run0 : Option (Grid 12) := box5620_13_gram24_run0Rows.map Grid.ofRows
private theorem box5620_13_gram24_run0_eq : (box5620_13_gram22_right.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261219051a9a295a19395a2a29192619031)) = box5620_13_gram24_run0 := by decide +kernel

private def box5620_13_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram24_run0.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261))).map Grid.toRows)
private def box5620_13_gram24_run8 : Option (Grid 12) := box5620_13_gram24_run8Rows.map Grid.ofRows
private theorem box5620_13_gram24_run8_eq : (box5620_13_gram24_run0.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261)) = box5620_13_gram24_run8 := by decide +kernel

private def box5620_13_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram24_run8.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a29192613261952121905120))).map Grid.toRows)
private def box5620_13_gram24_run16 : Option (Grid 12) := box5620_13_gram24_run16Rows.map Grid.ofRows
private theorem box5620_13_gram24_run16_eq : (box5620_13_gram24_run8.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a29192613261952121905120)) = box5620_13_gram24_run16 := by decide +kernel

private def box5620_13_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram24_run16.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a2))).map Grid.toRows)
private def box5620_13_gram24_run24 : Option (Grid 12) := box5620_13_gram24_run24Rows.map Grid.ofRows
private theorem box5620_13_gram24_run24_eq : (box5620_13_gram24_run16.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a2)) = box5620_13_gram24_run24 := by decide +kernel

private def box5620_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram24_run24.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a2919261))).map Grid.toRows)
private def box5620_13_gram24_run32 : Option (Grid 12) := box5620_13_gram24_run32Rows.map Grid.ofRows
private theorem box5620_13_gram24_run32_eq : (box5620_13_gram24_run24.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a2919261)) = box5620_13_gram24_run32 := by decide +kernel

private def box5620_13_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram24_run32.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a5))).map Grid.toRows)
private def box5620_13_gram24_run40 : Option (Grid 12) := box5620_13_gram24_run40Rows.map Grid.ofRows
private theorem box5620_13_gram24_run40_eq : (box5620_13_gram24_run32.bind (run row5620Orientation.signs 8 0x91a5a173716351635362a1526152a2919521652121905120321051a992a5)) = box5620_13_gram24_run40 := by decide +kernel

private def box5620_13_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram24_run40.bind (run row5620Orientation.signs 7 0x91a5a173716351635362a1526152))).map Grid.toRows)
private def box5620_13_gram24_run48 : Option (Grid 12) := box5620_13_gram24_run48Rows.map Grid.ofRows
private theorem box5620_13_gram24_run48_eq : (box5620_13_gram24_run40.bind (run row5620Orientation.signs 7 0x91a5a173716351635362a1526152)) = box5620_13_gram24_run48 := by decide +kernel

private theorem box5620_13_gram24_run : box5620_13_gram22_right.bind (run row5620Orientation.signs 55 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261219051a9a295a19395a2a29192619031) = box5620_13_gram24_run48 :=
  run_from_eq row5620Orientation.signs 8 47 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261219051a9a295a19395a2a29192619031 box5620_13_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 39 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261 box5620_13_gram24_run8_eq (run_from_eq row5620Orientation.signs 8 31 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a29192613261952121905120 box5620_13_gram24_run16_eq (run_from_eq row5620Orientation.signs 8 23 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a2 box5620_13_gram24_run24_eq (run_from_eq row5620Orientation.signs 8 15 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a2919261 box5620_13_gram24_run32_eq (run_from_eq row5620Orientation.signs 8 7 0x91a5a173716351635362a1526152a2919521652121905120321051a992a5 box5620_13_gram24_run40_eq (box5620_13_gram24_run48_eq))))))

def box5620_13_gram24 : Tree 12 := .close 55 0x91a5a173716351635362a1526152a2919521652121905120321051a992a590a56592a0925062a1526032a29192619521502121905120321051a9a29595a250626032a291926132619521219051203210a29595a250626032a29192613261219051a9a295a19395a2a29192619031
private theorem box5620_13_gram24_checked : box5620_13_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram24_run (by decide +kernel)

def box5620_13_gram22 : Tree 12 := .split 28 0x3210a29595a2a1322190a29390636032926121903210a0639063603221903210a176a693906360329261326121903210a397769392612190 1 9 (37835434897084) box5620_13_gram23 box5620_13_gram24
private theorem box5620_13_gram22_checked : box5620_13_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram22_run box5620_13_gram22_left_eq box5620_13_gram22_right_eq box5620_13_gram23_checked box5620_13_gram24_checked

private def box5620_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram21_right.bind (run row5620Orientation.signs 8 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a2937163906395a26032926132612190a697a3977693))).map Grid.toRows)
private def box5620_13_gram25_run0 : Option (Grid 12) := box5620_13_gram25_run0Rows.map Grid.ofRows
private theorem box5620_13_gram25_run0_eq : (box5620_13_gram21_right.bind (run row5620Orientation.signs 8 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a2937163906395a26032926132612190a697a3977693)) = box5620_13_gram25_run0 := by decide +kernel

private def box5620_13_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram25_run0.bind (run row5620Orientation.signs 8 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a29371639063))).map Grid.toRows)
private def box5620_13_gram25_run8 : Option (Grid 12) := box5620_13_gram25_run8Rows.map Grid.ofRows
private theorem box5620_13_gram25_run8_eq : (box5620_13_gram25_run0.bind (run row5620Orientation.signs 8 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a29371639063)) = box5620_13_gram25_run8 := by decide +kernel

private def box5620_13_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram25_run8.bind (run row5620Orientation.signs 8 0x9063a1326032a291926121903210a295906395a2a132))).map Grid.toRows)
private def box5620_13_gram25_run16 : Option (Grid 12) := box5620_13_gram25_run16Rows.map Grid.ofRows
private theorem box5620_13_gram25_run16_eq : (box5620_13_gram25_run8.bind (run row5620Orientation.signs 8 0x9063a1326032a291926121903210a295906395a2a132)) = box5620_13_gram25_run16 := by decide +kernel

private def box5620_13_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram25_run16.bind (run row5620Orientation.signs 3 0x9063a1326032))).map Grid.toRows)
private def box5620_13_gram25_run24 : Option (Grid 12) := box5620_13_gram25_run24Rows.map Grid.ofRows
private theorem box5620_13_gram25_run24_eq : (box5620_13_gram25_run16.bind (run row5620Orientation.signs 3 0x9063a1326032)) = box5620_13_gram25_run24 := by decide +kernel

private theorem box5620_13_gram25_run : box5620_13_gram21_right.bind (run row5620Orientation.signs 27 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a2937163906395a26032926132612190a697a3977693) = box5620_13_gram25_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a2937163906395a26032926132612190a697a3977693 box5620_13_gram25_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a29371639063 box5620_13_gram25_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x9063a1326032a291926121903210a295906395a2a132 box5620_13_gram25_run16_eq (box5620_13_gram25_run24_eq)))

private def box5620_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram25_run24 0 0 1 9 (37835434897084) false).map Grid.toRows)
private def box5620_13_gram25_left : Option (Grid 12) := box5620_13_gram25_leftRows.map Grid.ofRows
private theorem box5620_13_gram25_left_eq : splitChild? row5620Orientation.signs box5620_13_gram25_run24 0 0 1 9 (37835434897084) false = box5620_13_gram25_left := by decide +kernel

private def box5620_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram25_run24 0 0 1 9 (37835434897084) true).map Grid.toRows)
private def box5620_13_gram25_right : Option (Grid 12) := box5620_13_gram25_rightRows.map Grid.ofRows
private theorem box5620_13_gram25_right_eq : splitChild? row5620Orientation.signs box5620_13_gram25_run24 0 0 1 9 (37835434897084) true = box5620_13_gram25_right := by decide +kernel

private def box5620_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram25_left.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190312190))).map Grid.toRows)
private def box5620_13_gram26_run0 : Option (Grid 12) := box5620_13_gram26_run0Rows.map Grid.ofRows
private theorem box5620_13_gram26_run0_eq : (box5620_13_gram25_left.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190312190)) = box5620_13_gram26_run0 := by decide +kernel

private def box5620_13_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram26_run0.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062))).map Grid.toRows)
private def box5620_13_gram26_run8 : Option (Grid 12) := box5620_13_gram26_run8Rows.map Grid.ofRows
private theorem box5620_13_gram26_run8_eq : (box5620_13_gram26_run0.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062)) = box5620_13_gram26_run8 := by decide +kernel

private def box5620_13_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram26_run8.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a2919261326190414031))).map Grid.toRows)
private def box5620_13_gram26_run16 : Option (Grid 12) := box5620_13_gram26_run16Rows.map Grid.ofRows
private theorem box5620_13_gram26_run16_eq : (box5620_13_gram26_run8.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a2919261326190414031)) = box5620_13_gram26_run16 := by decide +kernel

private def box5620_13_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram26_run16.bind (run row5620Orientation.signs 7 0x92a5a291926195212190512051a9))).map Grid.toRows)
private def box5620_13_gram26_run24 : Option (Grid 12) := box5620_13_gram26_run24Rows.map Grid.ofRows
private theorem box5620_13_gram26_run24_eq : (box5620_13_gram26_run16.bind (run row5620Orientation.signs 7 0x92a5a291926195212190512051a9)) = box5620_13_gram26_run24 := by decide +kernel

private theorem box5620_13_gram26_run : box5620_13_gram25_left.bind (run row5620Orientation.signs 31 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190312190) = box5620_13_gram26_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190312190 box5620_13_gram26_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062 box5620_13_gram26_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x92a5a291926195212190512051a95062a1326032a2919261326190414031 box5620_13_gram26_run16_eq (box5620_13_gram26_run24_eq)))

def box5620_13_gram26 : Tree 12 := .close 31 0x92a5a291926195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190312190
private theorem box5620_13_gram26_checked : box5620_13_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram26_run (by decide +kernel)

private def box5620_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram25_right.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032926132613210219051a9a19392619031))).map Grid.toRows)
private def box5620_13_gram27_run0 : Option (Grid 12) := box5620_13_gram27_run0Rows.map Grid.ofRows
private theorem box5620_13_gram27_run0_eq : (box5620_13_gram25_right.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032926132613210219051a9a19392619031)) = box5620_13_gram27_run0 := by decide +kernel

private def box5620_13_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram27_run0.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032))).map Grid.toRows)
private def box5620_13_gram27_run8 : Option (Grid 12) := box5620_13_gram27_run8Rows.map Grid.ofRows
private theorem box5620_13_gram27_run8_eq : (box5620_13_gram27_run0.bind (run row5620Orientation.signs 8 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032)) = box5620_13_gram27_run8 := by decide +kernel

private def box5620_13_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram27_run8.bind (run row5620Orientation.signs 6 0x21a992a5a29595a2a152a291))).map Grid.toRows)
private def box5620_13_gram27_run16 : Option (Grid 12) := box5620_13_gram27_run16Rows.map Grid.ofRows
private theorem box5620_13_gram27_run16_eq : (box5620_13_gram27_run8.bind (run row5620Orientation.signs 6 0x21a992a5a29595a2a152a291)) = box5620_13_gram27_run16 := by decide +kernel

private theorem box5620_13_gram27_run : box5620_13_gram25_right.bind (run row5620Orientation.signs 22 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032926132613210219051a9a19392619031) = box5620_13_gram27_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032926132613210219051a9a19392619031 box5620_13_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032 box5620_13_gram27_run8_eq (box5620_13_gram27_run16_eq))

def box5620_13_gram27 : Tree 12 := .close 22 0x21a992a5a29595a2a152a291952151a9a29595212190512050626032926132613210219051a9a19392619031
private theorem box5620_13_gram27_checked : box5620_13_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram27_run (by decide +kernel)

def box5620_13_gram25 : Tree 12 := .split 27 0x9063a1326032a291926121903210a295906395a2a132603221903210a176a295a2937163906395a26032926132612190a697a3977693 1 9 (37835434897084) box5620_13_gram26 box5620_13_gram27
private theorem box5620_13_gram25_checked : box5620_13_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram25_run box5620_13_gram25_left_eq box5620_13_gram25_right_eq box5620_13_gram26_checked box5620_13_gram27_checked

def box5620_13_gram21 : Tree 12 := .split 11 0x90636032926132613210716321907693a19390639031 7 9 (-174970418260590) box5620_13_gram22 box5620_13_gram25
private theorem box5620_13_gram21_checked : box5620_13_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram21_run box5620_13_gram21_left_eq box5620_13_gram21_right_eq box5620_13_gram22_checked box5620_13_gram25_checked

private def box5620_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram20_right.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a292612130a3973296a293a193))).map Grid.toRows)
private def box5620_13_gram28_run0 : Option (Grid 12) := box5620_13_gram28_run0Rows.map Grid.ofRows
private theorem box5620_13_gram28_run0_eq : (box5620_13_gram20_right.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a292612130a3973296a293a193)) = box5620_13_gram28_run0 := by decide +kernel

private def box5620_13_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram28_run0.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295))).map Grid.toRows)
private def box5620_13_gram28_run8 : Option (Grid 12) := box5620_13_gram28_run8Rows.map Grid.ofRows
private theorem box5620_13_gram28_run8_eq : (box5620_13_gram28_run0.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295)) = box5620_13_gram28_run8 := by decide +kernel

private def box5620_13_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram28_run8.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a26592))).map Grid.toRows)
private def box5620_13_gram28_run16 : Option (Grid 12) := box5620_13_gram28_run16Rows.map Grid.ofRows
private theorem box5620_13_gram28_run16_eq : (box5620_13_gram28_run8.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a26592)) = box5620_13_gram28_run16 := by decide +kernel

private def box5620_13_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram28_run16.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a1326032926195212130))).map Grid.toRows)
private def box5620_13_gram28_run24 : Option (Grid 12) := box5620_13_gram28_run24Rows.map Grid.ofRows
private theorem box5620_13_gram28_run24_eq : (box5620_13_gram28_run16.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a1326032926195212130)) = box5620_13_gram28_run24 := by decide +kernel

private def box5620_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram28_run24.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295))).map Grid.toRows)
private def box5620_13_gram28_run32 : Option (Grid 12) := box5620_13_gram28_run32Rows.map Grid.ofRows
private theorem box5620_13_gram28_run32_eq : (box5620_13_gram28_run24.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295)) = box5620_13_gram28_run32 := by decide +kernel

private def box5620_13_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram28_run32.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a1326032))).map Grid.toRows)
private def box5620_13_gram28_run40 : Option (Grid 12) := box5620_13_gram28_run40Rows.map Grid.ofRows
private theorem box5620_13_gram28_run40_eq : (box5620_13_gram28_run32.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a1326032)) = box5620_13_gram28_run40 := by decide +kernel

private def box5620_13_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram28_run40.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a292619521213051203210))).map Grid.toRows)
private def box5620_13_gram28_run48 : Option (Grid 12) := box5620_13_gram28_run48Rows.map Grid.ofRows
private theorem box5620_13_gram28_run48_eq : (box5620_13_gram28_run40.bind (run row5620Orientation.signs 8 0x9372321072a992a5a295a293729395a292619521213051203210)) = box5620_13_gram28_run48 := by decide +kernel

private def box5620_13_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram28_run48.bind (run row5620Orientation.signs 5 0x9372321072a992a5a295))).map Grid.toRows)
private def box5620_13_gram28_run56 : Option (Grid 12) := box5620_13_gram28_run56Rows.map Grid.ofRows
private theorem box5620_13_gram28_run56_eq : (box5620_13_gram28_run48.bind (run row5620Orientation.signs 5 0x9372321072a992a5a295)) = box5620_13_gram28_run56 := by decide +kernel

private theorem box5620_13_gram28_run : box5620_13_gram20_right.bind (run row5620Orientation.signs 61 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a292612130a3973296a293a193) = box5620_13_gram28_run56 :=
  run_from_eq row5620Orientation.signs 8 53 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a292612130a3973296a293a193 box5620_13_gram28_run0_eq (run_from_eq row5620Orientation.signs 8 45 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295 box5620_13_gram28_run8_eq (run_from_eq row5620Orientation.signs 8 37 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a26592 box5620_13_gram28_run16_eq (run_from_eq row5620Orientation.signs 8 29 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a1326032926195212130 box5620_13_gram28_run24_eq (run_from_eq row5620Orientation.signs 8 21 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a295 box5620_13_gram28_run32_eq (run_from_eq row5620Orientation.signs 8 13 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a1326032 box5620_13_gram28_run40_eq (run_from_eq row5620Orientation.signs 8 5 0x9372321072a992a5a295a293729395a292619521213051203210 box5620_13_gram28_run48_eq (box5620_13_gram28_run56_eq)))))))

def box5620_13_gram28 : Tree 12 := .close 61 0x9372321072a992a5a295a293729395a29261952121305120321051a93296a295a29395a25062a13260329261952121305120321051a93296a29595a265925062a13260329261952121305120321051a93296a295a29395a265925062a13260329261213032103296a295a29395a292612130a3973296a293a193
private theorem box5620_13_gram28_checked : box5620_13_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram28_run (by decide +kernel)

def box5620_13_gram20 : Tree 12 := .split 2 0xa1949261 3 9 (-149621422520732) box5620_13_gram21 box5620_13_gram28
private theorem box5620_13_gram20_checked : box5620_13_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram20_run box5620_13_gram20_left_eq box5620_13_gram20_right_eq box5620_13_gram21_checked box5620_13_gram28_checked

private def box5620_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_13_gram29_run0 : Option (Grid 12) := box5620_13_gram29_run0Rows.map Grid.ofRows
private theorem box5620_13_gram29_run0_eq : (box5620_13_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_13_gram29_run0 := by decide +kernel

private theorem box5620_13_gram29_run : box5620_13_gram19_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_13_gram29_run0 :=
  box5620_13_gram29_run0_eq

private def box5620_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram29_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram29_left : Option (Grid 12) := box5620_13_gram29_leftRows.map Grid.ofRows
private theorem box5620_13_gram29_left_eq : splitChild? row5620Orientation.signs box5620_13_gram29_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram29_left := by decide +kernel

private def box5620_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram29_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram29_right : Option (Grid 12) := box5620_13_gram29_rightRows.map Grid.ofRows
private theorem box5620_13_gram29_right_eq : splitChild? row5620Orientation.signs box5620_13_gram29_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram29_right := by decide +kernel

private def box5620_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram29_left.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693a1937193609390639843439140919031))).map Grid.toRows)
private def box5620_13_gram30_run0 : Option (Grid 12) := box5620_13_gram30_run0Rows.map Grid.ofRows
private theorem box5620_13_gram30_run0_eq : (box5620_13_gram29_left.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693a1937193609390639843439140919031)) = box5620_13_gram30_run0 := by decide +kernel

private def box5620_13_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram30_run0.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693))).map Grid.toRows)
private def box5620_13_gram30_run8 : Option (Grid 12) := box5620_13_gram30_run8Rows.map Grid.ofRows
private theorem box5620_13_gram30_run8_eq : (box5620_13_gram30_run0.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693)) = box5620_13_gram30_run8 := by decide +kernel

private def box5620_13_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram30_run8.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a176829442834083617371638243804380625062829142914091))).map Grid.toRows)
private def box5620_13_gram30_run16 : Option (Grid 12) := box5620_13_gram30_run16Rows.map Grid.ofRows
private theorem box5620_13_gram30_run16_eq : (box5620_13_gram30_run8.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a176829442834083617371638243804380625062829142914091)) = box5620_13_gram30_run16 := by decide +kernel

private def box5620_13_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram30_run16.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a1768294428340836173))).map Grid.toRows)
private def box5620_13_gram30_run24 : Option (Grid 12) := box5620_13_gram30_run24Rows.map Grid.ofRows
private theorem box5620_13_gram30_run24_eq : (box5620_13_gram30_run16.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a1768294428340836173)) = box5620_13_gram30_run24 := by decide +kernel

private def box5620_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram30_run24.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841))).map Grid.toRows)
private def box5620_13_gram30_run32 : Option (Grid 12) := box5620_13_gram30_run32Rows.map Grid.ofRows
private theorem box5620_13_gram30_run32_eq : (box5620_13_gram30_run24.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841)) = box5620_13_gram30_run32 := by decide +kernel

private def box5620_13_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram30_run32.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a2919281984195213240813021303210839632969286))).map Grid.toRows)
private def box5620_13_gram30_run40 : Option (Grid 12) := box5620_13_gram30_run40Rows.map Grid.ofRows
private theorem box5620_13_gram30_run40_eq : (box5620_13_gram30_run32.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a2919281984195213240813021303210839632969286)) = box5620_13_gram30_run40 := by decide +kernel

private def box5620_13_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram30_run40.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a29192819841))).map Grid.toRows)
private def box5620_13_gram30_run48 : Option (Grid 12) := box5620_13_gram30_run48Rows.map Grid.ofRows
private theorem box5620_13_gram30_run48_eq : (box5620_13_gram30_run40.bind (run row5620Orientation.signs 8 0x72a99286a295729395a2a29192819841)) = box5620_13_gram30_run48 := by decide +kernel

private theorem box5620_13_gram30_run : box5620_13_gram29_left.bind (run row5620Orientation.signs 56 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693a1937193609390639843439140919031) = box5620_13_gram30_run48 :=
  run_from_eq row5620Orientation.signs 8 48 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693a1937193609390639843439140919031 box5620_13_gram30_run0_eq (run_from_eq row5620Orientation.signs 8 40 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693 box5620_13_gram30_run8_eq (run_from_eq row5620Orientation.signs 8 32 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a176829442834083617371638243804380625062829142914091 box5620_13_gram30_run16_eq (run_from_eq row5620Orientation.signs 8 24 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a1768294428340836173 box5620_13_gram30_run24_eq (run_from_eq row5620Orientation.signs 8 16 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841 box5620_13_gram30_run32_eq (run_from_eq row5620Orientation.signs 8 8 0x72a99286a295729395a2a2919281984195213240813021303210839632969286 box5620_13_gram30_run40_eq (box5620_13_gram30_run48_eq))))))

def box5620_13_gram30 : Tree 12 := .close 56 0x72a99286a295729395a2a291928198419521324081302130321083963296928681942194428340838062826132619841324081305120a17682944283408361737163824380438062506282914291409132614290219051a983968194a6937693a1937193609390639843439140919031
private theorem box5620_13_gram30_checked : box5620_13_gram30.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram30_run (by decide +kernel)

private def box5620_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram29_right.bind (run row5620Orientation.signs 8 0x803132108162506260328291213032102130321021303210429021303296a1939063))).map Grid.toRows)
private def box5620_13_gram31_run0 : Option (Grid 12) := box5620_13_gram31_run0Rows.map Grid.ofRows
private theorem box5620_13_gram31_run0_eq : (box5620_13_gram29_right.bind (run row5620Orientation.signs 8 0x803132108162506260328291213032102130321021303210429021303296a1939063)) = box5620_13_gram31_run0 := by decide +kernel

private def box5620_13_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram31_run0.bind (run row5620Orientation.signs 8 0x803132108162506260328291213032102130))).map Grid.toRows)
private def box5620_13_gram31_run8 : Option (Grid 12) := box5620_13_gram31_run8Rows.map Grid.ofRows
private theorem box5620_13_gram31_run8_eq : (box5620_13_gram31_run0.bind (run row5620Orientation.signs 8 0x803132108162506260328291213032102130)) = box5620_13_gram31_run8 := by decide +kernel

private def box5620_13_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram31_run8.bind (run row5620Orientation.signs 1 0x8031))).map Grid.toRows)
private def box5620_13_gram31_run16 : Option (Grid 12) := box5620_13_gram31_run16Rows.map Grid.ofRows
private theorem box5620_13_gram31_run16_eq : (box5620_13_gram31_run8.bind (run row5620Orientation.signs 1 0x8031)) = box5620_13_gram31_run16 := by decide +kernel

private theorem box5620_13_gram31_run : box5620_13_gram29_right.bind (run row5620Orientation.signs 17 0x803132108162506260328291213032102130321021303210429021303296a1939063) = box5620_13_gram31_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x803132108162506260328291213032102130321021303210429021303296a1939063 box5620_13_gram31_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x803132108162506260328291213032102130 box5620_13_gram31_run8_eq (box5620_13_gram31_run16_eq))

private def box5620_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram31_run16 0 0 7 9 (-174970418260590) false).map Grid.toRows)
private def box5620_13_gram31_left : Option (Grid 12) := box5620_13_gram31_leftRows.map Grid.ofRows
private theorem box5620_13_gram31_left_eq : splitChild? row5620Orientation.signs box5620_13_gram31_run16 0 0 7 9 (-174970418260590) false = box5620_13_gram31_left := by decide +kernel

private def box5620_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram31_run16 0 0 7 9 (-174970418260590) true).map Grid.toRows)
private def box5620_13_gram31_right : Option (Grid 12) := box5620_13_gram31_rightRows.map Grid.ofRows
private theorem box5620_13_gram31_right_eq : splitChild? row5620Orientation.signs box5620_13_gram31_run16 0 0 7 9 (-174970418260590) true = box5620_13_gram31_right := by decide +kernel

private def box5620_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram31_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_13_gram32_run0 : Option (Grid 12) := box5620_13_gram32_run0Rows.map Grid.ofRows
private theorem box5620_13_gram32_run0_eq : (box5620_13_gram31_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_13_gram32_run0 := by decide +kernel

private theorem box5620_13_gram32_run : box5620_13_gram31_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_13_gram32_run0 :=
  box5620_13_gram32_run0_eq

private def box5620_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram32_run0 0 0 1 9 (58141720486596) false).map Grid.toRows)
private def box5620_13_gram32_left : Option (Grid 12) := box5620_13_gram32_leftRows.map Grid.ofRows
private theorem box5620_13_gram32_left_eq : splitChild? row5620Orientation.signs box5620_13_gram32_run0 0 0 1 9 (58141720486596) false = box5620_13_gram32_left := by decide +kernel

private def box5620_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram32_run0 0 0 1 9 (58141720486596) true).map Grid.toRows)
private def box5620_13_gram32_right : Option (Grid 12) := box5620_13_gram32_rightRows.map Grid.ofRows
private theorem box5620_13_gram32_right_eq : splitChild? row5620Orientation.signs box5620_13_gram32_run0 0 0 1 9 (58141720486596) true = box5620_13_gram32_right := by decide +kernel

private theorem box5620_13_gram33_run : box5620_13_gram32_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram32_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram32_left

private def box5620_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram32_left 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram33_left : Option (Grid 12) := box5620_13_gram33_leftRows.map Grid.ofRows
private theorem box5620_13_gram33_left_eq : splitChild? row5620Orientation.signs box5620_13_gram32_left 0 0 3 9 (-139731661968258) false = box5620_13_gram33_left := by decide +kernel

private def box5620_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram32_left 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram33_right : Option (Grid 12) := box5620_13_gram33_rightRows.map Grid.ofRows
private theorem box5620_13_gram33_right_eq : splitChild? row5620Orientation.signs box5620_13_gram32_left 0 0 3 9 (-139731661968258) true = box5620_13_gram33_right := by decide +kernel

private def box5620_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram33_left.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194a493a293a19390639843439140919031))).map Grid.toRows)
private def box5620_13_gram34_run0 : Option (Grid 12) := box5620_13_gram34_run0Rows.map Grid.ofRows
private theorem box5620_13_gram34_run0_eq : (box5620_13_gram33_left.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194a493a293a19390639843439140919031)) = box5620_13_gram34_run0 := by decide +kernel

private def box5620_13_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram34_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194))).map Grid.toRows)
private def box5620_13_gram34_run8 : Option (Grid 12) := box5620_13_gram34_run8Rows.map Grid.ofRows
private theorem box5620_13_gram34_run8_eq : (box5620_13_gram34_run0.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194)) = box5620_13_gram34_run8 := by decide +kernel

private def box5620_13_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram34_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291))).map Grid.toRows)
private def box5620_13_gram34_run16 : Option (Grid 12) := box5620_13_gram34_run16Rows.map Grid.ofRows
private theorem box5620_13_gram34_run16_eq : (box5620_13_gram34_run8.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291)) = box5620_13_gram34_run16 := by decide +kernel

private def box5620_13_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram34_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294))).map Grid.toRows)
private def box5620_13_gram34_run24 : Option (Grid 12) := box5620_13_gram34_run24Rows.map Grid.ofRows
private theorem box5620_13_gram34_run24_eq : (box5620_13_gram34_run16.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294)) = box5620_13_gram34_run24 := by decide +kernel

private def box5620_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram34_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582))).map Grid.toRows)
private def box5620_13_gram34_run32 : Option (Grid 12) := box5620_13_gram34_run32Rows.map Grid.ofRows
private theorem box5620_13_gram34_run32_eq : (box5620_13_gram34_run24.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582)) = box5620_13_gram34_run32 := by decide +kernel

private def box5620_13_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram34_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9))).map Grid.toRows)
private def box5620_13_gram34_run40 : Option (Grid 12) := box5620_13_gram34_run40Rows.map Grid.ofRows
private theorem box5620_13_gram34_run40_eq : (box5620_13_gram34_run32.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9)) = box5620_13_gram34_run40 := by decide +kernel

private def box5620_13_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram34_run40.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032))).map Grid.toRows)
private def box5620_13_gram34_run48 : Option (Grid 12) := box5620_13_gram34_run48Rows.map Grid.ofRows
private theorem box5620_13_gram34_run48_eq : (box5620_13_gram34_run40.bind (run row5620Orientation.signs 8 0x90a5a083a8435043a4925492a092536280625062a83254326032)) = box5620_13_gram34_run48 := by decide +kernel

private def box5620_13_gram34_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram34_run48.bind (run row5620Orientation.signs 5 0x90a5a083a8435043a492))).map Grid.toRows)
private def box5620_13_gram34_run56 : Option (Grid 12) := box5620_13_gram34_run56Rows.map Grid.ofRows
private theorem box5620_13_gram34_run56_eq : (box5620_13_gram34_run48.bind (run row5620Orientation.signs 5 0x90a5a083a8435043a492)) = box5620_13_gram34_run56 := by decide +kernel

private theorem box5620_13_gram34_run : box5620_13_gram33_left.bind (run row5620Orientation.signs 61 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194a493a293a19390639843439140919031) = box5620_13_gram34_run56 :=
  run_from_eq row5620Orientation.signs 8 53 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194a493a293a19390639843439140919031 box5620_13_gram34_run0_eq (run_from_eq row5620Orientation.signs 8 45 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194 box5620_13_gram34_run8_eq (run_from_eq row5620Orientation.signs 8 37 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291 box5620_13_gram34_run16_eq (run_from_eq row5620Orientation.signs 8 29 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294 box5620_13_gram34_run24_eq (run_from_eq row5620Orientation.signs 8 21 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582 box5620_13_gram34_run32_eq (run_from_eq row5620Orientation.signs 8 13 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9 box5620_13_gram34_run40_eq (run_from_eq row5620Orientation.signs 8 5 0x90a5a083a8435043a4925492a092536280625062a83254326032 box5620_13_gram34_run48_eq (box5620_13_gram34_run56_eq)))))))

def box5620_13_gram34 : Tree 12 := .close 61 0x90a5a083a8435043a4925492a092536280625062a8325432603242919521652154212130532053a951a9839632969286a295a894829495a26582856298419521813051203210a2958294a293428340838243804395a280628291429140914290219051a9a39783968194a493a293a19390639843439140919031
private theorem box5620_13_gram34_checked : box5620_13_gram34.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram34_run (by decide +kernel)

private def box5620_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram33_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a9a1322130a3973296a293))).map Grid.toRows)
private def box5620_13_gram35_run0 : Option (Grid 12) := box5620_13_gram35_run0Rows.map Grid.ofRows
private theorem box5620_13_gram35_run0_eq : (box5620_13_gram33_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a9a1322130a3973296a293)) = box5620_13_gram35_run0 := by decide +kernel

private def box5620_13_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram35_run0.bind (run row5620Orientation.signs 5 0x329692a5a29395212130))).map Grid.toRows)
private def box5620_13_gram35_run8 : Option (Grid 12) := box5620_13_gram35_run8Rows.map Grid.ofRows
private theorem box5620_13_gram35_run8_eq : (box5620_13_gram35_run0.bind (run row5620Orientation.signs 5 0x329692a5a29395212130)) = box5620_13_gram35_run8 := by decide +kernel

private theorem box5620_13_gram35_run : box5620_13_gram33_right.bind (run row5620Orientation.signs 13 0x329692a5a293952121305120321051a9a1322130a3973296a293) = box5620_13_gram35_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x329692a5a293952121305120321051a9a1322130a3973296a293 box5620_13_gram35_run0_eq (box5620_13_gram35_run8_eq)

def box5620_13_gram35 : Tree 12 := .close 13 0x329692a5a293952121305120321051a9a1322130a3973296a293
private theorem box5620_13_gram35_checked : box5620_13_gram35.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram35_run (by decide +kernel)

def box5620_13_gram33 : Tree 12 := .split 0 0x0 3 9 (-139731661968258) box5620_13_gram34 box5620_13_gram35
private theorem box5620_13_gram33_checked : box5620_13_gram33.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram33_run box5620_13_gram33_left_eq box5620_13_gram33_right_eq box5620_13_gram34_checked box5620_13_gram35_checked

private def box5620_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram32_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram36_run0 : Option (Grid 12) := box5620_13_gram36_run0Rows.map Grid.ofRows
private theorem box5620_13_gram36_run0_eq : (box5620_13_gram32_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031)) = box5620_13_gram36_run0 := by decide +kernel

private def box5620_13_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram36_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194))).map Grid.toRows)
private def box5620_13_gram36_run8 : Option (Grid 12) := box5620_13_gram36_run8Rows.map Grid.ofRows
private theorem box5620_13_gram36_run8_eq : (box5620_13_gram36_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194)) = box5620_13_gram36_run8 := by decide +kernel

private def box5620_13_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram36_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062))).map Grid.toRows)
private def box5620_13_gram36_run16 : Option (Grid 12) := box5620_13_gram36_run16Rows.map Grid.ofRows
private theorem box5620_13_gram36_run16_eq : (box5620_13_gram36_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062)) = box5620_13_gram36_run16 := by decide +kernel

private def box5620_13_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram36_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130))).map Grid.toRows)
private def box5620_13_gram36_run24 : Option (Grid 12) := box5620_13_gram36_run24Rows.map Grid.ofRows
private theorem box5620_13_gram36_run24_eq : (box5620_13_gram36_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130)) = box5620_13_gram36_run24 := by decide +kernel

private def box5620_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram36_run24.bind (run row5620Orientation.signs 2 0x32969284))).map Grid.toRows)
private def box5620_13_gram36_run32 : Option (Grid 12) := box5620_13_gram36_run32Rows.map Grid.ofRows
private theorem box5620_13_gram36_run32_eq : (box5620_13_gram36_run24.bind (run row5620Orientation.signs 2 0x32969284)) = box5620_13_gram36_run32 := by decide +kernel

private theorem box5620_13_gram36_run : box5620_13_gram32_right.bind (run row5620Orientation.signs 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031) = box5620_13_gram36_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031 box5620_13_gram36_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194 box5620_13_gram36_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x329692843284428342919841982143218130213083963296928682948194219442838062 box5620_13_gram36_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3296928432844283429198419821432181302130 box5620_13_gram36_run24_eq (box5620_13_gram36_run32_eq))))

def box5620_13_gram36 : Tree 12 := .close 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031
private theorem box5620_13_gram36_checked : box5620_13_gram36.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram36_run (by decide +kernel)

def box5620_13_gram32 : Tree 12 := .split 1 0xa397 1 9 (58141720486596) box5620_13_gram33 box5620_13_gram36
private theorem box5620_13_gram32_checked : box5620_13_gram32.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram31_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram32_run box5620_13_gram32_left_eq box5620_13_gram32_right_eq box5620_13_gram33_checked box5620_13_gram36_checked

private def box5620_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram31_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397))).map Grid.toRows)
private def box5620_13_gram37_run0 : Option (Grid 12) := box5620_13_gram37_run0Rows.map Grid.ofRows
private theorem box5620_13_gram37_run0_eq : (box5620_13_gram31_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397)) = box5620_13_gram37_run0 := by decide +kernel

private theorem box5620_13_gram37_run : box5620_13_gram31_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397) = box5620_13_gram37_run0 :=
  box5620_13_gram37_run0_eq

private def box5620_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram37_run0 0 0 1 9 (58141720486596) false).map Grid.toRows)
private def box5620_13_gram37_left : Option (Grid 12) := box5620_13_gram37_leftRows.map Grid.ofRows
private theorem box5620_13_gram37_left_eq : splitChild? row5620Orientation.signs box5620_13_gram37_run0 0 0 1 9 (58141720486596) false = box5620_13_gram37_left := by decide +kernel

private def box5620_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram37_run0 0 0 1 9 (58141720486596) true).map Grid.toRows)
private def box5620_13_gram37_right : Option (Grid 12) := box5620_13_gram37_rightRows.map Grid.ofRows
private theorem box5620_13_gram37_right_eq : splitChild? row5620Orientation.signs box5620_13_gram37_run0 0 0 1 9 (58141720486596) true = box5620_13_gram37_right := by decide +kernel

private def box5620_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram37_left.bind (run row5620Orientation.signs 2 0x80628291))).map Grid.toRows)
private def box5620_13_gram38_run0 : Option (Grid 12) := box5620_13_gram38_run0Rows.map Grid.ofRows
private theorem box5620_13_gram38_run0_eq : (box5620_13_gram37_left.bind (run row5620Orientation.signs 2 0x80628291)) = box5620_13_gram38_run0 := by decide +kernel

private theorem box5620_13_gram38_run : box5620_13_gram37_left.bind (run row5620Orientation.signs 2 0x80628291) = box5620_13_gram38_run0 :=
  box5620_13_gram38_run0_eq

private def box5620_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram38_run0 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram38_left : Option (Grid 12) := box5620_13_gram38_leftRows.map Grid.ofRows
private theorem box5620_13_gram38_left_eq : splitChild? row5620Orientation.signs box5620_13_gram38_run0 0 0 3 9 (-139731661968258) false = box5620_13_gram38_left := by decide +kernel

private def box5620_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram38_run0 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram38_right : Option (Grid 12) := box5620_13_gram38_rightRows.map Grid.ofRows
private theorem box5620_13_gram38_right_eq : splitChild? row5620Orientation.signs box5620_13_gram38_run0 0 0 3 9 (-139731661968258) true = box5620_13_gram38_right := by decide +kernel

private def box5620_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram38_left.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693a293a193906398438043439140919031))).map Grid.toRows)
private def box5620_13_gram39_run0 : Option (Grid 12) := box5620_13_gram39_run0Rows.map Grid.ofRows
private theorem box5620_13_gram39_run0_eq : (box5620_13_gram38_left.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693a293a193906398438043439140919031)) = box5620_13_gram39_run0 := by decide +kernel

private def box5620_13_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram39_run0.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693))).map Grid.toRows)
private def box5620_13_gram39_run8 : Option (Grid 12) := box5620_13_gram39_run8Rows.map Grid.ofRows
private theorem box5620_13_gram39_run8_eq : (box5620_13_gram39_run0.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693)) = box5620_13_gram39_run8 := by decide +kernel

private def box5620_13_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram39_run8.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a280628291429140919841))).map Grid.toRows)
private def box5620_13_gram39_run16 : Option (Grid 12) := box5620_13_gram39_run16Rows.map Grid.ofRows
private theorem box5620_13_gram39_run16_eq : (box5620_13_gram39_run8.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a280628291429140919841)) = box5620_13_gram39_run16 := by decide +kernel

private def box5620_13_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram39_run16.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a6934283))).map Grid.toRows)
private def box5620_13_gram39_run24 : Option (Grid 12) := box5620_13_gram39_run24Rows.map Grid.ofRows
private theorem box5620_13_gram39_run24_eq : (box5620_13_gram39_run16.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a6934283)) = box5620_13_gram39_run24 := by decide +kernel

private def box5620_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram39_run24.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a063504354925062603298419521542181305320))).map Grid.toRows)
private def box5620_13_gram39_run32 : Option (Grid 12) := box5620_13_gram39_run32Rows.map Grid.ofRows
private theorem box5620_13_gram39_run32_eq : (box5620_13_gram39_run24.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a063504354925062603298419521542181305320)) = box5620_13_gram39_run32 := by decide +kernel

private def box5620_13_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram39_run32.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043))).map Grid.toRows)
private def box5620_13_gram39_run40 : Option (Grid 12) := box5620_13_gram39_run40Rows.map Grid.ofRows
private theorem box5620_13_gram39_run40_eq : (box5620_13_gram39_run32.bind (run row5620Orientation.signs 8 0x92a5a293952151a0213051a932969286a0635043)) = box5620_13_gram39_run40 := by decide +kernel

private def box5620_13_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram39_run40.bind (run row5620Orientation.signs 2 0x92a5a293))).map Grid.toRows)
private def box5620_13_gram39_run48 : Option (Grid 12) := box5620_13_gram39_run48Rows.map Grid.ofRows
private theorem box5620_13_gram39_run48_eq : (box5620_13_gram39_run40.bind (run row5620Orientation.signs 2 0x92a5a293)) = box5620_13_gram39_run48 := by decide +kernel

private theorem box5620_13_gram39_run : box5620_13_gram38_left.bind (run row5620Orientation.signs 50 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693a293a193906398438043439140919031) = box5620_13_gram39_run48 :=
  run_from_eq row5620Orientation.signs 8 42 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693a293a193906398438043439140919031 box5620_13_gram39_run0_eq (run_from_eq row5620Orientation.signs 8 34 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693 box5620_13_gram39_run8_eq (run_from_eq row5620Orientation.signs 8 26 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a280628291429140919841 box5620_13_gram39_run16_eq (run_from_eq row5620Orientation.signs 8 18 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a6934283 box5620_13_gram39_run24_eq (run_from_eq row5620Orientation.signs 8 10 0x92a5a293952151a0213051a932969286a063504354925062603298419521542181305320 box5620_13_gram39_run32_eq (run_from_eq row5620Orientation.signs 8 2 0x92a5a293952151a0213051a932969286a0635043 box5620_13_gram39_run40_eq (box5620_13_gram39_run48_eq))))))

def box5620_13_gram39 : Tree 12 := .close 50 0x92a5a293952151a0213051a932969286a0635043549250626032984195215421813053205120321053a98396a1768194a69342837163804395a28062829142914091984142902190813051a9a397839681947693a293a193906398438043439140919031
private theorem box5620_13_gram39_checked : box5620_13_gram39.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram38_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram39_run (by decide +kernel)

private def box5620_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram38_right.bind (run row5620Orientation.signs 8 0x329692a5a29395215120321051a95062a13260322130a3973296))).map Grid.toRows)
private def box5620_13_gram40_run0 : Option (Grid 12) := box5620_13_gram40_run0Rows.map Grid.ofRows
private theorem box5620_13_gram40_run0_eq : (box5620_13_gram38_right.bind (run row5620Orientation.signs 8 0x329692a5a29395215120321051a95062a13260322130a3973296)) = box5620_13_gram40_run0 := by decide +kernel

private def box5620_13_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram40_run0.bind (run row5620Orientation.signs 5 0x329692a5a29395215120))).map Grid.toRows)
private def box5620_13_gram40_run8 : Option (Grid 12) := box5620_13_gram40_run8Rows.map Grid.ofRows
private theorem box5620_13_gram40_run8_eq : (box5620_13_gram40_run0.bind (run row5620Orientation.signs 5 0x329692a5a29395215120)) = box5620_13_gram40_run8 := by decide +kernel

private theorem box5620_13_gram40_run : box5620_13_gram38_right.bind (run row5620Orientation.signs 13 0x329692a5a29395215120321051a95062a13260322130a3973296) = box5620_13_gram40_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x329692a5a29395215120321051a95062a13260322130a3973296 box5620_13_gram40_run0_eq (box5620_13_gram40_run8_eq)

def box5620_13_gram40 : Tree 12 := .close 13 0x329692a5a29395215120321051a95062a13260322130a3973296
private theorem box5620_13_gram40_checked : box5620_13_gram40.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram40_run (by decide +kernel)

def box5620_13_gram38 : Tree 12 := .split 2 0x80628291 3 9 (-139731661968258) box5620_13_gram39 box5620_13_gram40
private theorem box5620_13_gram38_checked : box5620_13_gram38.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram38_run box5620_13_gram38_left_eq box5620_13_gram38_right_eq box5620_13_gram39_checked box5620_13_gram40_checked

private def box5620_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram37_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram41_run0 : Option (Grid 12) := box5620_13_gram41_run0Rows.map Grid.ofRows
private theorem box5620_13_gram41_run0_eq : (box5620_13_gram37_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031)) = box5620_13_gram41_run0 := by decide +kernel

private def box5620_13_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram41_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194))).map Grid.toRows)
private def box5620_13_gram41_run8 : Option (Grid 12) := box5620_13_gram41_run8Rows.map Grid.ofRows
private theorem box5620_13_gram41_run8_eq : (box5620_13_gram41_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194)) = box5620_13_gram41_run8 := by decide +kernel

private def box5620_13_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram41_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062))).map Grid.toRows)
private def box5620_13_gram41_run16 : Option (Grid 12) := box5620_13_gram41_run16Rows.map Grid.ofRows
private theorem box5620_13_gram41_run16_eq : (box5620_13_gram41_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062)) = box5620_13_gram41_run16 := by decide +kernel

private def box5620_13_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram41_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130))).map Grid.toRows)
private def box5620_13_gram41_run24 : Option (Grid 12) := box5620_13_gram41_run24Rows.map Grid.ofRows
private theorem box5620_13_gram41_run24_eq : (box5620_13_gram41_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130)) = box5620_13_gram41_run24 := by decide +kernel

private def box5620_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram41_run24.bind (run row5620Orientation.signs 2 0x32969284))).map Grid.toRows)
private def box5620_13_gram41_run32 : Option (Grid 12) := box5620_13_gram41_run32Rows.map Grid.ofRows
private theorem box5620_13_gram41_run32_eq : (box5620_13_gram41_run24.bind (run row5620Orientation.signs 2 0x32969284)) = box5620_13_gram41_run32 := by decide +kernel

private theorem box5620_13_gram41_run : box5620_13_gram37_right.bind (run row5620Orientation.signs 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031) = box5620_13_gram41_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031 box5620_13_gram41_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194 box5620_13_gram41_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x329692843284428342919841982143218130213083963296928682948194219442838062 box5620_13_gram41_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3296928432844283429198419821432181302130 box5620_13_gram41_run24_eq (box5620_13_gram41_run32_eq))))

def box5620_13_gram41 : Tree 12 := .close 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031
private theorem box5620_13_gram41_checked : box5620_13_gram41.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram41_run (by decide +kernel)

def box5620_13_gram37 : Tree 12 := .split 4 0xa29595a2a293a397 1 9 (58141720486596) box5620_13_gram38 box5620_13_gram41
private theorem box5620_13_gram37_checked : box5620_13_gram37.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram37_run box5620_13_gram37_left_eq box5620_13_gram37_right_eq box5620_13_gram38_checked box5620_13_gram41_checked

def box5620_13_gram31 : Tree 12 := .split 17 0x803132108162506260328291213032102130321021303210429021303296a1939063 7 9 (-174970418260590) box5620_13_gram32 box5620_13_gram37
private theorem box5620_13_gram31_checked : box5620_13_gram31.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram31_run box5620_13_gram31_left_eq box5620_13_gram31_right_eq box5620_13_gram32_checked box5620_13_gram37_checked

def box5620_13_gram29 : Tree 12 := .split 3 0x403181944391 3 9 (-149621422520732) box5620_13_gram30 box5620_13_gram31
private theorem box5620_13_gram29_checked : box5620_13_gram29.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram29_run box5620_13_gram29_left_eq box5620_13_gram29_right_eq box5620_13_gram30_checked box5620_13_gram31_checked

def box5620_13_gram19 : Tree 12 := .split 1 0xa397 1 9 (47988577691840) box5620_13_gram20 box5620_13_gram29
theorem box5620_13_gram19_checked : box5620_13_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram19_run box5620_13_gram19_left_eq box5620_13_gram19_right_eq box5620_13_gram20_checked box5620_13_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

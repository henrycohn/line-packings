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
private def box5620_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram46_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_13_gram47_run0 : Option (Grid 12) := box5620_13_gram47_run0Rows.map Grid.ofRows
private theorem box5620_13_gram47_run0_eq : (box5620_13_gram46_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_13_gram47_run0 := by decide +kernel

private theorem box5620_13_gram47_run : box5620_13_gram46_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_13_gram47_run0 :=
  box5620_13_gram47_run0_eq

private def box5620_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram47_run0 0 0 1 9 (47988577691840) false).map Grid.toRows)
private def box5620_13_gram47_left : Option (Grid 12) := box5620_13_gram47_leftRows.map Grid.ofRows
private theorem box5620_13_gram47_left_eq : splitChild? row5620Orientation.signs box5620_13_gram47_run0 0 0 1 9 (47988577691840) false = box5620_13_gram47_left := by decide +kernel

private def box5620_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram47_run0 0 0 1 9 (47988577691840) true).map Grid.toRows)
private def box5620_13_gram47_right : Option (Grid 12) := box5620_13_gram47_rightRows.map Grid.ofRows
private theorem box5620_13_gram47_right_eq : splitChild? row5620Orientation.signs box5620_13_gram47_run0 0 0 1 9 (47988577691840) true = box5620_13_gram47_right := by decide +kernel

private def box5620_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram47_left.bind (run row5620Orientation.signs 3 0xa29595a29261))).map Grid.toRows)
private def box5620_13_gram48_run0 : Option (Grid 12) := box5620_13_gram48_run0Rows.map Grid.ofRows
private theorem box5620_13_gram48_run0_eq : (box5620_13_gram47_left.bind (run row5620Orientation.signs 3 0xa29595a29261)) = box5620_13_gram48_run0 := by decide +kernel

private theorem box5620_13_gram48_run : box5620_13_gram47_left.bind (run row5620Orientation.signs 3 0xa29595a29261) = box5620_13_gram48_run0 :=
  box5620_13_gram48_run0_eq

private def box5620_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram48_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram48_left : Option (Grid 12) := box5620_13_gram48_leftRows.map Grid.ofRows
private theorem box5620_13_gram48_left_eq : splitChild? row5620Orientation.signs box5620_13_gram48_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram48_left := by decide +kernel

private def box5620_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram48_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram48_right : Option (Grid 12) := box5620_13_gram48_rightRows.map Grid.ofRows
private theorem box5620_13_gram48_right_eq : splitChild? row5620Orientation.signs box5620_13_gram48_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram48_right := by decide +kernel

private def box5620_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram48_left.bind (run row5620Orientation.signs 6 0xa17371634031769343919031))).map Grid.toRows)
private def box5620_13_gram49_run0 : Option (Grid 12) := box5620_13_gram49_run0Rows.map Grid.ofRows
private theorem box5620_13_gram49_run0_eq : (box5620_13_gram48_left.bind (run row5620Orientation.signs 6 0xa17371634031769343919031)) = box5620_13_gram49_run0 := by decide +kernel

private theorem box5620_13_gram49_run : box5620_13_gram48_left.bind (run row5620Orientation.signs 6 0xa17371634031769343919031) = box5620_13_gram49_run0 :=
  box5620_13_gram49_run0_eq

private def box5620_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram49_run0 0 0 7 9 (-152310706543935) false).map Grid.toRows)
private def box5620_13_gram49_left : Option (Grid 12) := box5620_13_gram49_leftRows.map Grid.ofRows
private theorem box5620_13_gram49_left_eq : splitChild? row5620Orientation.signs box5620_13_gram49_run0 0 0 7 9 (-152310706543935) false = box5620_13_gram49_left := by decide +kernel

private def box5620_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram49_run0 0 0 7 9 (-152310706543935) true).map Grid.toRows)
private def box5620_13_gram49_right : Option (Grid 12) := box5620_13_gram49_rightRows.map Grid.ofRows
private theorem box5620_13_gram49_right_eq : splitChild? row5620Orientation.signs box5620_13_gram49_run0 0 0 7 9 (-152310706543935) true = box5620_13_gram49_right := by decide +kernel

private def box5620_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram49_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190a176926132612190a697a39776939063))).map Grid.toRows)
private def box5620_13_gram50_run0 : Option (Grid 12) := box5620_13_gram50_run0Rows.map Grid.ofRows
private theorem box5620_13_gram50_run0_eq : (box5620_13_gram49_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190a176926132612190a697a39776939063)) = box5620_13_gram50_run0 := by decide +kernel

private def box5620_13_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram50_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190))).map Grid.toRows)
private def box5620_13_gram50_run8 : Option (Grid 12) := box5620_13_gram50_run8Rows.map Grid.ofRows
private theorem box5620_13_gram50_run8_eq : (box5620_13_gram50_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190)) = box5620_13_gram50_run8 := by decide +kernel

private def box5620_13_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram50_run8.bind (run row5620Orientation.signs 6 0x3210a29595a2a2912190a295))).map Grid.toRows)
private def box5620_13_gram50_run16 : Option (Grid 12) := box5620_13_gram50_run16Rows.map Grid.ofRows
private theorem box5620_13_gram50_run16_eq : (box5620_13_gram50_run8.bind (run row5620Orientation.signs 6 0x3210a29595a2a2912190a295)) = box5620_13_gram50_run16 := by decide +kernel

private theorem box5620_13_gram50_run : box5620_13_gram49_left.bind (run row5620Orientation.signs 22 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190a176926132612190a697a39776939063) = box5620_13_gram50_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190a176926132612190a697a39776939063 box5620_13_gram50_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190 box5620_13_gram50_run8_eq (box5620_13_gram50_run16_eq))

private def box5620_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram50_run16 0 0 1 9 (37835434897084) false).map Grid.toRows)
private def box5620_13_gram50_left : Option (Grid 12) := box5620_13_gram50_leftRows.map Grid.ofRows
private theorem box5620_13_gram50_left_eq : splitChild? row5620Orientation.signs box5620_13_gram50_run16 0 0 1 9 (37835434897084) false = box5620_13_gram50_left := by decide +kernel

private def box5620_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram50_run16 0 0 1 9 (37835434897084) true).map Grid.toRows)
private def box5620_13_gram50_right : Option (Grid 12) := box5620_13_gram50_rightRows.map Grid.ofRows
private theorem box5620_13_gram50_right_eq : splitChild? row5620Orientation.signs box5620_13_gram50_run16 0 0 1 9 (37835434897084) true = box5620_13_gram50_right := by decide +kernel

private def box5620_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram50_left.bind (run row5620Orientation.signs 8 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190412190))).map Grid.toRows)
private def box5620_13_gram51_run0 : Option (Grid 12) := box5620_13_gram51_run0Rows.map Grid.ofRows
private theorem box5620_13_gram51_run0_eq : (box5620_13_gram50_left.bind (run row5620Orientation.signs 8 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190412190)) = box5620_13_gram51_run0 := by decide +kernel

private def box5620_13_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram51_run0.bind (run row5620Orientation.signs 8 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062))).map Grid.toRows)
private def box5620_13_gram51_run8 : Option (Grid 12) := box5620_13_gram51_run8Rows.map Grid.ofRows
private theorem box5620_13_gram51_run8_eq : (box5620_13_gram51_run0.bind (run row5620Orientation.signs 8 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062)) = box5620_13_gram51_run8 := by decide +kernel

private def box5620_13_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram51_run8.bind (run row5620Orientation.signs 8 0x92a5a29195212190512051a95062a1326032a2919261326190414031))).map Grid.toRows)
private def box5620_13_gram51_run16 : Option (Grid 12) := box5620_13_gram51_run16Rows.map Grid.ofRows
private theorem box5620_13_gram51_run16_eq : (box5620_13_gram51_run8.bind (run row5620Orientation.signs 8 0x92a5a29195212190512051a95062a1326032a2919261326190414031)) = box5620_13_gram51_run16 := by decide +kernel

private def box5620_13_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram51_run16.bind (run row5620Orientation.signs 6 0x92a5a29195212190512051a9))).map Grid.toRows)
private def box5620_13_gram51_run24 : Option (Grid 12) := box5620_13_gram51_run24Rows.map Grid.ofRows
private theorem box5620_13_gram51_run24_eq : (box5620_13_gram51_run16.bind (run row5620Orientation.signs 6 0x92a5a29195212190512051a9)) = box5620_13_gram51_run24 := by decide +kernel

private theorem box5620_13_gram51_run : box5620_13_gram50_left.bind (run row5620Orientation.signs 30 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190412190) = box5620_13_gram51_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190412190 box5620_13_gram51_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062 box5620_13_gram51_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x92a5a29195212190512051a95062a1326032a2919261326190414031 box5620_13_gram51_run16_eq (box5620_13_gram51_run24_eq)))

def box5620_13_gram51 : Tree 12 := .close 30 0x92a5a29195212190512051a95062a1326032a2919261326190414031952121905120321051a9a29595a25062a13260324391a2919261326190412190
private theorem box5620_13_gram51_checked : box5620_13_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram51_run (by decide +kernel)

private def box5620_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram50_right.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031))).map Grid.toRows)
private def box5620_13_gram52_run0 : Option (Grid 12) := box5620_13_gram52_run0Rows.map Grid.ofRows
private theorem box5620_13_gram52_run0_eq : (box5620_13_gram50_right.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031)) = box5620_13_gram52_run0 := by decide +kernel

private def box5620_13_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram52_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261))).map Grid.toRows)
private def box5620_13_gram52_run8 : Option (Grid 12) := box5620_13_gram52_run8Rows.map Grid.ofRows
private theorem box5620_13_gram52_run8_eq : (box5620_13_gram52_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261)) = box5620_13_gram52_run8 := by decide +kernel

private def box5620_13_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram52_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062603292613261952121905120))).map Grid.toRows)
private def box5620_13_gram52_run16 : Option (Grid 12) := box5620_13_gram52_run16Rows.map Grid.ofRows
private theorem box5620_13_gram52_run16_eq : (box5620_13_gram52_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062603292613261952121905120)) = box5620_13_gram52_run16 := by decide +kernel

private def box5620_13_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram52_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a295))).map Grid.toRows)
private def box5620_13_gram52_run24 : Option (Grid 12) := box5620_13_gram52_run24Rows.map Grid.ofRows
private theorem box5620_13_gram52_run24_eq : (box5620_13_gram52_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a291952121905120321051a9a295)) = box5620_13_gram52_run24 := by decide +kernel

private def box5620_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram52_run24.bind (run row5620Orientation.signs 4 0x72a992a5a2957293))).map Grid.toRows)
private def box5620_13_gram52_run32 : Option (Grid 12) := box5620_13_gram52_run32Rows.map Grid.ofRows
private theorem box5620_13_gram52_run32_eq : (box5620_13_gram52_run24.bind (run row5620Orientation.signs 4 0x72a992a5a2957293)) = box5620_13_gram52_run32 := by decide +kernel

private theorem box5620_13_gram52_run : box5620_13_gram50_right.bind (run row5620Orientation.signs 36 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031) = box5620_13_gram52_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031 box5620_13_gram52_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261 box5620_13_gram52_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x72a992a5a295729395a2a291952121905120321051a9a29595a25062603292613261952121905120 box5620_13_gram52_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x72a992a5a295729395a2a291952121905120321051a9a295 box5620_13_gram52_run24_eq (box5620_13_gram52_run32_eq))))

def box5620_13_gram52 : Tree 12 := .close 36 0x72a992a5a295729395a2a291952121905120321051a9a29595a250626032926132619521219051203210a29595a250626032a29192613261219032109261219051a9a19392619031
private theorem box5620_13_gram52_checked : box5620_13_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram52_run (by decide +kernel)

def box5620_13_gram50 : Tree 12 := .split 22 0x3210a29595a2a2912190a295906395a2a1326032a291926132102190a176926132612190a697a39776939063 1 9 (37835434897084) box5620_13_gram51 box5620_13_gram52
private theorem box5620_13_gram50_checked : box5620_13_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram50_run box5620_13_gram50_left_eq box5620_13_gram50_right_eq box5620_13_gram51_checked box5620_13_gram52_checked

private def box5620_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram49_right.bind (run row5620Orientation.signs 8 0xa132a295906395a26032a2913210a29595a2a132a29132612190a1323210a173716392612190a39776939063))).map Grid.toRows)
private def box5620_13_gram53_run0 : Option (Grid 12) := box5620_13_gram53_run0Rows.map Grid.ofRows
private theorem box5620_13_gram53_run0_eq : (box5620_13_gram49_right.bind (run row5620Orientation.signs 8 0xa132a295906395a26032a2913210a29595a2a132a29132612190a1323210a173716392612190a39776939063)) = box5620_13_gram53_run0 := by decide +kernel

private def box5620_13_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram53_run0.bind (run row5620Orientation.signs 8 0xa132a295906395a26032a2913210a29595a2a132a29132612190a132))).map Grid.toRows)
private def box5620_13_gram53_run8 : Option (Grid 12) := box5620_13_gram53_run8Rows.map Grid.ofRows
private theorem box5620_13_gram53_run8_eq : (box5620_13_gram53_run0.bind (run row5620Orientation.signs 8 0xa132a295906395a26032a2913210a29595a2a132a29132612190a132)) = box5620_13_gram53_run8 := by decide +kernel

private def box5620_13_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram53_run8.bind (run row5620Orientation.signs 6 0xa132a295906395a26032a291))).map Grid.toRows)
private def box5620_13_gram53_run16 : Option (Grid 12) := box5620_13_gram53_run16Rows.map Grid.ofRows
private theorem box5620_13_gram53_run16_eq : (box5620_13_gram53_run8.bind (run row5620Orientation.signs 6 0xa132a295906395a26032a291)) = box5620_13_gram53_run16 := by decide +kernel

private theorem box5620_13_gram53_run : box5620_13_gram49_right.bind (run row5620Orientation.signs 22 0xa132a295906395a26032a2913210a29595a2a132a29132612190a1323210a173716392612190a39776939063) = box5620_13_gram53_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0xa132a295906395a26032a2913210a29595a2a132a29132612190a1323210a173716392612190a39776939063 box5620_13_gram53_run0_eq (run_from_eq row5620Orientation.signs 8 6 0xa132a295906395a26032a2913210a29595a2a132a29132612190a132 box5620_13_gram53_run8_eq (box5620_13_gram53_run16_eq))

private def box5620_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram53_run16 0 0 1 9 (37835434897084) false).map Grid.toRows)
private def box5620_13_gram53_left : Option (Grid 12) := box5620_13_gram53_leftRows.map Grid.ofRows
private theorem box5620_13_gram53_left_eq : splitChild? row5620Orientation.signs box5620_13_gram53_run16 0 0 1 9 (37835434897084) false = box5620_13_gram53_left := by decide +kernel

private def box5620_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram53_run16 0 0 1 9 (37835434897084) true).map Grid.toRows)
private def box5620_13_gram53_right : Option (Grid 12) := box5620_13_gram53_rightRows.map Grid.ofRows
private theorem box5620_13_gram53_right_eq : splitChild? row5620Orientation.signs box5620_13_gram53_run16 0 0 1 9 (37835434897084) true = box5620_13_gram53_right := by decide +kernel

private def box5620_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram53_left.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210a29595a2a1324391a291926190412190))).map Grid.toRows)
private def box5620_13_gram54_run0 : Option (Grid 12) := box5620_13_gram54_run0Rows.map Grid.ofRows
private theorem box5620_13_gram54_run0_eq : (box5620_13_gram53_left.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210a29595a2a1324391a291926190412190)) = box5620_13_gram54_run0 := by decide +kernel

private def box5620_13_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram54_run0.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210))).map Grid.toRows)
private def box5620_13_gram54_run8 : Option (Grid 12) := box5620_13_gram54_run8Rows.map Grid.ofRows
private theorem box5620_13_gram54_run8_eq : (box5620_13_gram54_run0.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210)) = box5620_13_gram54_run8 := by decide +kernel

private def box5620_13_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram54_run8.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a132))).map Grid.toRows)
private def box5620_13_gram54_run16 : Option (Grid 12) := box5620_13_gram54_run16Rows.map Grid.ofRows
private theorem box5620_13_gram54_run16_eq : (box5620_13_gram54_run8.bind (run row5620Orientation.signs 8 0x92a5a291926195212190512051a95062a132)) = box5620_13_gram54_run16 := by decide +kernel

private def box5620_13_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram54_run16.bind (run row5620Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box5620_13_gram54_run24 : Option (Grid 12) := box5620_13_gram54_run24Rows.map Grid.ofRows
private theorem box5620_13_gram54_run24_eq : (box5620_13_gram54_run16.bind (run row5620Orientation.signs 1 0x92a5)) = box5620_13_gram54_run24 := by decide +kernel

private theorem box5620_13_gram54_run : box5620_13_gram53_left.bind (run row5620Orientation.signs 25 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210a29595a2a1324391a291926190412190) = box5620_13_gram54_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210a29595a2a1324391a291926190412190 box5620_13_gram54_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210 box5620_13_gram54_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x92a5a291926195212190512051a95062a132 box5620_13_gram54_run16_eq (box5620_13_gram54_run24_eq)))

def box5620_13_gram54 : Tree 12 := .close 25 0x92a5a291926195212190512051a95062a1326032a291926132619041403121903210a29595a2a1324391a291926190412190
private theorem box5620_13_gram54_checked : box5620_13_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram54_run (by decide +kernel)

private def box5620_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram53_right.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261219051a9a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_13_gram55_run0 : Option (Grid 12) := box5620_13_gram55_run0Rows.map Grid.ofRows
private theorem box5620_13_gram55_run0_eq : (box5620_13_gram53_right.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261219051a9a295a19395a2a29192619031)) = box5620_13_gram55_run0 := by decide +kernel

private def box5620_13_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram55_run0.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261))).map Grid.toRows)
private def box5620_13_gram55_run8 : Option (Grid 12) := box5620_13_gram55_run8Rows.map Grid.ofRows
private theorem box5620_13_gram55_run8_eq : (box5620_13_gram55_run0.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261)) = box5620_13_gram55_run8 := by decide +kernel

private def box5620_13_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram55_run8.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a295))).map Grid.toRows)
private def box5620_13_gram55_run16 : Option (Grid 12) := box5620_13_gram55_run16Rows.map Grid.ofRows
private theorem box5620_13_gram55_run16_eq : (box5620_13_gram55_run8.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a295)) = box5620_13_gram55_run16 := by decide +kernel

private def box5620_13_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram55_run16.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a265925062))).map Grid.toRows)
private def box5620_13_gram55_run24 : Option (Grid 12) := box5620_13_gram55_run24Rows.map Grid.ofRows
private theorem box5620_13_gram55_run24_eq : (box5620_13_gram55_run16.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a265925062)) = box5620_13_gram55_run24 := by decide +kernel

private def box5620_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram55_run24.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a29572935062))).map Grid.toRows)
private def box5620_13_gram55_run32 : Option (Grid 12) := box5620_13_gram55_run32Rows.map Grid.ofRows
private theorem box5620_13_gram55_run32_eq : (box5620_13_gram55_run24.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a29572935062)) = box5620_13_gram55_run32 := by decide +kernel

private def box5620_13_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram55_run32.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521))).map Grid.toRows)
private def box5620_13_gram55_run40 : Option (Grid 12) := box5620_13_gram55_run40Rows.map Grid.ofRows
private theorem box5620_13_gram55_run40_eq : (box5620_13_gram55_run32.bind (run row5620Orientation.signs 8 0x92a595212130512051a9a297329772a5a295729350626032a29192619521)) = box5620_13_gram55_run40 := by decide +kernel

private def box5620_13_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram55_run40.bind (run row5620Orientation.signs 7 0x92a595212130512051a9a2973297))).map Grid.toRows)
private def box5620_13_gram55_run48 : Option (Grid 12) := box5620_13_gram55_run48Rows.map Grid.ofRows
private theorem box5620_13_gram55_run48_eq : (box5620_13_gram55_run40.bind (run row5620Orientation.signs 7 0x92a595212130512051a9a2973297)) = box5620_13_gram55_run48 := by decide +kernel

private theorem box5620_13_gram55_run : box5620_13_gram53_right.bind (run row5620Orientation.signs 55 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261219051a9a295a19395a2a29192619031) = box5620_13_gram55_run48 :=
  run_from_eq row5620Orientation.signs 8 47 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261219051a9a295a19395a2a29192619031 box5620_13_gram55_run0_eq (run_from_eq row5620Orientation.signs 8 39 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261 box5620_13_gram55_run8_eq (run_from_eq row5620Orientation.signs 8 31 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a295 box5620_13_gram55_run16_eq (run_from_eq row5620Orientation.signs 8 23 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a265925062 box5620_13_gram55_run24_eq (run_from_eq row5620Orientation.signs 8 15 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a29572935062 box5620_13_gram55_run32_eq (run_from_eq row5620Orientation.signs 8 7 0x92a595212130512051a9a297329772a5a295729350626032a29192619521 box5620_13_gram55_run40_eq (box5620_13_gram55_run48_eq))))))

def box5620_13_gram55 : Tree 12 := .close 55 0x92a595212130512051a9a297329772a5a295729350626032a29192619521759021305120329772a5a2957293506260327590329772a5729395a2659250626032a29192619521759051203210a29595a250626032a2913261219032109261219051a9a295a19395a2a29192619031
private theorem box5620_13_gram55_checked : box5620_13_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram55_run (by decide +kernel)

def box5620_13_gram53 : Tree 12 := .split 22 0xa132a295906395a26032a2913210a29595a2a132a29132612190a1323210a173716392612190a39776939063 1 9 (37835434897084) box5620_13_gram54 box5620_13_gram55
private theorem box5620_13_gram53_checked : box5620_13_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram49_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram53_run box5620_13_gram53_left_eq box5620_13_gram53_right_eq box5620_13_gram54_checked box5620_13_gram55_checked

def box5620_13_gram49 : Tree 12 := .split 6 0xa17371634031769343919031 7 9 (-152310706543935) box5620_13_gram50 box5620_13_gram53
private theorem box5620_13_gram49_checked : box5620_13_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram49_run box5620_13_gram49_left_eq box5620_13_gram49_right_eq box5620_13_gram50_checked box5620_13_gram53_checked

private def box5620_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram48_right.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a29395a292612130a39732967693a293a193))).map Grid.toRows)
private def box5620_13_gram56_run0 : Option (Grid 12) := box5620_13_gram56_run0Rows.map Grid.ofRows
private theorem box5620_13_gram56_run0_eq : (box5620_13_gram48_right.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a29395a292612130a39732967693a293a193)) = box5620_13_gram56_run0 := by decide +kernel

private def box5620_13_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run0.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a293))).map Grid.toRows)
private def box5620_13_gram56_run8 : Option (Grid 12) := box5620_13_gram56_run8Rows.map Grid.ofRows
private theorem box5620_13_gram56_run8_eq : (box5620_13_gram56_run0.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a293)) = box5620_13_gram56_run8 := by decide +kernel

private def box5620_13_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run8.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a2))).map Grid.toRows)
private def box5620_13_gram56_run16 : Option (Grid 12) := box5620_13_gram56_run16Rows.map Grid.ofRows
private theorem box5620_13_gram56_run16_eq : (box5620_13_gram56_run8.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a2)) = box5620_13_gram56_run16 := by decide +kernel

private def box5620_13_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run16.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a132))).map Grid.toRows)
private def box5620_13_gram56_run24 : Option (Grid 12) := box5620_13_gram56_run24Rows.map Grid.ofRows
private theorem box5620_13_gram56_run24_eq : (box5620_13_gram56_run16.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a132)) = box5620_13_gram56_run24 := by decide +kernel

private def box5620_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run24.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a9))).map Grid.toRows)
private def box5620_13_gram56_run32 : Option (Grid 12) := box5620_13_gram56_run32Rows.map Grid.ofRows
private theorem box5620_13_gram56_run32_eq : (box5620_13_gram56_run24.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a9)) = box5620_13_gram56_run32 := by decide +kernel

private def box5620_13_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run32.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132))).map Grid.toRows)
private def box5620_13_gram56_run40 : Option (Grid 12) := box5620_13_gram56_run40Rows.map Grid.ofRows
private theorem box5620_13_gram56_run40_eq : (box5620_13_gram56_run32.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132)) = box5620_13_gram56_run40 := by decide +kernel

private def box5620_13_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run40.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296))).map Grid.toRows)
private def box5620_13_gram56_run48 : Option (Grid 12) := box5620_13_gram56_run48Rows.map Grid.ofRows
private theorem box5620_13_gram56_run48_eq : (box5620_13_gram56_run40.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296)) = box5620_13_gram56_run48 := by decide +kernel

private def box5620_13_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run48.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a132))).map Grid.toRows)
private def box5620_13_gram56_run56 : Option (Grid 12) := box5620_13_gram56_run56Rows.map Grid.ofRows
private theorem box5620_13_gram56_run56_eq : (box5620_13_gram56_run48.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a132)) = box5620_13_gram56_run56 := by decide +kernel

private def box5620_13_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run56.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a9))).map Grid.toRows)
private def box5620_13_gram56_run64 : Option (Grid 12) := box5620_13_gram56_run64Rows.map Grid.ofRows
private theorem box5620_13_gram56_run64_eq : (box5620_13_gram56_run56.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a9)) = box5620_13_gram56_run64 := by decide +kernel

private def box5620_13_gram56_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run64.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062))).map Grid.toRows)
private def box5620_13_gram56_run72 : Option (Grid 12) := box5620_13_gram56_run72Rows.map Grid.ofRows
private theorem box5620_13_gram56_run72_eq : (box5620_13_gram56_run64.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062)) = box5620_13_gram56_run72 := by decide +kernel

private def box5620_13_gram56_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run72.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a9))).map Grid.toRows)
private def box5620_13_gram56_run80 : Option (Grid 12) := box5620_13_gram56_run80Rows.map Grid.ofRows
private theorem box5620_13_gram56_run80_eq : (box5620_13_gram56_run72.bind (run row5620Orientation.signs 8 0x32a992a5a293a25353629521652121305120321053a9)) = box5620_13_gram56_run80 := by decide +kernel

private def box5620_13_gram56_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram56_run80.bind (run row5620Orientation.signs 3 0x32a992a5a293))).map Grid.toRows)
private def box5620_13_gram56_run88 : Option (Grid 12) := box5620_13_gram56_run88Rows.map Grid.ofRows
private theorem box5620_13_gram56_run88_eq : (box5620_13_gram56_run80.bind (run row5620Orientation.signs 3 0x32a992a5a293)) = box5620_13_gram56_run88 := by decide +kernel

private theorem box5620_13_gram56_run : box5620_13_gram48_right.bind (run row5620Orientation.signs 91 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a29395a292612130a39732967693a293a193) = box5620_13_gram56_run88 :=
  run_from_eq row5620Orientation.signs 8 83 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a29395a292612130a39732967693a293a193 box5620_13_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 75 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a293 box5620_13_gram56_run8_eq (run_from_eq row5620Orientation.signs 8 67 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a2 box5620_13_gram56_run16_eq (run_from_eq row5620Orientation.signs 8 59 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a132 box5620_13_gram56_run24_eq (run_from_eq row5620Orientation.signs 8 51 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a9 box5620_13_gram56_run32_eq (run_from_eq row5620Orientation.signs 8 43 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132 box5620_13_gram56_run40_eq (run_from_eq row5620Orientation.signs 8 35 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296 box5620_13_gram56_run48_eq (run_from_eq row5620Orientation.signs 8 27 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a132 box5620_13_gram56_run56_eq (run_from_eq row5620Orientation.signs 8 19 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a9 box5620_13_gram56_run64_eq (run_from_eq row5620Orientation.signs 8 11 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062 box5620_13_gram56_run72_eq (run_from_eq row5620Orientation.signs 8 3 0x32a992a5a293a25353629521652121305120321053a9 box5620_13_gram56_run80_eq (box5620_13_gram56_run88_eq)))))))))))

def box5620_13_gram56 : Tree 12 := .close 91 0x32a992a5a293a25353629521652121305120321053a951a9329692a5a295a29395a265925062a13260329261952121305120321051a93296a176a295a29395a265925062a13292619521719021305120321051a93296a176a295a293906395a265925062a132603292619521719021305120321051a93296a295a293906395a265925062a13260329261213032103296a295a29395a265929261213032103296a295a693a29395a292612130a39732967693a293a193
private theorem box5620_13_gram56_checked : box5620_13_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram56_run (by decide +kernel)

def box5620_13_gram48 : Tree 12 := .split 3 0xa29595a29261 3 9 (-149621422520732) box5620_13_gram49 box5620_13_gram56
private theorem box5620_13_gram48_checked : box5620_13_gram48.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram48_run box5620_13_gram48_left_eq box5620_13_gram48_right_eq box5620_13_gram49_checked box5620_13_gram56_checked

private def box5620_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram47_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_13_gram57_run0 : Option (Grid 12) := box5620_13_gram57_run0Rows.map Grid.ofRows
private theorem box5620_13_gram57_run0_eq : (box5620_13_gram47_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_13_gram57_run0 := by decide +kernel

private theorem box5620_13_gram57_run : box5620_13_gram47_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_13_gram57_run0 :=
  box5620_13_gram57_run0_eq

private def box5620_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram57_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram57_left : Option (Grid 12) := box5620_13_gram57_leftRows.map Grid.ofRows
private theorem box5620_13_gram57_left_eq : splitChild? row5620Orientation.signs box5620_13_gram57_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram57_left := by decide +kernel

private def box5620_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram57_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram57_right : Option (Grid 12) := box5620_13_gram57_rightRows.map Grid.ofRows
private theorem box5620_13_gram57_right_eq : splitChild? row5620Orientation.signs box5620_13_gram57_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram57_right := by decide +kernel

private def box5620_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram57_left.bind (run row5620Orientation.signs 8 0x321032969286219442839841324081308396329692864083806298418130829442838043806282914291409132614290219083968194609390639843439140919031))).map Grid.toRows)
private def box5620_13_gram58_run0 : Option (Grid 12) := box5620_13_gram58_run0Rows.map Grid.ofRows
private theorem box5620_13_gram58_run0_eq : (box5620_13_gram57_left.bind (run row5620Orientation.signs 8 0x321032969286219442839841324081308396329692864083806298418130829442838043806282914291409132614290219083968194609390639843439140919031)) = box5620_13_gram58_run0 := by decide +kernel

private def box5620_13_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram58_run0.bind (run row5620Orientation.signs 8 0x3210329692862194428398413240813083963296928640838062984181308294428380438062829142914091326142902190))).map Grid.toRows)
private def box5620_13_gram58_run8 : Option (Grid 12) := box5620_13_gram58_run8Rows.map Grid.ofRows
private theorem box5620_13_gram58_run8_eq : (box5620_13_gram58_run0.bind (run row5620Orientation.signs 8 0x3210329692862194428398413240813083963296928640838062984181308294428380438062829142914091326142902190)) = box5620_13_gram58_run8 := by decide +kernel

private def box5620_13_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram58_run8.bind (run row5620Orientation.signs 8 0x32103296928621944283984132408130839632969286408380629841813082944283))).map Grid.toRows)
private def box5620_13_gram58_run16 : Option (Grid 12) := box5620_13_gram58_run16Rows.map Grid.ofRows
private theorem box5620_13_gram58_run16_eq : (box5620_13_gram58_run8.bind (run row5620Orientation.signs 8 0x32103296928621944283984132408130839632969286408380629841813082944283)) = box5620_13_gram58_run16 := by decide +kernel

private def box5620_13_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram58_run16.bind (run row5620Orientation.signs 8 0x321032969286219442839841324081308396))).map Grid.toRows)
private def box5620_13_gram58_run24 : Option (Grid 12) := box5620_13_gram58_run24Rows.map Grid.ofRows
private theorem box5620_13_gram58_run24_eq : (box5620_13_gram58_run16.bind (run row5620Orientation.signs 8 0x321032969286219442839841324081308396)) = box5620_13_gram58_run24 := by decide +kernel

private def box5620_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram58_run24.bind (run row5620Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5620_13_gram58_run32 : Option (Grid 12) := box5620_13_gram58_run32Rows.map Grid.ofRows
private theorem box5620_13_gram58_run32_eq : (box5620_13_gram58_run24.bind (run row5620Orientation.signs 1 0x3210)) = box5620_13_gram58_run32 := by decide +kernel

private theorem box5620_13_gram58_run : box5620_13_gram57_left.bind (run row5620Orientation.signs 33 0x321032969286219442839841324081308396329692864083806298418130829442838043806282914291409132614290219083968194609390639843439140919031) = box5620_13_gram58_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x321032969286219442839841324081308396329692864083806298418130829442838043806282914291409132614290219083968194609390639843439140919031 box5620_13_gram58_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x3210329692862194428398413240813083963296928640838062984181308294428380438062829142914091326142902190 box5620_13_gram58_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x32103296928621944283984132408130839632969286408380629841813082944283 box5620_13_gram58_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x321032969286219442839841324081308396 box5620_13_gram58_run24_eq (box5620_13_gram58_run32_eq))))

def box5620_13_gram58 : Tree 12 := .close 33 0x321032969286219442839841324081308396329692864083806298418130829442838043806282914291409132614290219083968194609390639843439140919031
private theorem box5620_13_gram58_checked : box5620_13_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram57_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram58_run (by decide +kernel)

private def box5620_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram57_right.bind (run row5620Orientation.signs 8 0x2130321081625062603282918031213032102130321021303210429021303296a1939063))).map Grid.toRows)
private def box5620_13_gram59_run0 : Option (Grid 12) := box5620_13_gram59_run0Rows.map Grid.ofRows
private theorem box5620_13_gram59_run0_eq : (box5620_13_gram57_right.bind (run row5620Orientation.signs 8 0x2130321081625062603282918031213032102130321021303210429021303296a1939063)) = box5620_13_gram59_run0 := by decide +kernel

private def box5620_13_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram59_run0.bind (run row5620Orientation.signs 8 0x2130321081625062603282918031213032102130))).map Grid.toRows)
private def box5620_13_gram59_run8 : Option (Grid 12) := box5620_13_gram59_run8Rows.map Grid.ofRows
private theorem box5620_13_gram59_run8_eq : (box5620_13_gram59_run0.bind (run row5620Orientation.signs 8 0x2130321081625062603282918031213032102130)) = box5620_13_gram59_run8 := by decide +kernel

private def box5620_13_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram59_run8.bind (run row5620Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box5620_13_gram59_run16 : Option (Grid 12) := box5620_13_gram59_run16Rows.map Grid.ofRows
private theorem box5620_13_gram59_run16_eq : (box5620_13_gram59_run8.bind (run row5620Orientation.signs 2 0x21303210)) = box5620_13_gram59_run16 := by decide +kernel

private theorem box5620_13_gram59_run : box5620_13_gram57_right.bind (run row5620Orientation.signs 18 0x2130321081625062603282918031213032102130321021303210429021303296a1939063) = box5620_13_gram59_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x2130321081625062603282918031213032102130321021303210429021303296a1939063 box5620_13_gram59_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x2130321081625062603282918031213032102130 box5620_13_gram59_run8_eq (box5620_13_gram59_run16_eq))

private def box5620_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram59_run16 0 0 7 9 (-152310706543935) false).map Grid.toRows)
private def box5620_13_gram59_left : Option (Grid 12) := box5620_13_gram59_leftRows.map Grid.ofRows
private theorem box5620_13_gram59_left_eq : splitChild? row5620Orientation.signs box5620_13_gram59_run16 0 0 7 9 (-152310706543935) false = box5620_13_gram59_left := by decide +kernel

private def box5620_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram59_run16 0 0 7 9 (-152310706543935) true).map Grid.toRows)
private def box5620_13_gram59_right : Option (Grid 12) := box5620_13_gram59_rightRows.map Grid.ofRows
private theorem box5620_13_gram59_right_eq : splitChild? row5620Orientation.signs box5620_13_gram59_run16 0 0 7 9 (-152310706543935) true = box5620_13_gram59_right := by decide +kernel

private def box5620_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram59_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_13_gram60_run0 : Option (Grid 12) := box5620_13_gram60_run0Rows.map Grid.ofRows
private theorem box5620_13_gram60_run0_eq : (box5620_13_gram59_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397)) = box5620_13_gram60_run0 := by decide +kernel

private theorem box5620_13_gram60_run : box5620_13_gram59_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a293a397) = box5620_13_gram60_run0 :=
  box5620_13_gram60_run0_eq

private def box5620_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram60_run0 0 0 1 9 (58141720486596) false).map Grid.toRows)
private def box5620_13_gram60_left : Option (Grid 12) := box5620_13_gram60_leftRows.map Grid.ofRows
private theorem box5620_13_gram60_left_eq : splitChild? row5620Orientation.signs box5620_13_gram60_run0 0 0 1 9 (58141720486596) false = box5620_13_gram60_left := by decide +kernel

private def box5620_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram60_run0 0 0 1 9 (58141720486596) true).map Grid.toRows)
private def box5620_13_gram60_right : Option (Grid 12) := box5620_13_gram60_rightRows.map Grid.ofRows
private theorem box5620_13_gram60_right_eq : splitChild? row5620Orientation.signs box5620_13_gram60_run0 0 0 1 9 (58141720486596) true = box5620_13_gram60_right := by decide +kernel

private def box5620_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram60_left.bind (run row5620Orientation.signs 2 0x80628291))).map Grid.toRows)
private def box5620_13_gram61_run0 : Option (Grid 12) := box5620_13_gram61_run0Rows.map Grid.ofRows
private theorem box5620_13_gram61_run0_eq : (box5620_13_gram60_left.bind (run row5620Orientation.signs 2 0x80628291)) = box5620_13_gram61_run0 := by decide +kernel

private theorem box5620_13_gram61_run : box5620_13_gram60_left.bind (run row5620Orientation.signs 2 0x80628291) = box5620_13_gram61_run0 :=
  box5620_13_gram61_run0_eq

private def box5620_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram61_run0 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram61_left : Option (Grid 12) := box5620_13_gram61_leftRows.map Grid.ofRows
private theorem box5620_13_gram61_left_eq : splitChild? row5620Orientation.signs box5620_13_gram61_run0 0 0 3 9 (-139731661968258) false = box5620_13_gram61_left := by decide +kernel

private def box5620_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram61_run0 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram61_right : Option (Grid 12) := box5620_13_gram61_rightRows.map Grid.ofRows
private theorem box5620_13_gram61_right_eq : splitChild? row5620Orientation.signs box5620_13_gram61_run0 0 0 3 9 (-139731661968258) true = box5620_13_gram61_right := by decide +kernel

private def box5620_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram61_left.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693a293a193906398438043439140919031))).map Grid.toRows)
private def box5620_13_gram62_run0 : Option (Grid 12) := box5620_13_gram62_run0Rows.map Grid.ofRows
private theorem box5620_13_gram62_run0_eq : (box5620_13_gram61_left.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693a293a193906398438043439140919031)) = box5620_13_gram62_run0 := by decide +kernel

private def box5620_13_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram62_run0.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693))).map Grid.toRows)
private def box5620_13_gram62_run8 : Option (Grid 12) := box5620_13_gram62_run8Rows.map Grid.ofRows
private theorem box5620_13_gram62_run8_eq : (box5620_13_gram62_run0.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693)) = box5620_13_gram62_run8 := by decide +kernel

private def box5620_13_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram62_run8.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a2806282914291409198414290))).map Grid.toRows)
private def box5620_13_gram62_run16 : Option (Grid 12) := box5620_13_gram62_run16Rows.map Grid.ofRows
private theorem box5620_13_gram62_run16_eq : (box5620_13_gram62_run8.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a2806282914291409198414290)) = box5620_13_gram62_run16 := by decide +kernel

private def box5620_13_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram62_run16.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243))).map Grid.toRows)
private def box5620_13_gram62_run24 : Option (Grid 12) := box5620_13_gram62_run24Rows.map Grid.ofRows
private theorem box5620_13_gram62_run24_eq : (box5620_13_gram62_run16.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243)) = box5620_13_gram62_run24 := by decide +kernel

private def box5620_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram62_run24.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176))).map Grid.toRows)
private def box5620_13_gram62_run32 : Option (Grid 12) := box5620_13_gram62_run32Rows.map Grid.ofRows
private theorem box5620_13_gram62_run32_eq : (box5620_13_gram62_run24.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176)) = box5620_13_gram62_run32 := by decide +kernel

private def box5620_13_gram62_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram62_run32.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162))).map Grid.toRows)
private def box5620_13_gram62_run40 : Option (Grid 12) := box5620_13_gram62_run40Rows.map Grid.ofRows
private theorem box5620_13_gram62_run40_eq : (box5620_13_gram62_run32.bind (run row5620Orientation.signs 8 0x973232819241213072a932a9839692a5a29581947293428395a28162)) = box5620_13_gram62_run40 := by decide +kernel

private def box5620_13_gram62_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram62_run40.bind (run row5620Orientation.signs 6 0x973232819241213072a932a9))).map Grid.toRows)
private def box5620_13_gram62_run48 : Option (Grid 12) := box5620_13_gram62_run48Rows.map Grid.ofRows
private theorem box5620_13_gram62_run48_eq : (box5620_13_gram62_run40.bind (run row5620Orientation.signs 6 0x973232819241213072a932a9)) = box5620_13_gram62_run48 := by decide +kernel

private theorem box5620_13_gram62_run : box5620_13_gram61_left.bind (run row5620Orientation.signs 54 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693a293a193906398438043439140919031) = box5620_13_gram62_run48 :=
  run_from_eq row5620Orientation.signs 8 46 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693a293a193906398438043439140919031 box5620_13_gram62_run0_eq (run_from_eq row5620Orientation.signs 8 38 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693 box5620_13_gram62_run8_eq (run_from_eq row5620Orientation.signs 8 30 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a2806282914291409198414290 box5620_13_gram62_run16_eq (run_from_eq row5620Orientation.signs 8 22 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243 box5620_13_gram62_run24_eq (run_from_eq row5620Orientation.signs 8 14 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176 box5620_13_gram62_run32_eq (run_from_eq row5620Orientation.signs 8 6 0x973232819241213072a932a9839692a5a29581947293428395a28162 box5620_13_gram62_run40_eq (box5620_13_gram62_run48_eq))))))

def box5620_13_gram62 : Tree 12 := .close 54 0x973232819241213072a932a9839692a5a29581947293428395a28162a2919841952151a0813032108396a176a29582948194a69342837163a0638243804395a28062829142914091984142902190813051a9a697a397839681947693a293a193906398438043439140919031
private theorem box5620_13_gram62_checked : box5620_13_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram62_run (by decide +kernel)

private def box5620_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram61_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a293952121305120321051a95062a13260322130a3973296))).map Grid.toRows)
private def box5620_13_gram63_run0 : Option (Grid 12) := box5620_13_gram63_run0Rows.map Grid.ofRows
private theorem box5620_13_gram63_run0_eq : (box5620_13_gram61_right.bind (run row5620Orientation.signs 8 0x32a992a5a295a293952121305120321051a95062a13260322130a3973296)) = box5620_13_gram63_run0 := by decide +kernel

private def box5620_13_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram63_run0.bind (run row5620Orientation.signs 7 0x32a992a5a295a293952121305120))).map Grid.toRows)
private def box5620_13_gram63_run8 : Option (Grid 12) := box5620_13_gram63_run8Rows.map Grid.ofRows
private theorem box5620_13_gram63_run8_eq : (box5620_13_gram63_run0.bind (run row5620Orientation.signs 7 0x32a992a5a295a293952121305120)) = box5620_13_gram63_run8 := by decide +kernel

private theorem box5620_13_gram63_run : box5620_13_gram61_right.bind (run row5620Orientation.signs 15 0x32a992a5a295a293952121305120321051a95062a13260322130a3973296) = box5620_13_gram63_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x32a992a5a295a293952121305120321051a95062a13260322130a3973296 box5620_13_gram63_run0_eq (box5620_13_gram63_run8_eq)

def box5620_13_gram63 : Tree 12 := .close 15 0x32a992a5a295a293952121305120321051a95062a13260322130a3973296
private theorem box5620_13_gram63_checked : box5620_13_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram63_run (by decide +kernel)

def box5620_13_gram61 : Tree 12 := .split 2 0x80628291 3 9 (-139731661968258) box5620_13_gram62 box5620_13_gram63
private theorem box5620_13_gram61_checked : box5620_13_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram61_run box5620_13_gram61_left_eq box5620_13_gram61_right_eq box5620_13_gram62_checked box5620_13_gram63_checked

private def box5620_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram60_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram64_run0 : Option (Grid 12) := box5620_13_gram64_run0Rows.map Grid.ofRows
private theorem box5620_13_gram64_run0_eq : (box5620_13_gram60_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031)) = box5620_13_gram64_run0 := by decide +kernel

private def box5620_13_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram64_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194))).map Grid.toRows)
private def box5620_13_gram64_run8 : Option (Grid 12) := box5620_13_gram64_run8Rows.map Grid.ofRows
private theorem box5620_13_gram64_run8_eq : (box5620_13_gram64_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194)) = box5620_13_gram64_run8 := by decide +kernel

private def box5620_13_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram64_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062))).map Grid.toRows)
private def box5620_13_gram64_run16 : Option (Grid 12) := box5620_13_gram64_run16Rows.map Grid.ofRows
private theorem box5620_13_gram64_run16_eq : (box5620_13_gram64_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062)) = box5620_13_gram64_run16 := by decide +kernel

private def box5620_13_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram64_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130))).map Grid.toRows)
private def box5620_13_gram64_run24 : Option (Grid 12) := box5620_13_gram64_run24Rows.map Grid.ofRows
private theorem box5620_13_gram64_run24_eq : (box5620_13_gram64_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130)) = box5620_13_gram64_run24 := by decide +kernel

private def box5620_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram64_run24.bind (run row5620Orientation.signs 2 0x32969284))).map Grid.toRows)
private def box5620_13_gram64_run32 : Option (Grid 12) := box5620_13_gram64_run32Rows.map Grid.ofRows
private theorem box5620_13_gram64_run32_eq : (box5620_13_gram64_run24.bind (run row5620Orientation.signs 2 0x32969284)) = box5620_13_gram64_run32 := by decide +kernel

private theorem box5620_13_gram64_run : box5620_13_gram60_right.bind (run row5620Orientation.signs 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031) = box5620_13_gram64_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031 box5620_13_gram64_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194 box5620_13_gram64_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x329692843284428342919841982143218130213083963296928682948194219442838062 box5620_13_gram64_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3296928432844283429198419821432181302130 box5620_13_gram64_run24_eq (box5620_13_gram64_run32_eq))))

def box5620_13_gram64 : Tree 12 := .close 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031
private theorem box5620_13_gram64_checked : box5620_13_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram60_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram64_run (by decide +kernel)

def box5620_13_gram60 : Tree 12 := .split 8 0xa29595a2a29595a2a29595a2a293a397 1 9 (58141720486596) box5620_13_gram61 box5620_13_gram64
private theorem box5620_13_gram60_checked : box5620_13_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram60_run box5620_13_gram60_left_eq box5620_13_gram60_right_eq box5620_13_gram61_checked box5620_13_gram64_checked

private def box5620_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram59_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397))).map Grid.toRows)
private def box5620_13_gram65_run0 : Option (Grid 12) := box5620_13_gram65_run0Rows.map Grid.ofRows
private theorem box5620_13_gram65_run0_eq : (box5620_13_gram59_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397)) = box5620_13_gram65_run0 := by decide +kernel

private theorem box5620_13_gram65_run : box5620_13_gram59_right.bind (run row5620Orientation.signs 4 0xa29595a2a293a397) = box5620_13_gram65_run0 :=
  box5620_13_gram65_run0_eq

private def box5620_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram65_run0 0 0 1 9 (58141720486596) false).map Grid.toRows)
private def box5620_13_gram65_left : Option (Grid 12) := box5620_13_gram65_leftRows.map Grid.ofRows
private theorem box5620_13_gram65_left_eq : splitChild? row5620Orientation.signs box5620_13_gram65_run0 0 0 1 9 (58141720486596) false = box5620_13_gram65_left := by decide +kernel

private def box5620_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram65_run0 0 0 1 9 (58141720486596) true).map Grid.toRows)
private def box5620_13_gram65_right : Option (Grid 12) := box5620_13_gram65_rightRows.map Grid.ofRows
private theorem box5620_13_gram65_right_eq : splitChild? row5620Orientation.signs box5620_13_gram65_run0 0 0 1 9 (58141720486596) true = box5620_13_gram65_right := by decide +kernel

private theorem box5620_13_gram66_run : box5620_13_gram65_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram65_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram65_left

private def box5620_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram65_left 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram66_left : Option (Grid 12) := box5620_13_gram66_leftRows.map Grid.ofRows
private theorem box5620_13_gram66_left_eq : splitChild? row5620Orientation.signs box5620_13_gram65_left 0 0 3 9 (-139731661968258) false = box5620_13_gram66_left := by decide +kernel

private def box5620_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram65_left 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram66_right : Option (Grid 12) := box5620_13_gram66_rightRows.map Grid.ofRows
private theorem box5620_13_gram66_right_eq : splitChild? row5620Orientation.signs box5620_13_gram65_left 0 0 3 9 (-139731661968258) true = box5620_13_gram66_right := by decide +kernel

private def box5620_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram66_left.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a2219051a9a697a3977693a293a19390639031))).map Grid.toRows)
private def box5620_13_gram67_run0 : Option (Grid 12) := box5620_13_gram67_run0Rows.map Grid.ofRows
private theorem box5620_13_gram67_run0_eq : (box5620_13_gram66_left.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a2219051a9a697a3977693a293a19390639031)) = box5620_13_gram67_run0 := by decide +kernel

private def box5620_13_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram67_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a22190))).map Grid.toRows)
private def box5620_13_gram67_run8 : Option (Grid 12) := box5620_13_gram67_run8Rows.map Grid.ofRows
private theorem box5620_13_gram67_run8_eq : (box5620_13_gram67_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a22190)) = box5620_13_gram67_run8 := by decide +kernel

private def box5620_13_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram67_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a07590))).map Grid.toRows)
private def box5620_13_gram67_run16 : Option (Grid 12) := box5620_13_gram67_run16Rows.map Grid.ofRows
private theorem box5620_13_gram67_run16_eq : (box5620_13_gram67_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a572a5a295729395a2a291952151a07590)) = box5620_13_gram67_run16 := by decide +kernel

private def box5620_13_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram67_run16.bind (run row5620Orientation.signs 3 0x32a9a29792a5))).map Grid.toRows)
private def box5620_13_gram67_run24 : Option (Grid 12) := box5620_13_gram67_run24Rows.map Grid.ofRows
private theorem box5620_13_gram67_run24_eq : (box5620_13_gram67_run16.bind (run row5620Orientation.signs 3 0x32a9a29792a5)) = box5620_13_gram67_run24 := by decide +kernel

private theorem box5620_13_gram67_run : box5620_13_gram66_left.bind (run row5620Orientation.signs 27 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a2219051a9a697a3977693a293a19390639031) = box5620_13_gram67_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a2219051a9a697a3977693a293a19390639031 box5620_13_gram67_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a22190 box5620_13_gram67_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x32a9a29792a572a5a295729395a2a291952151a07590 box5620_13_gram67_run16_eq (box5620_13_gram67_run24_eq)))

def box5620_13_gram67 : Tree 12 := .close 27 0x32a9a29792a572a5a295729395a2a291952151a075903210a176a295a6937163a06395a2219051a9a697a3977693a293a19390639031
private theorem box5620_13_gram67_checked : box5620_13_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram66_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram67_run (by decide +kernel)

private def box5620_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram66_right.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130a697a39732967693a293619390639031))).map Grid.toRows)
private def box5620_13_gram68_run0 : Option (Grid 12) := box5620_13_gram68_run0Rows.map Grid.ofRows
private theorem box5620_13_gram68_run0_eq : (box5620_13_gram66_right.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130a697a39732967693a293619390639031)) = box5620_13_gram68_run0 := by decide +kernel

private def box5620_13_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram68_run0.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130))).map Grid.toRows)
private def box5620_13_gram68_run8 : Option (Grid 12) := box5620_13_gram68_run8Rows.map Grid.ofRows
private theorem box5620_13_gram68_run8_eq : (box5620_13_gram68_run0.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130)) = box5620_13_gram68_run8 := by decide +kernel

private def box5620_13_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram68_run8.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176))).map Grid.toRows)
private def box5620_13_gram68_run16 : Option (Grid 12) := box5620_13_gram68_run16Rows.map Grid.ofRows
private theorem box5620_13_gram68_run16_eq : (box5620_13_gram68_run8.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176)) = box5620_13_gram68_run16 := by decide +kernel

private def box5620_13_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram68_run16.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2))).map Grid.toRows)
private def box5620_13_gram68_run24 : Option (Grid 12) := box5620_13_gram68_run24Rows.map Grid.ofRows
private theorem box5620_13_gram68_run24_eq : (box5620_13_gram68_run16.bind (run row5620Orientation.signs 8 0x32a992a7a29792a572a5a295a293729395a2)) = box5620_13_gram68_run24 := by decide +kernel

private def box5620_13_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram68_run24.bind (run row5620Orientation.signs 1 0x32a9))).map Grid.toRows)
private def box5620_13_gram68_run32 : Option (Grid 12) := box5620_13_gram68_run32Rows.map Grid.ofRows
private theorem box5620_13_gram68_run32_eq : (box5620_13_gram68_run24.bind (run row5620Orientation.signs 1 0x32a9)) = box5620_13_gram68_run32 := by decide +kernel

private theorem box5620_13_gram68_run : box5620_13_gram66_right.bind (run row5620Orientation.signs 33 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130a697a39732967693a293619390639031) = box5620_13_gram68_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130a697a39732967693a293619390639031 box5620_13_gram68_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130 box5620_13_gram68_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176 box5620_13_gram68_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x32a992a7a29792a572a5a295a293729395a2 box5620_13_gram68_run24_eq (box5620_13_gram68_run32_eq))))

def box5620_13_gram68 : Tree 12 := .close 33 0x32a992a7a29792a572a5a295a293729395a2a291952151a075902130321051a9a176a295a06395a25062a132603271902130a697a39732967693a293619390639031
private theorem box5620_13_gram68_checked : box5620_13_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram66_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram68_run (by decide +kernel)

def box5620_13_gram66 : Tree 12 := .split 0 0x0 3 9 (-139731661968258) box5620_13_gram67 box5620_13_gram68
private theorem box5620_13_gram66_checked : box5620_13_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram66_run box5620_13_gram66_left_eq box5620_13_gram66_right_eq box5620_13_gram67_checked box5620_13_gram68_checked

private def box5620_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram65_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram69_run0 : Option (Grid 12) := box5620_13_gram69_run0Rows.map Grid.ofRows
private theorem box5620_13_gram69_run0_eq : (box5620_13_gram65_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031)) = box5620_13_gram69_run0 := by decide +kernel

private def box5620_13_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram69_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194))).map Grid.toRows)
private def box5620_13_gram69_run8 : Option (Grid 12) := box5620_13_gram69_run8Rows.map Grid.ofRows
private theorem box5620_13_gram69_run8_eq : (box5620_13_gram69_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194)) = box5620_13_gram69_run8 := by decide +kernel

private def box5620_13_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram69_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062))).map Grid.toRows)
private def box5620_13_gram69_run16 : Option (Grid 12) := box5620_13_gram69_run16Rows.map Grid.ofRows
private theorem box5620_13_gram69_run16_eq : (box5620_13_gram69_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062)) = box5620_13_gram69_run16 := by decide +kernel

private def box5620_13_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram69_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130))).map Grid.toRows)
private def box5620_13_gram69_run24 : Option (Grid 12) := box5620_13_gram69_run24Rows.map Grid.ofRows
private theorem box5620_13_gram69_run24_eq : (box5620_13_gram69_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130)) = box5620_13_gram69_run24 := by decide +kernel

private def box5620_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram69_run24.bind (run row5620Orientation.signs 2 0x32969284))).map Grid.toRows)
private def box5620_13_gram69_run32 : Option (Grid 12) := box5620_13_gram69_run32Rows.map Grid.ofRows
private theorem box5620_13_gram69_run32_eq : (box5620_13_gram69_run24.bind (run row5620Orientation.signs 2 0x32969284)) = box5620_13_gram69_run32 := by decide +kernel

private theorem box5620_13_gram69_run : box5620_13_gram65_right.bind (run row5620Orientation.signs 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031) = box5620_13_gram69_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031 box5620_13_gram69_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194 box5620_13_gram69_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x329692843284428342919841982143218130213083963296928682948194219442838062 box5620_13_gram69_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3296928432844283429198419821432181302130 box5620_13_gram69_run24_eq (box5620_13_gram69_run32_eq))))

def box5620_13_gram69 : Tree 12 := .close 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031
private theorem box5620_13_gram69_checked : box5620_13_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram69_run (by decide +kernel)

def box5620_13_gram65 : Tree 12 := .split 4 0xa29595a2a293a397 1 9 (58141720486596) box5620_13_gram66 box5620_13_gram69
private theorem box5620_13_gram65_checked : box5620_13_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram65_run box5620_13_gram65_left_eq box5620_13_gram65_right_eq box5620_13_gram66_checked box5620_13_gram69_checked

def box5620_13_gram59 : Tree 12 := .split 18 0x2130321081625062603282918031213032102130321021303210429021303296a1939063 7 9 (-152310706543935) box5620_13_gram60 box5620_13_gram65
private theorem box5620_13_gram59_checked : box5620_13_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram59_run box5620_13_gram59_left_eq box5620_13_gram59_right_eq box5620_13_gram60_checked box5620_13_gram65_checked

def box5620_13_gram57 : Tree 12 := .split 3 0x403181944391 3 9 (-149621422520732) box5620_13_gram58 box5620_13_gram59
private theorem box5620_13_gram57_checked : box5620_13_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram57_run box5620_13_gram57_left_eq box5620_13_gram57_right_eq box5620_13_gram58_checked box5620_13_gram59_checked

def box5620_13_gram47 : Tree 12 := .split 1 0xa397 1 9 (47988577691840) box5620_13_gram48 box5620_13_gram57
theorem box5620_13_gram47_checked : box5620_13_gram47.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram47_run box5620_13_gram47_left_eq box5620_13_gram47_right_eq box5620_13_gram48_checked box5620_13_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

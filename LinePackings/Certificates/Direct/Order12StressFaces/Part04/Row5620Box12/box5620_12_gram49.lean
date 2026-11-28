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
private def box5620_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram48_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_12_gram49_run0 : Option (Grid 12) := box5620_12_gram49_run0Rows.map Grid.ofRows
private theorem box5620_12_gram49_run0_eq : (box5620_12_gram48_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_12_gram49_run0 := by decide +kernel

private theorem box5620_12_gram49_run : box5620_12_gram48_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_12_gram49_run0 :=
  box5620_12_gram49_run0_eq

private def box5620_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram49_run0 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5620_12_gram49_left : Option (Grid 12) := box5620_12_gram49_leftRows.map Grid.ofRows
private theorem box5620_12_gram49_left_eq : splitChild? row5620Orientation.signs box5620_12_gram49_run0 0 0 1 9 (47077777583876) false = box5620_12_gram49_left := by decide +kernel

private def box5620_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram49_run0 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5620_12_gram49_right : Option (Grid 12) := box5620_12_gram49_rightRows.map Grid.ofRows
private theorem box5620_12_gram49_right_eq : splitChild? row5620Orientation.signs box5620_12_gram49_run0 0 0 1 9 (47077777583876) true = box5620_12_gram49_right := by decide +kernel

private def box5620_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram49_left.bind (run row5620Orientation.signs 2 0xa2959261))).map Grid.toRows)
private def box5620_12_gram50_run0 : Option (Grid 12) := box5620_12_gram50_run0Rows.map Grid.ofRows
private theorem box5620_12_gram50_run0_eq : (box5620_12_gram49_left.bind (run row5620Orientation.signs 2 0xa2959261)) = box5620_12_gram50_run0 := by decide +kernel

private theorem box5620_12_gram50_run : box5620_12_gram49_left.bind (run row5620Orientation.signs 2 0xa2959261) = box5620_12_gram50_run0 :=
  box5620_12_gram50_run0_eq

private def box5620_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram50_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram50_left : Option (Grid 12) := box5620_12_gram50_leftRows.map Grid.ofRows
private theorem box5620_12_gram50_left_eq : splitChild? row5620Orientation.signs box5620_12_gram50_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram50_left := by decide +kernel

private def box5620_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram50_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram50_right : Option (Grid 12) := box5620_12_gram50_rightRows.map Grid.ofRows
private theorem box5620_12_gram50_right_eq : splitChild? row5620Orientation.signs box5620_12_gram50_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram50_right := by decide +kernel

private def box5620_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram50_left.bind (run row5620Orientation.signs 4 0x71637693a1939063))).map Grid.toRows)
private def box5620_12_gram51_run0 : Option (Grid 12) := box5620_12_gram51_run0Rows.map Grid.ofRows
private theorem box5620_12_gram51_run0_eq : (box5620_12_gram50_left.bind (run row5620Orientation.signs 4 0x71637693a1939063)) = box5620_12_gram51_run0 := by decide +kernel

private theorem box5620_12_gram51_run : box5620_12_gram50_left.bind (run row5620Orientation.signs 4 0x71637693a1939063) = box5620_12_gram51_run0 :=
  box5620_12_gram51_run0_eq

private def box5620_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram51_run0 0 0 7 9 (-151714803539834) false).map Grid.toRows)
private def box5620_12_gram51_left : Option (Grid 12) := box5620_12_gram51_leftRows.map Grid.ofRows
private theorem box5620_12_gram51_left_eq : splitChild? row5620Orientation.signs box5620_12_gram51_run0 0 0 7 9 (-151714803539834) false = box5620_12_gram51_left := by decide +kernel

private def box5620_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram51_run0 0 0 7 9 (-151714803539834) true).map Grid.toRows)
private def box5620_12_gram51_right : Option (Grid 12) := box5620_12_gram51_rightRows.map Grid.ofRows
private theorem box5620_12_gram51_right_eq : splitChild? row5620Orientation.signs box5620_12_gram51_run0 0 0 7 9 (-151714803539834) true = box5620_12_gram51_right := by decide +kernel

private def box5620_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram51_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a132a29121909063603292613210219090636032926132613210a1762190a697a3977693))).map Grid.toRows)
private def box5620_12_gram52_run0 : Option (Grid 12) := box5620_12_gram52_run0Rows.map Grid.ofRows
private theorem box5620_12_gram52_run0_eq : (box5620_12_gram51_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a132a29121909063603292613210219090636032926132613210a1762190a697a3977693)) = box5620_12_gram52_run0 := by decide +kernel

private def box5620_12_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram52_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a132a29121909063603292613210219090636032))).map Grid.toRows)
private def box5620_12_gram52_run8 : Option (Grid 12) := box5620_12_gram52_run8Rows.map Grid.ofRows
private theorem box5620_12_gram52_run8_eq : (box5620_12_gram52_run0.bind (run row5620Orientation.signs 8 0x3210a29595a2a132a29121909063603292613210219090636032)) = box5620_12_gram52_run8 := by decide +kernel

private def box5620_12_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram52_run8.bind (run row5620Orientation.signs 5 0x3210a29595a2a132a291))).map Grid.toRows)
private def box5620_12_gram52_run16 : Option (Grid 12) := box5620_12_gram52_run16Rows.map Grid.ofRows
private theorem box5620_12_gram52_run16_eq : (box5620_12_gram52_run8.bind (run row5620Orientation.signs 5 0x3210a29595a2a132a291)) = box5620_12_gram52_run16 := by decide +kernel

private theorem box5620_12_gram52_run : box5620_12_gram51_left.bind (run row5620Orientation.signs 21 0x3210a29595a2a132a29121909063603292613210219090636032926132613210a1762190a697a3977693) = box5620_12_gram52_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x3210a29595a2a132a29121909063603292613210219090636032926132613210a1762190a697a3977693 box5620_12_gram52_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x3210a29595a2a132a29121909063603292613210219090636032 box5620_12_gram52_run8_eq (box5620_12_gram52_run16_eq))

private def box5620_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram52_run16 0 0 1 9 (36832969534167) false).map Grid.toRows)
private def box5620_12_gram52_left : Option (Grid 12) := box5620_12_gram52_leftRows.map Grid.ofRows
private theorem box5620_12_gram52_left_eq : splitChild? row5620Orientation.signs box5620_12_gram52_run16 0 0 1 9 (36832969534167) false = box5620_12_gram52_left := by decide +kernel

private def box5620_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram52_run16 0 0 1 9 (36832969534167) true).map Grid.toRows)
private def box5620_12_gram52_right : Option (Grid 12) := box5620_12_gram52_rightRows.map Grid.ofRows
private theorem box5620_12_gram52_right_eq : splitChild? row5620Orientation.signs box5620_12_gram52_run16 0 0 1 9 (36832969534167) true = box5620_12_gram52_right := by decide +kernel

private def box5620_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram52_left.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190312190))).map Grid.toRows)
private def box5620_12_gram53_run0 : Option (Grid 12) := box5620_12_gram53_run0Rows.map Grid.ofRows
private theorem box5620_12_gram53_run0_eq : (box5620_12_gram52_left.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190312190)) = box5620_12_gram53_run0 := by decide +kernel

private def box5620_12_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram53_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a2))).map Grid.toRows)
private def box5620_12_gram53_run8 : Option (Grid 12) := box5620_12_gram53_run8Rows.map Grid.ofRows
private theorem box5620_12_gram53_run8_eq : (box5620_12_gram53_run0.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a2)) = box5620_12_gram53_run8 := by decide +kernel

private def box5620_12_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram53_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261))).map Grid.toRows)
private def box5620_12_gram53_run16 : Option (Grid 12) := box5620_12_gram53_run16Rows.map Grid.ofRows
private theorem box5620_12_gram53_run16_eq : (box5620_12_gram53_run8.bind (run row5620Orientation.signs 8 0x32a9a29792a5a295729395a2a2919261)) = box5620_12_gram53_run16 := by decide +kernel

private theorem box5620_12_gram53_run : box5620_12_gram52_left.bind (run row5620Orientation.signs 24 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190312190) = box5620_12_gram53_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190312190 box5620_12_gram53_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a2 box5620_12_gram53_run8_eq (box5620_12_gram53_run16_eq))

def box5620_12_gram53 : Tree 12 := .close 24 0x32a9a29792a5a295729395a2a2919261952121905120321072a951a9a29595a25062a1326032a2919261326190312190
private theorem box5620_12_gram53_checked : box5620_12_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram53_run (by decide +kernel)

private def box5620_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram52_right.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a291952121905120321065925062603292613261219051a9a19392619031))).map Grid.toRows)
private def box5620_12_gram54_run0 : Option (Grid 12) := box5620_12_gram54_run0Rows.map Grid.ofRows
private theorem box5620_12_gram54_run0_eq : (box5620_12_gram52_right.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a291952121905120321065925062603292613261219051a9a19392619031)) = box5620_12_gram54_run0 := by decide +kernel

private def box5620_12_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram54_run0.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a291952121905120321065925062))).map Grid.toRows)
private def box5620_12_gram54_run8 : Option (Grid 12) := box5620_12_gram54_run8Rows.map Grid.ofRows
private theorem box5620_12_gram54_run8_eq : (box5620_12_gram54_run0.bind (run row5620Orientation.signs 8 0x329692a59521512051a950626032a291952121905120321065925062)) = box5620_12_gram54_run8 := by decide +kernel

private def box5620_12_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram54_run8.bind (run row5620Orientation.signs 6 0x329692a59521512051a95062))).map Grid.toRows)
private def box5620_12_gram54_run16 : Option (Grid 12) := box5620_12_gram54_run16Rows.map Grid.ofRows
private theorem box5620_12_gram54_run16_eq : (box5620_12_gram54_run8.bind (run row5620Orientation.signs 6 0x329692a59521512051a95062)) = box5620_12_gram54_run16 := by decide +kernel

private theorem box5620_12_gram54_run : box5620_12_gram52_right.bind (run row5620Orientation.signs 22 0x329692a59521512051a950626032a291952121905120321065925062603292613261219051a9a19392619031) = box5620_12_gram54_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x329692a59521512051a950626032a291952121905120321065925062603292613261219051a9a19392619031 box5620_12_gram54_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x329692a59521512051a950626032a291952121905120321065925062 box5620_12_gram54_run8_eq (box5620_12_gram54_run16_eq))

def box5620_12_gram54 : Tree 12 := .close 22 0x329692a59521512051a950626032a291952121905120321065925062603292613261219051a9a19392619031
private theorem box5620_12_gram54_checked : box5620_12_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram54_run (by decide +kernel)

def box5620_12_gram52 : Tree 12 := .split 21 0x3210a29595a2a132a29121909063603292613210219090636032926132613210a1762190a697a3977693 1 9 (36832969534167) box5620_12_gram53 box5620_12_gram54
private theorem box5620_12_gram52_checked : box5620_12_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram52_run box5620_12_gram52_left_eq box5620_12_gram52_right_eq box5620_12_gram53_checked box5620_12_gram54_checked

private def box5620_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram51_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063603292613210a697a397769332612190))).map Grid.toRows)
private def box5620_12_gram55_run0 : Option (Grid 12) := box5620_12_gram55_run0Rows.map Grid.ofRows
private theorem box5620_12_gram55_run0_eq : (box5620_12_gram51_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063603292613210a697a397769332612190)) = box5620_12_gram55_run0 := by decide +kernel

private def box5620_12_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram55_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063))).map Grid.toRows)
private def box5620_12_gram55_run8 : Option (Grid 12) := box5620_12_gram55_run8Rows.map Grid.ofRows
private theorem box5620_12_gram55_run8_eq : (box5620_12_gram55_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063)) = box5620_12_gram55_run8 := by decide +kernel

private def box5620_12_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram55_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a291))).map Grid.toRows)
private def box5620_12_gram55_run16 : Option (Grid 12) := box5620_12_gram55_run16Rows.map Grid.ofRows
private theorem box5620_12_gram55_run16_eq : (box5620_12_gram55_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a291)) = box5620_12_gram55_run16 := by decide +kernel

private def box5620_12_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram55_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a2919261))).map Grid.toRows)
private def box5620_12_gram55_run24 : Option (Grid 12) := box5620_12_gram55_run24Rows.map Grid.ofRows
private theorem box5620_12_gram55_run24_eq : (box5620_12_gram55_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a2919261)) = box5620_12_gram55_run24 := by decide +kernel

private def box5620_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram55_run24.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a291))).map Grid.toRows)
private def box5620_12_gram55_run32 : Option (Grid 12) := box5620_12_gram55_run32Rows.map Grid.ofRows
private theorem box5620_12_gram55_run32_eq : (box5620_12_gram55_run24.bind (run row5620Orientation.signs 8 0xa29595a2a132a2913210a29595a2a132a291)) = box5620_12_gram55_run32 := by decide +kernel

private def box5620_12_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram55_run32.bind (run row5620Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5620_12_gram55_run40 : Option (Grid 12) := box5620_12_gram55_run40Rows.map Grid.ofRows
private theorem box5620_12_gram55_run40_eq : (box5620_12_gram55_run32.bind (run row5620Orientation.signs 1 0xa295)) = box5620_12_gram55_run40 := by decide +kernel

private theorem box5620_12_gram55_run : box5620_12_gram51_right.bind (run row5620Orientation.signs 41 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063603292613210a697a397769332612190) = box5620_12_gram55_run40 :=
  run_from_eq row5620Orientation.signs 8 33 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063603292613210a697a397769332612190 box5620_12_gram55_run0_eq (run_from_eq row5620Orientation.signs 8 25 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063 box5620_12_gram55_run8_eq (run_from_eq row5620Orientation.signs 8 17 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a291 box5620_12_gram55_run16_eq (run_from_eq row5620Orientation.signs 8 9 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a2919261 box5620_12_gram55_run24_eq (run_from_eq row5620Orientation.signs 8 1 0xa29595a2a132a2913210a29595a2a132a291 box5620_12_gram55_run32_eq (box5620_12_gram55_run40_eq)))))

private def box5620_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram55_run40 0 0 1 9 (36832969534167) false).map Grid.toRows)
private def box5620_12_gram55_left : Option (Grid 12) := box5620_12_gram55_leftRows.map Grid.ofRows
private theorem box5620_12_gram55_left_eq : splitChild? row5620Orientation.signs box5620_12_gram55_run40 0 0 1 9 (36832969534167) false = box5620_12_gram55_left := by decide +kernel

private def box5620_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram55_run40 0 0 1 9 (36832969534167) true).map Grid.toRows)
private def box5620_12_gram55_right : Option (Grid 12) := box5620_12_gram55_rightRows.map Grid.ofRows
private theorem box5620_12_gram55_right_eq : splitChild? row5620Orientation.signs box5620_12_gram55_run40 0 0 1 9 (36832969534167) true = box5620_12_gram55_right := by decide +kernel

private def box5620_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram55_left.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a2919261952121905120321051a95062a1326032a2919261326190312190))).map Grid.toRows)
private def box5620_12_gram56_run0 : Option (Grid 12) := box5620_12_gram56_run0Rows.map Grid.ofRows
private theorem box5620_12_gram56_run0_eq : (box5620_12_gram55_left.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a2919261952121905120321051a95062a1326032a2919261326190312190)) = box5620_12_gram56_run0 := by decide +kernel

private def box5620_12_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram56_run0.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a2919261952121905120321051a9))).map Grid.toRows)
private def box5620_12_gram56_run8 : Option (Grid 12) := box5620_12_gram56_run8Rows.map Grid.ofRows
private theorem box5620_12_gram56_run8_eq : (box5620_12_gram56_run0.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a2919261952121905120321051a9)) = box5620_12_gram56_run8 := by decide +kernel

private def box5620_12_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram56_run8.bind (run row5620Orientation.signs 3 0x32a992a5a295))).map Grid.toRows)
private def box5620_12_gram56_run16 : Option (Grid 12) := box5620_12_gram56_run16Rows.map Grid.ofRows
private theorem box5620_12_gram56_run16_eq : (box5620_12_gram56_run8.bind (run row5620Orientation.signs 3 0x32a992a5a295)) = box5620_12_gram56_run16 := by decide +kernel

private theorem box5620_12_gram56_run : box5620_12_gram55_left.bind (run row5620Orientation.signs 19 0x32a992a5a29595a2a2919261952121905120321051a95062a1326032a2919261326190312190) = box5620_12_gram56_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x32a992a5a29595a2a2919261952121905120321051a95062a1326032a2919261326190312190 box5620_12_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x32a992a5a29595a2a2919261952121905120321051a9 box5620_12_gram56_run8_eq (box5620_12_gram56_run16_eq))

def box5620_12_gram56 : Tree 12 := .close 19 0x32a992a5a29595a2a2919261952121905120321051a95062a1326032a2919261326190312190
private theorem box5620_12_gram56_checked : box5620_12_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram55_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram56_run (by decide +kernel)

private def box5620_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram55_right.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261219051a9a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_12_gram57_run0 : Option (Grid 12) := box5620_12_gram57_run0Rows.map Grid.ofRows
private theorem box5620_12_gram57_run0_eq : (box5620_12_gram55_right.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261219051a9a295a19395a2a29192619031)) = box5620_12_gram57_run0 := by decide +kernel

private def box5620_12_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram57_run0.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261))).map Grid.toRows)
private def box5620_12_gram57_run8 : Option (Grid 12) := box5620_12_gram57_run8Rows.map Grid.ofRows
private theorem box5620_12_gram57_run8_eq : (box5620_12_gram57_run0.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261)) = box5620_12_gram57_run8 := by decide +kernel

private def box5620_12_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram57_run8.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210))).map Grid.toRows)
private def box5620_12_gram57_run16 : Option (Grid 12) := box5620_12_gram57_run16Rows.map Grid.ofRows
private theorem box5620_12_gram57_run16_eq : (box5620_12_gram57_run8.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210)) = box5620_12_gram57_run16 := by decide +kernel

private def box5620_12_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram57_run16.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032))).map Grid.toRows)
private def box5620_12_gram57_run24 : Option (Grid 12) := box5620_12_gram57_run24Rows.map Grid.ofRows
private theorem box5620_12_gram57_run24_eq : (box5620_12_gram57_run16.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032)) = box5620_12_gram57_run24 := by decide +kernel

private def box5620_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram57_run24.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9))).map Grid.toRows)
private def box5620_12_gram57_run32 : Option (Grid 12) := box5620_12_gram57_run32Rows.map Grid.ofRows
private theorem box5620_12_gram57_run32_eq : (box5620_12_gram57_run24.bind (run row5620Orientation.signs 8 0x72a992a792a572a5a295729395a292619521759021305120321051a9)) = box5620_12_gram57_run32 := by decide +kernel

private def box5620_12_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram57_run32.bind (run row5620Orientation.signs 6 0x72a992a792a572a5a2957293))).map Grid.toRows)
private def box5620_12_gram57_run40 : Option (Grid 12) := box5620_12_gram57_run40Rows.map Grid.ofRows
private theorem box5620_12_gram57_run40_eq : (box5620_12_gram57_run32.bind (run row5620Orientation.signs 6 0x72a992a792a572a5a2957293)) = box5620_12_gram57_run40 := by decide +kernel

private theorem box5620_12_gram57_run : box5620_12_gram55_right.bind (run row5620Orientation.signs 46 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261219051a9a295a19395a2a29192619031) = box5620_12_gram57_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261219051a9a295a19395a2a29192619031 box5620_12_gram57_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261 box5620_12_gram57_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210 box5620_12_gram57_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032 box5620_12_gram57_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x72a992a792a572a5a295729395a292619521759021305120321051a9 box5620_12_gram57_run32_eq (box5620_12_gram57_run40_eq)))))

def box5620_12_gram57 : Tree 12 := .close 46 0x72a992a792a572a5a295729395a292619521759021305120321051a9a297329772a5a295729395a250626032a2919261326195217590219051203210a29595a2659250626032a29192613261219051a9a295a19395a2a29192619031
private theorem box5620_12_gram57_checked : box5620_12_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram57_run (by decide +kernel)

def box5620_12_gram55 : Tree 12 := .split 41 0xa29595a2a132a2913210a29595a2a132a2912190a295906395a2a1326032a291926121903210a295906395a2a1326032a29121903210926132612190a17671639063603292613210a697a397769332612190 1 9 (36832969534167) box5620_12_gram56 box5620_12_gram57
private theorem box5620_12_gram55_checked : box5620_12_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram55_run box5620_12_gram55_left_eq box5620_12_gram55_right_eq box5620_12_gram56_checked box5620_12_gram57_checked

def box5620_12_gram51 : Tree 12 := .split 4 0x71637693a1939063 7 9 (-151714803539834) box5620_12_gram52 box5620_12_gram55
private theorem box5620_12_gram51_checked : box5620_12_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram51_run box5620_12_gram51_left_eq box5620_12_gram51_right_eq box5620_12_gram52_checked box5620_12_gram55_checked

private def box5620_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram50_right.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a26592926190312130a39732967693a293a1939063))).map Grid.toRows)
private def box5620_12_gram58_run0 : Option (Grid 12) := box5620_12_gram58_run0Rows.map Grid.ofRows
private theorem box5620_12_gram58_run0_eq : (box5620_12_gram50_right.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a26592926190312130a39732967693a293a1939063)) = box5620_12_gram58_run0 := by decide +kernel

private def box5620_12_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram58_run0.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a265929261))).map Grid.toRows)
private def box5620_12_gram58_run8 : Option (Grid 12) := box5620_12_gram58_run8Rows.map Grid.ofRows
private theorem box5620_12_gram58_run8_eq : (box5620_12_gram58_run0.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a265929261)) = box5620_12_gram58_run8 := by decide +kernel

private def box5620_12_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram58_run8.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a132603292612130))).map Grid.toRows)
private def box5620_12_gram58_run16 : Option (Grid 12) := box5620_12_gram58_run16Rows.map Grid.ofRows
private theorem box5620_12_gram58_run16_eq : (box5620_12_gram58_run8.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a132603292612130)) = box5620_12_gram58_run16 := by decide +kernel

private def box5620_12_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram58_run16.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295))).map Grid.toRows)
private def box5620_12_gram58_run24 : Option (Grid 12) := box5620_12_gram58_run24Rows.map Grid.ofRows
private theorem box5620_12_gram58_run24_eq : (box5620_12_gram58_run16.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295)) = box5620_12_gram58_run24 := by decide +kernel

private def box5620_12_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram58_run24.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a13260329261))).map Grid.toRows)
private def box5620_12_gram58_run32 : Option (Grid 12) := box5620_12_gram58_run32Rows.map Grid.ofRows
private theorem box5620_12_gram58_run32_eq : (box5620_12_gram58_run24.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a13260329261)) = box5620_12_gram58_run32 := by decide +kernel

private def box5620_12_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram58_run32.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296))).map Grid.toRows)
private def box5620_12_gram58_run40 : Option (Grid 12) := box5620_12_gram58_run40Rows.map Grid.ofRows
private theorem box5620_12_gram58_run40_eq : (box5620_12_gram58_run32.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296)) = box5620_12_gram58_run40 := by decide +kernel

private def box5620_12_gram58_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram58_run40.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a2937293))).map Grid.toRows)
private def box5620_12_gram58_run48 : Option (Grid 12) := box5620_12_gram58_run48Rows.map Grid.ofRows
private theorem box5620_12_gram58_run48_eq : (box5620_12_gram58_run40.bind (run row5620Orientation.signs 8 0x763276212130321072a932a992a5a295a2937293)) = box5620_12_gram58_run48 := by decide +kernel

private def box5620_12_gram58_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram58_run48.bind (run row5620Orientation.signs 2 0x76327621))).map Grid.toRows)
private def box5620_12_gram58_run56 : Option (Grid 12) := box5620_12_gram58_run56Rows.map Grid.ofRows
private theorem box5620_12_gram58_run56_eq : (box5620_12_gram58_run48.bind (run row5620Orientation.signs 2 0x76327621)) = box5620_12_gram58_run56 := by decide +kernel

private theorem box5620_12_gram58_run : box5620_12_gram50_right.bind (run row5620Orientation.signs 58 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a26592926190312130a39732967693a293a1939063) = box5620_12_gram58_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a26592926190312130a39732967693a293a1939063 box5620_12_gram58_run0_eq (run_from_eq row5620Orientation.signs 8 42 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a265929261 box5620_12_gram58_run8_eq (run_from_eq row5620Orientation.signs 8 34 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a132603292612130 box5620_12_gram58_run16_eq (run_from_eq row5620Orientation.signs 8 26 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295 box5620_12_gram58_run24_eq (run_from_eq row5620Orientation.signs 8 18 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a13260329261 box5620_12_gram58_run32_eq (run_from_eq row5620Orientation.signs 8 10 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296 box5620_12_gram58_run40_eq (run_from_eq row5620Orientation.signs 8 2 0x763276212130321072a932a992a5a295a2937293 box5620_12_gram58_run48_eq (box5620_12_gram58_run56_eq)))))))

def box5620_12_gram58 : Tree 12 := .close 58 0x763276212130321072a932a992a5a295a293729395a29261952121305120321051a93296a176a295a29395a25062a132603292619521719021305120321051a93296a295a29395a265925062a13260329261213032103296a295a693a29395a26592926190312130a39732967693a293a1939063
private theorem box5620_12_gram58_checked : box5620_12_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram58_run (by decide +kernel)

def box5620_12_gram50 : Tree 12 := .split 2 0xa2959261 3 9 (-149302714259704) box5620_12_gram51 box5620_12_gram58
private theorem box5620_12_gram50_checked : box5620_12_gram50.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram50_run box5620_12_gram50_left_eq box5620_12_gram50_right_eq box5620_12_gram51_checked box5620_12_gram58_checked

private def box5620_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram49_right.bind (run row5620Orientation.signs 4 0x8031403181944391))).map Grid.toRows)
private def box5620_12_gram59_run0 : Option (Grid 12) := box5620_12_gram59_run0Rows.map Grid.ofRows
private theorem box5620_12_gram59_run0_eq : (box5620_12_gram49_right.bind (run row5620Orientation.signs 4 0x8031403181944391)) = box5620_12_gram59_run0 := by decide +kernel

private theorem box5620_12_gram59_run : box5620_12_gram49_right.bind (run row5620Orientation.signs 4 0x8031403181944391) = box5620_12_gram59_run0 :=
  box5620_12_gram59_run0_eq

private def box5620_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram59_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5620_12_gram59_left : Option (Grid 12) := box5620_12_gram59_leftRows.map Grid.ofRows
private theorem box5620_12_gram59_left_eq : splitChild? row5620Orientation.signs box5620_12_gram59_run0 0 0 3 9 (-149302714259704) false = box5620_12_gram59_left := by decide +kernel

private def box5620_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram59_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5620_12_gram59_right : Option (Grid 12) := box5620_12_gram59_rightRows.map Grid.ofRows
private theorem box5620_12_gram59_right_eq : splitChild? row5620Orientation.signs box5620_12_gram59_run0 0 0 3 9 (-149302714259704) true = box5620_12_gram59_right := by decide +kernel

private def box5620_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram59_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031))).map Grid.toRows)
private def box5620_12_gram60_run0 : Option (Grid 12) := box5620_12_gram60_run0Rows.map Grid.ofRows
private theorem box5620_12_gram60_run0_eq : (box5620_12_gram59_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031)) = box5620_12_gram60_run0 := by decide +kernel

private def box5620_12_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram60_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291))).map Grid.toRows)
private def box5620_12_gram60_run8 : Option (Grid 12) := box5620_12_gram60_run8Rows.map Grid.ofRows
private theorem box5620_12_gram60_run8_eq : (box5620_12_gram60_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291)) = box5620_12_gram60_run8 := by decide +kernel

private def box5620_12_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram60_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291))).map Grid.toRows)
private def box5620_12_gram60_run16 : Option (Grid 12) := box5620_12_gram60_run16Rows.map Grid.ofRows
private theorem box5620_12_gram60_run16_eq : (box5620_12_gram60_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984132408130839632969286829481944283408380628291)) = box5620_12_gram60_run16 := by decide +kernel

private def box5620_12_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram60_run16.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396))).map Grid.toRows)
private def box5620_12_gram60_run24 : Option (Grid 12) := box5620_12_gram60_run24Rows.map Grid.ofRows
private theorem box5620_12_gram60_run24_eq : (box5620_12_gram60_run16.bind (run row5620Orientation.signs 8 0x312032969286219442839841324081308396)) = box5620_12_gram60_run24 := by decide +kernel

private def box5620_12_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram60_run24.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_12_gram60_run32 : Option (Grid 12) := box5620_12_gram60_run32Rows.map Grid.ofRows
private theorem box5620_12_gram60_run32_eq : (box5620_12_gram60_run24.bind (run row5620Orientation.signs 1 0x3120)) = box5620_12_gram60_run32 := by decide +kernel

private theorem box5620_12_gram60_run : box5620_12_gram59_left.bind (run row5620Orientation.signs 33 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031) = box5620_12_gram60_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031 box5620_12_gram60_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398413240813083963296928682948194428340838062829142919841429081303210804380628291 box5620_12_gram60_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984132408130839632969286829481944283408380628291 box5620_12_gram60_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841324081308396 box5620_12_gram60_run24_eq (box5620_12_gram60_run32_eq))))

def box5620_12_gram60 : Tree 12 := .close 33 0x312032969286219442839841324081308396329692868294819442834083806282914291984142908130321080438062829140912190839681949063984343919031
private theorem box5620_12_gram60_checked : box5620_12_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram59_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram60_run (by decide +kernel)

private def box5620_12_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram59_right.bind (run row5620Orientation.signs 8 0x816250626032321021303210829321303210429021303296a1939063))).map Grid.toRows)
private def box5620_12_gram61_run0 : Option (Grid 12) := box5620_12_gram61_run0Rows.map Grid.ofRows
private theorem box5620_12_gram61_run0_eq : (box5620_12_gram59_right.bind (run row5620Orientation.signs 8 0x816250626032321021303210829321303210429021303296a1939063)) = box5620_12_gram61_run0 := by decide +kernel

private def box5620_12_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram61_run0.bind (run row5620Orientation.signs 6 0x816250626032321021303210))).map Grid.toRows)
private def box5620_12_gram61_run8 : Option (Grid 12) := box5620_12_gram61_run8Rows.map Grid.ofRows
private theorem box5620_12_gram61_run8_eq : (box5620_12_gram61_run0.bind (run row5620Orientation.signs 6 0x816250626032321021303210)) = box5620_12_gram61_run8 := by decide +kernel

private theorem box5620_12_gram61_run : box5620_12_gram59_right.bind (run row5620Orientation.signs 14 0x816250626032321021303210829321303210429021303296a1939063) = box5620_12_gram61_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x816250626032321021303210829321303210429021303296a1939063 box5620_12_gram61_run0_eq (box5620_12_gram61_run8_eq)

private def box5620_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram61_run8 0 0 7 9 (-151714803539834) false).map Grid.toRows)
private def box5620_12_gram61_left : Option (Grid 12) := box5620_12_gram61_leftRows.map Grid.ofRows
private theorem box5620_12_gram61_left_eq : splitChild? row5620Orientation.signs box5620_12_gram61_run8 0 0 7 9 (-151714803539834) false = box5620_12_gram61_left := by decide +kernel

private def box5620_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram61_run8 0 0 7 9 (-151714803539834) true).map Grid.toRows)
private def box5620_12_gram61_right : Option (Grid 12) := box5620_12_gram61_rightRows.map Grid.ofRows
private theorem box5620_12_gram61_right_eq : splitChild? row5620Orientation.signs box5620_12_gram61_run8 0 0 7 9 (-151714803539834) true = box5620_12_gram61_right := by decide +kernel

private def box5620_12_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram61_left.bind (run row5620Orientation.signs 5 0xa29595a2a295a293a397))).map Grid.toRows)
private def box5620_12_gram62_run0 : Option (Grid 12) := box5620_12_gram62_run0Rows.map Grid.ofRows
private theorem box5620_12_gram62_run0_eq : (box5620_12_gram61_left.bind (run row5620Orientation.signs 5 0xa29595a2a295a293a397)) = box5620_12_gram62_run0 := by decide +kernel

private theorem box5620_12_gram62_run : box5620_12_gram61_left.bind (run row5620Orientation.signs 5 0xa29595a2a295a293a397) = box5620_12_gram62_run0 :=
  box5620_12_gram62_run0_eq

private def box5620_12_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram62_run0 0 0 1 9 (57322585633585) false).map Grid.toRows)
private def box5620_12_gram62_left : Option (Grid 12) := box5620_12_gram62_leftRows.map Grid.ofRows
private theorem box5620_12_gram62_left_eq : splitChild? row5620Orientation.signs box5620_12_gram62_run0 0 0 1 9 (57322585633585) false = box5620_12_gram62_left := by decide +kernel

private def box5620_12_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram62_run0 0 0 1 9 (57322585633585) true).map Grid.toRows)
private def box5620_12_gram62_right : Option (Grid 12) := box5620_12_gram62_rightRows.map Grid.ofRows
private theorem box5620_12_gram62_right_eq : splitChild? row5620Orientation.signs box5620_12_gram62_run0 0 0 1 9 (57322585633585) true = box5620_12_gram62_right := by decide +kernel

private def box5620_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram62_left.bind (run row5620Orientation.signs 2 0x80628291))).map Grid.toRows)
private def box5620_12_gram63_run0 : Option (Grid 12) := box5620_12_gram63_run0Rows.map Grid.ofRows
private theorem box5620_12_gram63_run0_eq : (box5620_12_gram62_left.bind (run row5620Orientation.signs 2 0x80628291)) = box5620_12_gram63_run0 := by decide +kernel

private theorem box5620_12_gram63_run : box5620_12_gram62_left.bind (run row5620Orientation.signs 2 0x80628291) = box5620_12_gram63_run0 :=
  box5620_12_gram63_run0_eq

private def box5620_12_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram63_run0 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram63_left : Option (Grid 12) := box5620_12_gram63_leftRows.map Grid.ofRows
private theorem box5620_12_gram63_left_eq : splitChild? row5620Orientation.signs box5620_12_gram63_run0 0 0 3 9 (-139421408314881) false = box5620_12_gram63_left := by decide +kernel

private def box5620_12_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram63_run0 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram63_right : Option (Grid 12) := box5620_12_gram63_rightRows.map Grid.ofRows
private theorem box5620_12_gram63_right_eq : splitChild? row5620Orientation.signs box5620_12_gram63_run0 0 0 3 9 (-139421408314881) true = box5620_12_gram63_right := by decide +kernel

private def box5620_12_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram63_left.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693a293a193906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram64_run0 : Option (Grid 12) := box5620_12_gram64_run0Rows.map Grid.ofRows
private theorem box5620_12_gram64_run0_eq : (box5620_12_gram63_left.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693a293a193906398438043439140919031)) = box5620_12_gram64_run0 := by decide +kernel

private def box5620_12_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram64_run0.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693))).map Grid.toRows)
private def box5620_12_gram64_run8 : Option (Grid 12) := box5620_12_gram64_run8Rows.map Grid.ofRows
private theorem box5620_12_gram64_run8_eq : (box5620_12_gram64_run0.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693)) = box5620_12_gram64_run8 := by decide +kernel

private def box5620_12_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram64_run8.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a29841))).map Grid.toRows)
private def box5620_12_gram64_run16 : Option (Grid 12) := box5620_12_gram64_run16Rows.map Grid.ofRows
private theorem box5620_12_gram64_run16_eq : (box5620_12_gram64_run8.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a29841)) = box5620_12_gram64_run16 := by decide +kernel

private def box5620_12_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram64_run16.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a02190))).map Grid.toRows)
private def box5620_12_gram64_run24 : Option (Grid 12) := box5620_12_gram64_run24Rows.map Grid.ofRows
private theorem box5620_12_gram64_run24_eq : (box5620_12_gram64_run16.bind (run row5620Orientation.signs 8 0x32a992a5a29595a2a291952151a02190)) = box5620_12_gram64_run24 := by decide +kernel

private theorem box5620_12_gram64_run : box5620_12_gram63_left.bind (run row5620Orientation.signs 32 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693a293a193906398438043439140919031) = box5620_12_gram64_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693a293a193906398438043439140919031 box5620_12_gram64_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693 box5620_12_gram64_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a29841 box5620_12_gram64_run16_eq (box5620_12_gram64_run24_eq)))

def box5620_12_gram64 : Tree 12 := .close 32 0x32a992a5a29595a2a291952151a0219032109286a176a2957163a06395a298412190813051a9a697a397839681947693a293a193906398438043439140919031
private theorem box5620_12_gram64_checked : box5620_12_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram63_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram64_run (by decide +kernel)

private def box5620_12_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram63_right.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697a39732967693a2936193609390639031))).map Grid.toRows)
private def box5620_12_gram65_run0 : Option (Grid 12) := box5620_12_gram65_run0Rows.map Grid.ofRows
private theorem box5620_12_gram65_run0_eq : (box5620_12_gram63_right.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697a39732967693a2936193609390639031)) = box5620_12_gram65_run0 := by decide +kernel

private def box5620_12_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram65_run0.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697))).map Grid.toRows)
private def box5620_12_gram65_run8 : Option (Grid 12) := box5620_12_gram65_run8Rows.map Grid.ofRows
private theorem box5620_12_gram65_run8_eq : (box5620_12_gram65_run0.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697)) = box5620_12_gram65_run8 := by decide +kernel

private def box5620_12_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram65_run8.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193))).map Grid.toRows)
private def box5620_12_gram65_run16 : Option (Grid 12) := box5620_12_gram65_run16Rows.map Grid.ofRows
private theorem box5620_12_gram65_run16_eq : (box5620_12_gram65_run8.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193)) = box5620_12_gram65_run16 := by decide +kernel

private def box5620_12_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram65_run16.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a0))).map Grid.toRows)
private def box5620_12_gram65_run24 : Option (Grid 12) := box5620_12_gram65_run24Rows.map Grid.ofRows
private theorem box5620_12_gram65_run24_eq : (box5620_12_gram65_run16.bind (run row5620Orientation.signs 8 0x219595a353a251a25362a152a291329192619521652151a0)) = box5620_12_gram65_run24 := by decide +kernel

private def box5620_12_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram65_run24.bind (run row5620Orientation.signs 4 0x219595a353a251a2))).map Grid.toRows)
private def box5620_12_gram65_run32 : Option (Grid 12) := box5620_12_gram65_run32Rows.map Grid.ofRows
private theorem box5620_12_gram65_run32_eq : (box5620_12_gram65_run24.bind (run row5620Orientation.signs 4 0x219595a353a251a2)) = box5620_12_gram65_run32 := by decide +kernel

private theorem box5620_12_gram65_run : box5620_12_gram63_right.bind (run row5620Orientation.signs 36 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697a39732967693a2936193609390639031) = box5620_12_gram65_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697a39732967693a2936193609390639031 box5620_12_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697 box5620_12_gram65_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193 box5620_12_gram65_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x219595a353a251a25362a152a291329192619521652151a0 box5620_12_gram65_run24_eq (box5620_12_gram65_run32_eq))))

def box5620_12_gram65 : Tree 12 := .close 36 0x219595a353a251a25362a152a291329192619521652151a02130321053a951a950a9a176a2957193a06395a25062a132603271902130a697a39732967693a2936193609390639031
private theorem box5620_12_gram65_checked : box5620_12_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram63_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram65_run (by decide +kernel)

def box5620_12_gram63 : Tree 12 := .split 2 0x80628291 3 9 (-139421408314881) box5620_12_gram64 box5620_12_gram65
private theorem box5620_12_gram63_checked : box5620_12_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram62_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram63_run box5620_12_gram63_left_eq box5620_12_gram63_right_eq box5620_12_gram64_checked box5620_12_gram65_checked

private def box5620_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram62_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram66_run0 : Option (Grid 12) := box5620_12_gram66_run0Rows.map Grid.ofRows
private theorem box5620_12_gram66_run0_eq : (box5620_12_gram62_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031)) = box5620_12_gram66_run0 := by decide +kernel

private def box5620_12_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram66_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043))).map Grid.toRows)
private def box5620_12_gram66_run8 : Option (Grid 12) := box5620_12_gram66_run8Rows.map Grid.ofRows
private theorem box5620_12_gram66_run8_eq : (box5620_12_gram66_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043)) = box5620_12_gram66_run8 := by decide +kernel

private def box5620_12_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram66_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031))).map Grid.toRows)
private def box5620_12_gram66_run16 : Option (Grid 12) := box5620_12_gram66_run16Rows.map Grid.ofRows
private theorem box5620_12_gram66_run16_eq : (box5620_12_gram66_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031)) = box5620_12_gram66_run16 := by decide +kernel

private def box5620_12_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram66_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194))).map Grid.toRows)
private def box5620_12_gram66_run24 : Option (Grid 12) := box5620_12_gram66_run24Rows.map Grid.ofRows
private theorem box5620_12_gram66_run24_eq : (box5620_12_gram66_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194)) = box5620_12_gram66_run24 := by decide +kernel

private def box5620_12_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram66_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram66_run32 : Option (Grid 12) := box5620_12_gram66_run32Rows.map Grid.ofRows
private theorem box5620_12_gram66_run32_eq : (box5620_12_gram66_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram66_run32 := by decide +kernel

private theorem box5620_12_gram66_run : box5620_12_gram62_right.bind (run row5620Orientation.signs 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031) = box5620_12_gram66_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031 box5620_12_gram66_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043 box5620_12_gram66_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841813021303210839632969286819421944283806298328291429198418031 box5620_12_gram66_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198418130213032108396329692868194 box5620_12_gram66_run24_eq (box5620_12_gram66_run32_eq))))

def box5620_12_gram66 : Tree 12 := .close 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram66_checked : box5620_12_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram62_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram66_run (by decide +kernel)

def box5620_12_gram62 : Tree 12 := .split 5 0xa29595a2a295a293a397 1 9 (57322585633585) box5620_12_gram63 box5620_12_gram66
private theorem box5620_12_gram62_checked : box5620_12_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram61_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram62_run box5620_12_gram62_left_eq box5620_12_gram62_right_eq box5620_12_gram63_checked box5620_12_gram66_checked

private def box5620_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram61_right.bind (run row5620Orientation.signs 8 0x95a2a132a29595a2a29595a2a295a293a063a697a3977693))).map Grid.toRows)
private def box5620_12_gram67_run0 : Option (Grid 12) := box5620_12_gram67_run0Rows.map Grid.ofRows
private theorem box5620_12_gram67_run0_eq : (box5620_12_gram61_right.bind (run row5620Orientation.signs 8 0x95a2a132a29595a2a29595a2a295a293a063a697a3977693)) = box5620_12_gram67_run0 := by decide +kernel

private def box5620_12_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram67_run0.bind (run row5620Orientation.signs 4 0x95a2a132a29595a2))).map Grid.toRows)
private def box5620_12_gram67_run8 : Option (Grid 12) := box5620_12_gram67_run8Rows.map Grid.ofRows
private theorem box5620_12_gram67_run8_eq : (box5620_12_gram67_run0.bind (run row5620Orientation.signs 4 0x95a2a132a29595a2)) = box5620_12_gram67_run8 := by decide +kernel

private theorem box5620_12_gram67_run : box5620_12_gram61_right.bind (run row5620Orientation.signs 12 0x95a2a132a29595a2a29595a2a295a293a063a697a3977693) = box5620_12_gram67_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0x95a2a132a29595a2a29595a2a295a293a063a697a3977693 box5620_12_gram67_run0_eq (box5620_12_gram67_run8_eq)

private def box5620_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram67_run8 0 0 1 9 (57322585633585) false).map Grid.toRows)
private def box5620_12_gram67_left : Option (Grid 12) := box5620_12_gram67_leftRows.map Grid.ofRows
private theorem box5620_12_gram67_left_eq : splitChild? row5620Orientation.signs box5620_12_gram67_run8 0 0 1 9 (57322585633585) false = box5620_12_gram67_left := by decide +kernel

private def box5620_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram67_run8 0 0 1 9 (57322585633585) true).map Grid.toRows)
private def box5620_12_gram67_right : Option (Grid 12) := box5620_12_gram67_rightRows.map Grid.ofRows
private theorem box5620_12_gram67_right_eq : splitChild? row5620Orientation.signs box5620_12_gram67_run8 0 0 1 9 (57322585633585) true = box5620_12_gram67_right := by decide +kernel

private def box5620_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram67_left.bind (run row5620Orientation.signs 5 0x80628291819498328291))).map Grid.toRows)
private def box5620_12_gram68_run0 : Option (Grid 12) := box5620_12_gram68_run0Rows.map Grid.ofRows
private theorem box5620_12_gram68_run0_eq : (box5620_12_gram67_left.bind (run row5620Orientation.signs 5 0x80628291819498328291)) = box5620_12_gram68_run0 := by decide +kernel

private theorem box5620_12_gram68_run : box5620_12_gram67_left.bind (run row5620Orientation.signs 5 0x80628291819498328291) = box5620_12_gram68_run0 :=
  box5620_12_gram68_run0_eq

private def box5620_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram68_run0 0 0 3 9 (-139421408314881) false).map Grid.toRows)
private def box5620_12_gram68_left : Option (Grid 12) := box5620_12_gram68_leftRows.map Grid.ofRows
private theorem box5620_12_gram68_left_eq : splitChild? row5620Orientation.signs box5620_12_gram68_run0 0 0 3 9 (-139421408314881) false = box5620_12_gram68_left := by decide +kernel

private def box5620_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_12_gram68_run0 0 0 3 9 (-139421408314881) true).map Grid.toRows)
private def box5620_12_gram68_right : Option (Grid 12) := box5620_12_gram68_rightRows.map Grid.ofRows
private theorem box5620_12_gram68_right_eq : splitChild? row5620Orientation.signs box5620_12_gram68_run0 0 0 3 9 (-139421408314881) true = box5620_12_gram68_right := by decide +kernel

private def box5620_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram68_left.bind (run row5620Orientation.signs 8 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a397839681947693a193906398438043439140919031))).map Grid.toRows)
private def box5620_12_gram69_run0 : Option (Grid 12) := box5620_12_gram69_run0Rows.map Grid.ofRows
private theorem box5620_12_gram69_run0_eq : (box5620_12_gram68_left.bind (run row5620Orientation.signs 8 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a397839681947693a193906398438043439140919031)) = box5620_12_gram69_run0 := by decide +kernel

private def box5620_12_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram69_run0.bind (run row5620Orientation.signs 8 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a39783968194))).map Grid.toRows)
private def box5620_12_gram69_run8 : Option (Grid 12) := box5620_12_gram69_run8Rows.map Grid.ofRows
private theorem box5620_12_gram69_run8_eq : (box5620_12_gram69_run0.bind (run row5620Orientation.signs 8 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a39783968194)) = box5620_12_gram69_run8 := by decide +kernel

private def box5620_12_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram69_run8.bind (run row5620Orientation.signs 8 0x329692a5a291952151a021909286a1767163))).map Grid.toRows)
private def box5620_12_gram69_run16 : Option (Grid 12) := box5620_12_gram69_run16Rows.map Grid.ofRows
private theorem box5620_12_gram69_run16_eq : (box5620_12_gram69_run8.bind (run row5620Orientation.signs 8 0x329692a5a291952151a021909286a1767163)) = box5620_12_gram69_run16 := by decide +kernel

private def box5620_12_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram69_run16.bind (run row5620Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5620_12_gram69_run24 : Option (Grid 12) := box5620_12_gram69_run24Rows.map Grid.ofRows
private theorem box5620_12_gram69_run24_eq : (box5620_12_gram69_run16.bind (run row5620Orientation.signs 1 0x3296)) = box5620_12_gram69_run24 := by decide +kernel

private theorem box5620_12_gram69_run : box5620_12_gram68_left.bind (run row5620Orientation.signs 25 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a397839681947693a193906398438043439140919031) = box5620_12_gram69_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a397839681947693a193906398438043439140919031 box5620_12_gram69_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a39783968194 box5620_12_gram69_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x329692a5a291952151a021909286a1767163 box5620_12_gram69_run16_eq (box5620_12_gram69_run24_eq)))

def box5620_12_gram69 : Tree 12 := .close 25 0x329692a5a291952151a021909286a1767163a0639841813051a9a697a397839681947693a193906398438043439140919031
private theorem box5620_12_gram69_checked : box5620_12_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram68_left = true :=
  Tree.checkToFrom_close_eq box5620_12_gram69_run (by decide +kernel)

private def box5620_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram68_right.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130a697a397329676936193609390639031))).map Grid.toRows)
private def box5620_12_gram70_run0 : Option (Grid 12) := box5620_12_gram70_run0Rows.map Grid.ofRows
private theorem box5620_12_gram70_run0_eq : (box5620_12_gram68_right.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130a697a397329676936193609390639031)) = box5620_12_gram70_run0 := by decide +kernel

private def box5620_12_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram70_run0.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130))).map Grid.toRows)
private def box5620_12_gram70_run8 : Option (Grid 12) := box5620_12_gram70_run8Rows.map Grid.ofRows
private theorem box5620_12_gram70_run8_eq : (box5620_12_gram70_run0.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130)) = box5620_12_gram70_run8 := by decide +kernel

private def box5620_12_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram70_run8.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a063))).map Grid.toRows)
private def box5620_12_gram70_run16 : Option (Grid 12) := box5620_12_gram70_run16Rows.map Grid.ofRows
private theorem box5620_12_gram70_run16_eq : (box5620_12_gram70_run8.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a063)) = box5620_12_gram70_run16 := by decide +kernel

private def box5620_12_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram70_run16.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a9))).map Grid.toRows)
private def box5620_12_gram70_run24 : Option (Grid 12) := box5620_12_gram70_run24Rows.map Grid.ofRows
private theorem box5620_12_gram70_run24_eq : (box5620_12_gram70_run16.bind (run row5620Orientation.signs 8 0x95a353a25362a29192619521652151a02130321053a951a9)) = box5620_12_gram70_run24 := by decide +kernel

private def box5620_12_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram70_run24.bind (run row5620Orientation.signs 4 0x95a353a25362a291))).map Grid.toRows)
private def box5620_12_gram70_run32 : Option (Grid 12) := box5620_12_gram70_run32Rows.map Grid.ofRows
private theorem box5620_12_gram70_run32_eq : (box5620_12_gram70_run24.bind (run row5620Orientation.signs 4 0x95a353a25362a291)) = box5620_12_gram70_run32 := by decide +kernel

private theorem box5620_12_gram70_run : box5620_12_gram68_right.bind (run row5620Orientation.signs 36 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130a697a397329676936193609390639031) = box5620_12_gram70_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130a697a397329676936193609390639031 box5620_12_gram70_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130 box5620_12_gram70_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a063 box5620_12_gram70_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x95a353a25362a29192619521652151a02130321053a951a9 box5620_12_gram70_run24_eq (box5620_12_gram70_run32_eq))))

def box5620_12_gram70 : Tree 12 := .close 36 0x95a353a25362a29192619521652151a02130321053a951a93297a17672a5a295a29372937193a06395a2a132a29192617590a19071902130a697a397329676936193609390639031
private theorem box5620_12_gram70_checked : box5620_12_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram68_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram70_run (by decide +kernel)

def box5620_12_gram68 : Tree 12 := .split 5 0x80628291819498328291 3 9 (-139421408314881) box5620_12_gram69 box5620_12_gram70
private theorem box5620_12_gram68_checked : box5620_12_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram67_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram68_run box5620_12_gram68_left_eq box5620_12_gram68_right_eq box5620_12_gram69_checked box5620_12_gram70_checked

private def box5620_12_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram67_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_12_gram71_run0 : Option (Grid 12) := box5620_12_gram71_run0Rows.map Grid.ofRows
private theorem box5620_12_gram71_run0_eq : (box5620_12_gram67_right.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031)) = box5620_12_gram71_run0 := by decide +kernel

private def box5620_12_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram71_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043))).map Grid.toRows)
private def box5620_12_gram71_run8 : Option (Grid 12) := box5620_12_gram71_run8Rows.map Grid.ofRows
private theorem box5620_12_gram71_run8_eq : (box5620_12_gram71_run0.bind (run row5620Orientation.signs 8 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043)) = box5620_12_gram71_run8 := by decide +kernel

private def box5620_12_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram71_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031))).map Grid.toRows)
private def box5620_12_gram71_run16 : Option (Grid 12) := box5620_12_gram71_run16Rows.map Grid.ofRows
private theorem box5620_12_gram71_run16_eq : (box5620_12_gram71_run8.bind (run row5620Orientation.signs 8 0x92819841813021303210839632969286819421944283806298328291429198418031)) = box5620_12_gram71_run16 := by decide +kernel

private def box5620_12_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram71_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194))).map Grid.toRows)
private def box5620_12_gram71_run24 : Option (Grid 12) := box5620_12_gram71_run24Rows.map Grid.ofRows
private theorem box5620_12_gram71_run24_eq : (box5620_12_gram71_run16.bind (run row5620Orientation.signs 8 0x928198418130213032108396329692868194)) = box5620_12_gram71_run24 := by decide +kernel

private def box5620_12_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_12_gram71_run24.bind (run row5620Orientation.signs 1 0x9281))).map Grid.toRows)
private def box5620_12_gram71_run32 : Option (Grid 12) := box5620_12_gram71_run32Rows.map Grid.ofRows
private theorem box5620_12_gram71_run32_eq : (box5620_12_gram71_run24.bind (run row5620Orientation.signs 1 0x9281)) = box5620_12_gram71_run32 := by decide +kernel

private theorem box5620_12_gram71_run : box5620_12_gram67_right.bind (run row5620Orientation.signs 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031) = box5620_12_gram71_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031 box5620_12_gram71_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9281984181302130321083963296928681942194428380629832829142919841803142308130213083963296928681948043 box5620_12_gram71_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x92819841813021303210839632969286819421944283806298328291429198418031 box5620_12_gram71_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x928198418130213032108396329692868194 box5620_12_gram71_run24_eq (box5620_12_gram71_run32_eq))))

def box5620_12_gram71 : Tree 12 := .close 33 0x928198418130213032108396329692868194219442838062983282914291984180314230813021308396329692868194804380629832439182918091409198419031
private theorem box5620_12_gram71_checked : box5620_12_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box5620_12_gram71_run (by decide +kernel)

def box5620_12_gram67 : Tree 12 := .split 12 0x95a2a132a29595a2a29595a2a295a293a063a697a3977693 1 9 (57322585633585) box5620_12_gram68 box5620_12_gram71
private theorem box5620_12_gram67_checked : box5620_12_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram61_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram67_run box5620_12_gram67_left_eq box5620_12_gram67_right_eq box5620_12_gram68_checked box5620_12_gram71_checked

def box5620_12_gram61 : Tree 12 := .split 14 0x816250626032321021303210829321303210429021303296a1939063 7 9 (-151714803539834) box5620_12_gram62 box5620_12_gram67
private theorem box5620_12_gram61_checked : box5620_12_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram59_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram61_run box5620_12_gram61_left_eq box5620_12_gram61_right_eq box5620_12_gram62_checked box5620_12_gram67_checked

def box5620_12_gram59 : Tree 12 := .split 4 0x8031403181944391 3 9 (-149302714259704) box5620_12_gram60 box5620_12_gram61
private theorem box5620_12_gram59_checked : box5620_12_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box5620_12_gram59_run box5620_12_gram59_left_eq box5620_12_gram59_right_eq box5620_12_gram60_checked box5620_12_gram61_checked

def box5620_12_gram49 : Tree 12 := .split 1 0xa397 1 9 (47077777583876) box5620_12_gram50 box5620_12_gram59
theorem box5620_12_gram49_checked : box5620_12_gram49.checkToFrom row5620Orientation.signs (fun _ => false) box5620_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box5620_12_gram49_run box5620_12_gram49_left_eq box5620_12_gram49_right_eq box5620_12_gram50_checked box5620_12_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

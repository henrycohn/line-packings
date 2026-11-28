module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box10.Bounds

/-! # Gram checks for row 5620 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram50_left.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_10_gram51_run0 : Option (Grid 12) := box5620_10_gram51_run0Rows.map Grid.ofRows
private theorem box5620_10_gram51_run0_eq : (box5620_10_gram50_left.bind (run row5620Orientation.signs 1 0xa397)) = box5620_10_gram51_run0 := by decide +kernel

private theorem box5620_10_gram51_run : box5620_10_gram50_left.bind (run row5620Orientation.signs 1 0xa397) = box5620_10_gram51_run0 :=
  box5620_10_gram51_run0_eq

private def box5620_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram51_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5620_10_gram51_left : Option (Grid 12) := box5620_10_gram51_leftRows.map Grid.ofRows
private theorem box5620_10_gram51_left_eq : splitChild? row5620Orientation.signs box5620_10_gram51_run0 0 0 1 9 (45260457447350) false = box5620_10_gram51_left := by decide +kernel

private def box5620_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram51_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5620_10_gram51_right : Option (Grid 12) := box5620_10_gram51_rightRows.map Grid.ofRows
private theorem box5620_10_gram51_right_eq : splitChild? row5620Orientation.signs box5620_10_gram51_run0 0 0 1 9 (45260457447350) true = box5620_10_gram51_right := by decide +kernel

private def box5620_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram51_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a24031439192617190))).map Grid.toRows)
private def box5620_10_gram52_run0 : Option (Grid 12) := box5620_10_gram52_run0Rows.map Grid.ofRows
private theorem box5620_10_gram52_run0_eq : (box5620_10_gram51_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a24031439192617190)) = box5620_10_gram52_run0 := by decide +kernel

private def box5620_10_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram52_run0.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_10_gram52_run8 : Option (Grid 12) := box5620_10_gram52_run8Rows.map Grid.ofRows
private theorem box5620_10_gram52_run8_eq : (box5620_10_gram52_run0.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_10_gram52_run8 := by decide +kernel

private theorem box5620_10_gram52_run : box5620_10_gram51_left.bind (run row5620Orientation.signs 10 0xa29595a2a29595a2a29595a24031439192617190) = box5620_10_gram52_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa29595a2a29595a2a29595a24031439192617190 box5620_10_gram52_run0_eq (box5620_10_gram52_run8_eq)

private def box5620_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram52_run8 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram52_left : Option (Grid 12) := box5620_10_gram52_leftRows.map Grid.ofRows
private theorem box5620_10_gram52_left_eq : splitChild? row5620Orientation.signs box5620_10_gram52_run8 0 0 3 9 (-148663832876677) false = box5620_10_gram52_left := by decide +kernel

private def box5620_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram52_run8 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram52_right : Option (Grid 12) := box5620_10_gram52_rightRows.map Grid.ofRows
private theorem box5620_10_gram52_right_eq : splitChild? row5620Orientation.signs box5620_10_gram52_run8 0 0 3 9 (-148663832876677) true = box5620_10_gram52_right := by decide +kernel

private def box5620_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram52_left.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a291926132613210a17671632190a6977693a1939063))).map Grid.toRows)
private def box5620_10_gram53_run0 : Option (Grid 12) := box5620_10_gram53_run0Rows.map Grid.ofRows
private theorem box5620_10_gram53_run0_eq : (box5620_10_gram52_left.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a291926132613210a17671632190a6977693a1939063)) = box5620_10_gram53_run0 := by decide +kernel

private def box5620_10_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram53_run0.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a29192613261))).map Grid.toRows)
private def box5620_10_gram53_run8 : Option (Grid 12) := box5620_10_gram53_run8Rows.map Grid.ofRows
private theorem box5620_10_gram53_run8_eq : (box5620_10_gram53_run0.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a29192613261)) = box5620_10_gram53_run8 := by decide +kernel

private def box5620_10_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram53_run8.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190))).map Grid.toRows)
private def box5620_10_gram53_run16 : Option (Grid 12) := box5620_10_gram53_run16Rows.map Grid.ofRows
private theorem box5620_10_gram53_run16_eq : (box5620_10_gram53_run8.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190)) = box5620_10_gram53_run16 := by decide +kernel

private def box5620_10_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram53_run16.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a2959063))).map Grid.toRows)
private def box5620_10_gram53_run24 : Option (Grid 12) := box5620_10_gram53_run24Rows.map Grid.ofRows
private theorem box5620_10_gram53_run24_eq : (box5620_10_gram53_run16.bind (run row5620Orientation.signs 8 0x9063a13260329261326121903210a2959063)) = box5620_10_gram53_run24 := by decide +kernel

private def box5620_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram53_run24.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_10_gram53_run32 : Option (Grid 12) := box5620_10_gram53_run32Rows.map Grid.ofRows
private theorem box5620_10_gram53_run32_eq : (box5620_10_gram53_run24.bind (run row5620Orientation.signs 1 0x9063)) = box5620_10_gram53_run32 := by decide +kernel

private theorem box5620_10_gram53_run : box5620_10_gram52_left.bind (run row5620Orientation.signs 33 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a291926132613210a17671632190a6977693a1939063) = box5620_10_gram53_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a291926132613210a17671632190a6977693a1939063 box5620_10_gram53_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a29192613261 box5620_10_gram53_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190 box5620_10_gram53_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x9063a13260329261326121903210a2959063 box5620_10_gram53_run24_eq (box5620_10_gram53_run32_eq))))

private def box5620_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram53_run32 0 0 7 9 (-150524815848986) false).map Grid.toRows)
private def box5620_10_gram53_left : Option (Grid 12) := box5620_10_gram53_leftRows.map Grid.ofRows
private theorem box5620_10_gram53_left_eq : splitChild? row5620Orientation.signs box5620_10_gram53_run32 0 0 7 9 (-150524815848986) false = box5620_10_gram53_left := by decide +kernel

private def box5620_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram53_run32 0 0 7 9 (-150524815848986) true).map Grid.toRows)
private def box5620_10_gram53_right : Option (Grid 12) := box5620_10_gram53_rightRows.map Grid.ofRows
private theorem box5620_10_gram53_right_eq : splitChild? row5620Orientation.signs box5620_10_gram53_run32 0 0 7 9 (-150524815848986) true = box5620_10_gram53_right := by decide +kernel

private def box5620_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram53_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210a697a397a176a295769395a26592a291))).map Grid.toRows)
private def box5620_10_gram54_run0 : Option (Grid 12) := box5620_10_gram54_run0Rows.map Grid.ofRows
private theorem box5620_10_gram54_run0_eq : (box5620_10_gram53_left.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210a697a397a176a295769395a26592a291)) = box5620_10_gram54_run0 := by decide +kernel

private def box5620_10_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram54_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210))).map Grid.toRows)
private def box5620_10_gram54_run8 : Option (Grid 12) := box5620_10_gram54_run8Rows.map Grid.ofRows
private theorem box5620_10_gram54_run8_eq : (box5620_10_gram54_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210)) = box5620_10_gram54_run8 := by decide +kernel

private def box5620_10_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram54_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295))).map Grid.toRows)
private def box5620_10_gram54_run16 : Option (Grid 12) := box5620_10_gram54_run16Rows.map Grid.ofRows
private theorem box5620_10_gram54_run16_eq : (box5620_10_gram54_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295)) = box5620_10_gram54_run16 := by decide +kernel

private def box5620_10_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram54_run16.bind (run row5620Orientation.signs 6 0x72a992a5a295729395a2a291))).map Grid.toRows)
private def box5620_10_gram54_run24 : Option (Grid 12) := box5620_10_gram54_run24Rows.map Grid.ofRows
private theorem box5620_10_gram54_run24_eq : (box5620_10_gram54_run16.bind (run row5620Orientation.signs 6 0x72a992a5a295729395a2a291)) = box5620_10_gram54_run24 := by decide +kernel

private theorem box5620_10_gram54_run : box5620_10_gram53_left.bind (run row5620Orientation.signs 30 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210a697a397a176a295769395a26592a291) = box5620_10_gram54_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210a697a397a176a295769395a26592a291 box5620_10_gram54_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210 box5620_10_gram54_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295 box5620_10_gram54_run16_eq (box5620_10_gram54_run24_eq)))

def box5620_10_gram54 : Tree 12 := .close 30 0x72a992a5a295729395a2a2919261952121905120321051a9a176a295906395a25062a1326032a29121903210a697a397a176a295769395a26592a291
private theorem box5620_10_gram54_checked : box5620_10_gram54.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram54_run (by decide +kernel)

private def box5620_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram53_right.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a2957693906395a26592a1326032a291926121903210))).map Grid.toRows)
private def box5620_10_gram55_run0 : Option (Grid 12) := box5620_10_gram55_run0Rows.map Grid.ofRows
private theorem box5620_10_gram55_run0_eq : (box5620_10_gram53_right.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a2957693906395a26592a1326032a291926121903210)) = box5620_10_gram55_run0 := by decide +kernel

private def box5620_10_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram55_run0.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a29576939063))).map Grid.toRows)
private def box5620_10_gram55_run8 : Option (Grid 12) := box5620_10_gram55_run8Rows.map Grid.ofRows
private theorem box5620_10_gram55_run8_eq : (box5620_10_gram55_run0.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a29576939063)) = box5620_10_gram55_run8 := by decide +kernel

private def box5620_10_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram55_run8.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a29192613261))).map Grid.toRows)
private def box5620_10_gram55_run16 : Option (Grid 12) := box5620_10_gram55_run16Rows.map Grid.ofRows
private theorem box5620_10_gram55_run16_eq : (box5620_10_gram55_run8.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a29192613261)) = box5620_10_gram55_run16 := by decide +kernel

private def box5620_10_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram55_run16.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163))).map Grid.toRows)
private def box5620_10_gram55_run24 : Option (Grid 12) := box5620_10_gram55_run24Rows.map Grid.ofRows
private theorem box5620_10_gram55_run24_eq : (box5620_10_gram55_run16.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163)) = box5620_10_gram55_run24 := by decide +kernel

private def box5620_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram55_run24.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2))).map Grid.toRows)
private def box5620_10_gram55_run32 : Option (Grid 12) := box5620_10_gram55_run32Rows.map Grid.ofRows
private theorem box5620_10_gram55_run32_eq : (box5620_10_gram55_run24.bind (run row5620Orientation.signs 8 0x9732321072a932a992a5a295729395a2)) = box5620_10_gram55_run32 := by decide +kernel

private theorem box5620_10_gram55_run : box5620_10_gram53_right.bind (run row5620Orientation.signs 40 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a2957693906395a26592a1326032a291926121903210) = box5620_10_gram55_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a2957693906395a26592a1326032a291926121903210 box5620_10_gram55_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a29576939063 box5620_10_gram55_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a29192613261 box5620_10_gram55_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163 box5620_10_gram55_run24_eq (box5620_10_gram55_run32_eq))))

def box5620_10_gram55 : Tree 12 := .close 40 0x9732321072a932a992a5a295729395a2a29195212190512051a9a176a2957163906395a25062a1326032a2919261326121903210a697a397a176a2957693906395a26592a1326032a291926121903210
private theorem box5620_10_gram55_checked : box5620_10_gram55.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram55_run (by decide +kernel)

def box5620_10_gram53 : Tree 12 := .split 33 0x9063a13260329261326121903210a295906395a26032a29121903210926132612190a295906395a2a1326032a291926132613210a17671632190a6977693a1939063 7 9 (-150524815848986) box5620_10_gram54 box5620_10_gram55
private theorem box5620_10_gram53_checked : box5620_10_gram53.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram53_run box5620_10_gram53_left_eq box5620_10_gram53_right_eq box5620_10_gram54_checked box5620_10_gram55_checked

private def box5620_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram52_right.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176a6937693a2938293a193906340919031))).map Grid.toRows)
private def box5620_10_gram56_run0 : Option (Grid 12) := box5620_10_gram56_run0Rows.map Grid.ofRows
private theorem box5620_10_gram56_run0_eq : (box5620_10_gram52_right.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176a6937693a2938293a193906340919031)) = box5620_10_gram56_run0 := by decide +kernel

private def box5620_10_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run0.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176))).map Grid.toRows)
private def box5620_10_gram56_run8 : Option (Grid 12) := box5620_10_gram56_run8Rows.map Grid.ofRows
private theorem box5620_10_gram56_run8_eq : (box5620_10_gram56_run0.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176)) = box5620_10_gram56_run8 := by decide +kernel

private def box5620_10_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run8.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a132603242913291))).map Grid.toRows)
private def box5620_10_gram56_run16 : Option (Grid 12) := box5620_10_gram56_run16Rows.map Grid.ofRows
private theorem box5620_10_gram56_run16_eq : (box5620_10_gram56_run8.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a132603242913291)) = box5620_10_gram56_run16 := by decide +kernel

private def box5620_10_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run16.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a8739063))).map Grid.toRows)
private def box5620_10_gram56_run24 : Option (Grid 12) := box5620_10_gram56_run24Rows.map Grid.ofRows
private theorem box5620_10_gram56_run24_eq : (box5620_10_gram56_run16.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a8739063)) = box5620_10_gram56_run24 := by decide +kernel

private def box5620_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run24.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a2913291926140319521719042302130512043103210))).map Grid.toRows)
private def box5620_10_gram56_run32 : Option (Grid 12) := box5620_10_gram56_run32Rows.map Grid.ofRows
private theorem box5620_10_gram56_run32_eq : (box5620_10_gram56_run24.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a2913291926140319521719042302130512043103210)) = box5620_10_gram56_run32 := by decide +kernel

private def box5620_10_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run32.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a29132919261))).map Grid.toRows)
private def box5620_10_gram56_run40 : Option (Grid 12) := box5620_10_gram56_run40Rows.map Grid.ofRows
private theorem box5620_10_gram56_run40_eq : (box5620_10_gram56_run32.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a29132919261)) = box5620_10_gram56_run40 := by decide +kernel

private def box5620_10_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run40.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a293428390638243))).map Grid.toRows)
private def box5620_10_gram56_run48 : Option (Grid 12) := box5620_10_gram56_run48Rows.map Grid.ofRows
private theorem box5620_10_gram56_run48_eq : (box5620_10_gram56_run40.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a293428390638243)) = box5620_10_gram56_run48 := by decide +kernel

private def box5620_10_gram56_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run48.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a176))).map Grid.toRows)
private def box5620_10_gram56_run56 : Option (Grid 12) := box5620_10_gram56_run56Rows.map Grid.ofRows
private theorem box5620_10_gram56_run56_eq : (box5620_10_gram56_run48.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a176)) = box5620_10_gram56_run56 := by decide +kernel

private def box5620_10_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run56.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230))).map Grid.toRows)
private def box5620_10_gram56_run64 : Option (Grid 12) := box5620_10_gram56_run64Rows.map Grid.ofRows
private theorem box5620_10_gram56_run64_eq : (box5620_10_gram56_run56.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230)) = box5620_10_gram56_run64 := by decide +kernel

private def box5620_10_gram56_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run64.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a8325432))).map Grid.toRows)
private def box5620_10_gram56_run72 : Option (Grid 12) := box5620_10_gram56_run72Rows.map Grid.ofRows
private theorem box5620_10_gram56_run72_eq : (box5620_10_gram56_run64.bind (run row5620Orientation.signs 8 0x90a5a0839063a8435043a4925492a092536280625062a8325432)) = box5620_10_gram56_run72 := by decide +kernel

private def box5620_10_gram56_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram56_run72.bind (run row5620Orientation.signs 5 0x90a5a0839063a8435043))).map Grid.toRows)
private def box5620_10_gram56_run80 : Option (Grid 12) := box5620_10_gram56_run80Rows.map Grid.ofRows
private theorem box5620_10_gram56_run80_eq : (box5620_10_gram56_run72.bind (run row5620Orientation.signs 5 0x90a5a0839063a8435043)) = box5620_10_gram56_run80 := by decide +kernel

private theorem box5620_10_gram56_run : box5620_10_gram52_right.bind (run row5620Orientation.signs 85 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176a6937693a2938293a193906340919031) = box5620_10_gram56_run80 :=
  run_from_eq row5620Orientation.signs 8 77 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176a6937693a2938293a193906340919031 box5620_10_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 69 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176 box5620_10_gram56_run8_eq (run_from_eq row5620Orientation.signs 8 61 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a132603242913291 box5620_10_gram56_run16_eq (run_from_eq row5620Orientation.signs 8 53 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a8739063 box5620_10_gram56_run24_eq (run_from_eq row5620Orientation.signs 8 45 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a2913291926140319521719042302130512043103210 box5620_10_gram56_run32_eq (run_from_eq row5620Orientation.signs 8 37 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a29132919261 box5620_10_gram56_run40_eq (run_from_eq row5620Orientation.signs 8 29 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a293428390638243 box5620_10_gram56_run48_eq (run_from_eq row5620Orientation.signs 8 21 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a176 box5620_10_gram56_run56_eq (run_from_eq row5620Orientation.signs 8 13 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230 box5620_10_gram56_run64_eq (run_from_eq row5620Orientation.signs 8 5 0x90a5a0839063a8435043a4925492a092536280625062a8325432 box5620_10_gram56_run72_eq (box5620_10_gram56_run80_eq))))))))))

def box5620_10_gram56 : Tree 12 := .close 85 0x90a5a0839063a8435043a4925492a092536280625062a832543260323291403195216521542143214230213053205120321053a951a98396a17692a5a2958294a893a29342839063824395a250629832a1326032a291329192614031952171904230213051204310321051a98396a176a295a6938293a873906395a2659250629832a13260324291329192614031719021304310a3973296a176a6937693a2938293a193906340919031
private theorem box5620_10_gram56_checked : box5620_10_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram56_run (by decide +kernel)

def box5620_10_gram52 : Tree 12 := .split 10 0xa29595a2a29595a2a29595a24031439192617190 3 9 (-148663832876677) box5620_10_gram53 box5620_10_gram56
private theorem box5620_10_gram52_checked : box5620_10_gram52.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram52_run box5620_10_gram52_left_eq box5620_10_gram52_right_eq box5620_10_gram53_checked box5620_10_gram56_checked

private def box5620_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram51_right.bind (run row5620Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5620_10_gram57_run0 : Option (Grid 12) := box5620_10_gram57_run0Rows.map Grid.ofRows
private theorem box5620_10_gram57_run0_eq : (box5620_10_gram51_right.bind (run row5620Orientation.signs 2 0x40314391)) = box5620_10_gram57_run0 := by decide +kernel

private theorem box5620_10_gram57_run : box5620_10_gram51_right.bind (run row5620Orientation.signs 2 0x40314391) = box5620_10_gram57_run0 :=
  box5620_10_gram57_run0_eq

private def box5620_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram57_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5620_10_gram57_left : Option (Grid 12) := box5620_10_gram57_leftRows.map Grid.ofRows
private theorem box5620_10_gram57_left_eq : splitChild? row5620Orientation.signs box5620_10_gram57_run0 0 0 3 9 (-148663832876677) false = box5620_10_gram57_left := by decide +kernel

private def box5620_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram57_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5620_10_gram57_right : Option (Grid 12) := box5620_10_gram57_rightRows.map Grid.ofRows
private theorem box5620_10_gram57_right_eq : splitChild? row5620Orientation.signs box5620_10_gram57_run0 0 0 3 9 (-148663832876677) true = box5620_10_gram57_right := by decide +kernel

private def box5620_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram57_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094a6937693a19390639843439140919031))).map Grid.toRows)
private def box5620_10_gram58_run0 : Option (Grid 12) := box5620_10_gram58_run0Rows.map Grid.ofRows
private theorem box5620_10_gram58_run0_eq : (box5620_10_gram57_left.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094a6937693a19390639843439140919031)) = box5620_10_gram58_run0 := by decide +kernel

private def box5620_10_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram58_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094))).map Grid.toRows)
private def box5620_10_gram58_run8 : Option (Grid 12) := box5620_10_gram58_run8Rows.map Grid.ofRows
private theorem box5620_10_gram58_run8_eq : (box5620_10_gram58_run0.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094)) = box5620_10_gram58_run8 := by decide +kernel

private def box5620_10_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram58_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a1767163))).map Grid.toRows)
private def box5620_10_gram58_run16 : Option (Grid 12) := box5620_10_gram58_run16Rows.map Grid.ofRows
private theorem box5620_10_gram58_run16_eq : (box5620_10_gram58_run8.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a1767163)) = box5620_10_gram58_run16 := by decide +kernel

private def box5620_10_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram58_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062))).map Grid.toRows)
private def box5620_10_gram58_run24 : Option (Grid 12) := box5620_10_gram58_run24Rows.map Grid.ofRows
private theorem box5620_10_gram58_run24_eq : (box5620_10_gram58_run16.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062)) = box5620_10_gram58_run24 := by decide +kernel

private def box5620_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram58_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841))).map Grid.toRows)
private def box5620_10_gram58_run32 : Option (Grid 12) := box5620_10_gram58_run32Rows.map Grid.ofRows
private theorem box5620_10_gram58_run32_eq : (box5620_10_gram58_run24.bind (run row5620Orientation.signs 8 0x321032a99286a2952194428395a2a291829142919841)) = box5620_10_gram58_run32 := by decide +kernel

private def box5620_10_gram58_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram58_run32.bind (run row5620Orientation.signs 3 0x321032a99286))).map Grid.toRows)
private def box5620_10_gram58_run40 : Option (Grid 12) := box5620_10_gram58_run40Rows.map Grid.ofRows
private theorem box5620_10_gram58_run40_eq : (box5620_10_gram58_run32.bind (run row5620Orientation.signs 3 0x321032a99286)) = box5620_10_gram58_run40 := by decide +kernel

private theorem box5620_10_gram58_run : box5620_10_gram57_left.bind (run row5620Orientation.signs 43 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094a6937693a19390639843439140919031) = box5620_10_gram58_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094a6937693a19390639843439140919031 box5620_10_gram58_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094 box5620_10_gram58_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a1767163 box5620_10_gram58_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062 box5620_10_gram58_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x321032a99286a2952194428395a2a291829142919841 box5620_10_gram58_run32_eq (box5620_10_gram58_run40_eq)))))

def box5620_10_gram58 : Tree 12 := .close 43 0x321032a99286a2952194428395a2a2918291429198418130839632969286a295819495a28062a29182919841429081303210a17671638043806282912190a397839681948094a6937693a19390639843439140919031
private theorem box5620_10_gram58_checked : box5620_10_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram58_run (by decide +kernel)

private def box5620_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram57_right.bind (run row5620Orientation.signs 8 0x816282918031819498328291321083968194983221303210829121303210819498322130321021303210a8734290213032968293a193))).map Grid.toRows)
private def box5620_10_gram59_run0 : Option (Grid 12) := box5620_10_gram59_run0Rows.map Grid.ofRows
private theorem box5620_10_gram59_run0_eq : (box5620_10_gram57_right.bind (run row5620Orientation.signs 8 0x816282918031819498328291321083968194983221303210829121303210819498322130321021303210a8734290213032968293a193)) = box5620_10_gram59_run0 := by decide +kernel

private def box5620_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram59_run0.bind (run row5620Orientation.signs 8 0x8162829180318194983282913210839681949832213032108291213032108194983221303210))).map Grid.toRows)
private def box5620_10_gram59_run8 : Option (Grid 12) := box5620_10_gram59_run8Rows.map Grid.ofRows
private theorem box5620_10_gram59_run8_eq : (box5620_10_gram59_run0.bind (run row5620Orientation.signs 8 0x8162829180318194983282913210839681949832213032108291213032108194983221303210)) = box5620_10_gram59_run8 := by decide +kernel

private def box5620_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram59_run8.bind (run row5620Orientation.signs 8 0x81628291803181949832829132108396819498322130))).map Grid.toRows)
private def box5620_10_gram59_run16 : Option (Grid 12) := box5620_10_gram59_run16Rows.map Grid.ofRows
private theorem box5620_10_gram59_run16_eq : (box5620_10_gram59_run8.bind (run row5620Orientation.signs 8 0x81628291803181949832829132108396819498322130)) = box5620_10_gram59_run16 := by decide +kernel

private def box5620_10_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram59_run16.bind (run row5620Orientation.signs 3 0x816282918031))).map Grid.toRows)
private def box5620_10_gram59_run24 : Option (Grid 12) := box5620_10_gram59_run24Rows.map Grid.ofRows
private theorem box5620_10_gram59_run24_eq : (box5620_10_gram59_run16.bind (run row5620Orientation.signs 3 0x816282918031)) = box5620_10_gram59_run24 := by decide +kernel

private theorem box5620_10_gram59_run : box5620_10_gram57_right.bind (run row5620Orientation.signs 27 0x816282918031819498328291321083968194983221303210829121303210819498322130321021303210a8734290213032968293a193) = box5620_10_gram59_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x816282918031819498328291321083968194983221303210829121303210819498322130321021303210a8734290213032968293a193 box5620_10_gram59_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x8162829180318194983282913210839681949832213032108291213032108194983221303210 box5620_10_gram59_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x81628291803181949832829132108396819498322130 box5620_10_gram59_run16_eq (box5620_10_gram59_run24_eq)))

private def box5620_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram59_run24 0 0 7 9 (-150524815848986) false).map Grid.toRows)
private def box5620_10_gram59_left : Option (Grid 12) := box5620_10_gram59_leftRows.map Grid.ofRows
private theorem box5620_10_gram59_left_eq : splitChild? row5620Orientation.signs box5620_10_gram59_run24 0 0 7 9 (-150524815848986) false = box5620_10_gram59_left := by decide +kernel

private def box5620_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram59_run24 0 0 7 9 (-150524815848986) true).map Grid.toRows)
private def box5620_10_gram59_right : Option (Grid 12) := box5620_10_gram59_rightRows.map Grid.ofRows
private theorem box5620_10_gram59_right_eq : splitChild? row5620Orientation.signs box5620_10_gram59_run24 0 0 7 9 (-150524815848986) true = box5620_10_gram59_right := by decide +kernel

private def box5620_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram59_left.bind (run row5620Orientation.signs 2 0xa293a397))).map Grid.toRows)
private def box5620_10_gram60_run0 : Option (Grid 12) := box5620_10_gram60_run0Rows.map Grid.ofRows
private theorem box5620_10_gram60_run0_eq : (box5620_10_gram59_left.bind (run row5620Orientation.signs 2 0xa293a397)) = box5620_10_gram60_run0 := by decide +kernel

private theorem box5620_10_gram60_run : box5620_10_gram59_left.bind (run row5620Orientation.signs 2 0xa293a397) = box5620_10_gram60_run0 :=
  box5620_10_gram60_run0_eq

private def box5620_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram60_run0 0 0 1 9 (55687826738900) false).map Grid.toRows)
private def box5620_10_gram60_left : Option (Grid 12) := box5620_10_gram60_leftRows.map Grid.ofRows
private theorem box5620_10_gram60_left_eq : splitChild? row5620Orientation.signs box5620_10_gram60_run0 0 0 1 9 (55687826738900) false = box5620_10_gram60_left := by decide +kernel

private def box5620_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram60_run0 0 0 1 9 (55687826738900) true).map Grid.toRows)
private def box5620_10_gram60_right : Option (Grid 12) := box5620_10_gram60_rightRows.map Grid.ofRows
private theorem box5620_10_gram60_right_eq : splitChild? row5620Orientation.signs box5620_10_gram60_run0 0 0 1 9 (55687826738900) true = box5620_10_gram60_right := by decide +kernel

private def box5620_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram60_left.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a2958194a29395a265928162829192619841))).map Grid.toRows)
private def box5620_10_gram61_run0 : Option (Grid 12) := box5620_10_gram61_run0Rows.map Grid.ofRows
private theorem box5620_10_gram61_run0_eq : (box5620_10_gram60_left.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a2958194a29395a265928162829192619841)) = box5620_10_gram61_run0 := by decide +kernel

private def box5620_10_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram61_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a295))).map Grid.toRows)
private def box5620_10_gram61_run8 : Option (Grid 12) := box5620_10_gram61_run8Rows.map Grid.ofRows
private theorem box5620_10_gram61_run8_eq : (box5620_10_gram61_run0.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a295)) = box5620_10_gram61_run8 := by decide +kernel

private def box5620_10_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram61_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a132))).map Grid.toRows)
private def box5620_10_gram61_run16 : Option (Grid 12) := box5620_10_gram61_run16Rows.map Grid.ofRows
private theorem box5620_10_gram61_run16_eq : (box5620_10_gram61_run8.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a132)) = box5620_10_gram61_run16 := by decide +kernel

private def box5620_10_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram61_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a29521213051203210))).map Grid.toRows)
private def box5620_10_gram61_run24 : Option (Grid 12) := box5620_10_gram61_run24Rows.map Grid.ofRows
private theorem box5620_10_gram61_run24_eq : (box5620_10_gram61_run16.bind (run row5620Orientation.signs 8 0x72a992a5a295a293729395a29521213051203210)) = box5620_10_gram61_run24 := by decide +kernel

private def box5620_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram61_run24.bind (run row5620Orientation.signs 2 0x72a992a5))).map Grid.toRows)
private def box5620_10_gram61_run32 : Option (Grid 12) := box5620_10_gram61_run32Rows.map Grid.ofRows
private theorem box5620_10_gram61_run32_eq : (box5620_10_gram61_run24.bind (run row5620Orientation.signs 2 0x72a992a5)) = box5620_10_gram61_run32 := by decide +kernel

private theorem box5620_10_gram61_run : box5620_10_gram60_left.bind (run row5620Orientation.signs 34 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a2958194a29395a265928162829192619841) = box5620_10_gram61_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a2958194a29395a265928162829192619841 box5620_10_gram61_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a295 box5620_10_gram61_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a132 box5620_10_gram61_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x72a992a5a295a293729395a29521213051203210 box5620_10_gram61_run24_eq (box5620_10_gram61_run32_eq))))

def box5620_10_gram61 : Tree 12 := .close 34 0x72a992a5a295a293729395a2952121305120321051a932969286a29595a250629832a1326032829192619841213032969286a2958194a29395a265928162829192619841
private theorem box5620_10_gram61_checked : box5620_10_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram61_run (by decide +kernel)

private def box5620_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram60_right.bind (run row5620Orientation.signs 8 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031))).map Grid.toRows)
private def box5620_10_gram62_run0 : Option (Grid 12) := box5620_10_gram62_run0Rows.map Grid.ofRows
private theorem box5620_10_gram62_run0_eq : (box5620_10_gram60_right.bind (run row5620Orientation.signs 8 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031)) = box5620_10_gram62_run0 := by decide +kernel

private def box5620_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram62_run0.bind (run row5620Orientation.signs 8 0x218442838162829142919281984198214230813021308396329692868194))).map Grid.toRows)
private def box5620_10_gram62_run8 : Option (Grid 12) := box5620_10_gram62_run8Rows.map Grid.ofRows
private theorem box5620_10_gram62_run8_eq : (box5620_10_gram62_run0.bind (run row5620Orientation.signs 8 0x218442838162829142919281984198214230813021308396329692868194)) = box5620_10_gram62_run8 := by decide +kernel

private def box5620_10_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram62_run8.bind (run row5620Orientation.signs 7 0x2184428381628291429192819841))).map Grid.toRows)
private def box5620_10_gram62_run16 : Option (Grid 12) := box5620_10_gram62_run16Rows.map Grid.ofRows
private theorem box5620_10_gram62_run16_eq : (box5620_10_gram62_run8.bind (run row5620Orientation.signs 7 0x2184428381628291429192819841)) = box5620_10_gram62_run16 := by decide +kernel

private theorem box5620_10_gram62_run : box5620_10_gram60_right.bind (run row5620Orientation.signs 23 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031) = box5620_10_gram62_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031 box5620_10_gram62_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x218442838162829142919281984198214230813021308396329692868194 box5620_10_gram62_run8_eq (box5620_10_gram62_run16_eq))

def box5620_10_gram62 : Tree 12 := .close 23 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031
private theorem box5620_10_gram62_checked : box5620_10_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram62_run (by decide +kernel)

def box5620_10_gram60 : Tree 12 := .split 2 0xa293a397 1 9 (55687826738900) box5620_10_gram61 box5620_10_gram62
private theorem box5620_10_gram60_checked : box5620_10_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram60_run box5620_10_gram60_left_eq box5620_10_gram60_right_eq box5620_10_gram61_checked box5620_10_gram62_checked

private def box5620_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram59_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a29595a2a176a2937163a697a3977693))).map Grid.toRows)
private def box5620_10_gram63_run0 : Option (Grid 12) := box5620_10_gram63_run0Rows.map Grid.ofRows
private theorem box5620_10_gram63_run0_eq : (box5620_10_gram59_right.bind (run row5620Orientation.signs 8 0xa29595a2a132a29595a2a176a2937163a697a3977693)) = box5620_10_gram63_run0 := by decide +kernel

private def box5620_10_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram63_run0.bind (run row5620Orientation.signs 3 0xa29595a2a132))).map Grid.toRows)
private def box5620_10_gram63_run8 : Option (Grid 12) := box5620_10_gram63_run8Rows.map Grid.ofRows
private theorem box5620_10_gram63_run8_eq : (box5620_10_gram63_run0.bind (run row5620Orientation.signs 3 0xa29595a2a132)) = box5620_10_gram63_run8 := by decide +kernel

private theorem box5620_10_gram63_run : box5620_10_gram59_right.bind (run row5620Orientation.signs 11 0xa29595a2a132a29595a2a176a2937163a697a3977693) = box5620_10_gram63_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a132a29595a2a176a2937163a697a3977693 box5620_10_gram63_run0_eq (box5620_10_gram63_run8_eq)

private def box5620_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram63_run8 0 0 1 9 (55687826738900) false).map Grid.toRows)
private def box5620_10_gram63_left : Option (Grid 12) := box5620_10_gram63_leftRows.map Grid.ofRows
private theorem box5620_10_gram63_left_eq : splitChild? row5620Orientation.signs box5620_10_gram63_run8 0 0 1 9 (55687826738900) false = box5620_10_gram63_left := by decide +kernel

private def box5620_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_10_gram63_run8 0 0 1 9 (55687826738900) true).map Grid.toRows)
private def box5620_10_gram63_right : Option (Grid 12) := box5620_10_gram63_rightRows.map Grid.ofRows
private theorem box5620_10_gram63_right_eq : splitChild? row5620Orientation.signs box5620_10_gram63_run8 0 0 1 9 (55687826738900) true = box5620_10_gram63_right := by decide +kernel

private def box5620_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram63_left.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a2659281629832a1324391a291829192619841))).map Grid.toRows)
private def box5620_10_gram64_run0 : Option (Grid 12) := box5620_10_gram64_run0Rows.map Grid.ofRows
private theorem box5620_10_gram64_run0_eq : (box5620_10_gram63_left.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a2659281629832a1324391a291829192619841)) = box5620_10_gram64_run0 := by decide +kernel

private def box5620_10_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run0.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a26592))).map Grid.toRows)
private def box5620_10_gram64_run8 : Option (Grid 12) := box5620_10_gram64_run8Rows.map Grid.ofRows
private theorem box5620_10_gram64_run8_eq : (box5620_10_gram64_run0.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a26592)) = box5620_10_gram64_run8 := by decide +kernel

private def box5620_10_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run8.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a29182914291926198414031))).map Grid.toRows)
private def box5620_10_gram64_run16 : Option (Grid 12) := box5620_10_gram64_run16Rows.map Grid.ofRows
private theorem box5620_10_gram64_run16_eq : (box5620_10_gram64_run8.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a29182914291926198414031)) = box5620_10_gram64_run16 := by decide +kernel

private def box5620_10_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run16.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832))).map Grid.toRows)
private def box5620_10_gram64_run24 : Option (Grid 12) := box5620_10_gram64_run24Rows.map Grid.ofRows
private theorem box5620_10_gram64_run24_eq : (box5620_10_gram64_run16.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832)) = box5620_10_gram64_run24 := by decide +kernel

private def box5620_10_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run24.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194))).map Grid.toRows)
private def box5620_10_gram64_run32 : Option (Grid 12) := box5620_10_gram64_run32Rows.map Grid.ofRows
private theorem box5620_10_gram64_run32_eq : (box5620_10_gram64_run24.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194)) = box5620_10_gram64_run32 := by decide +kernel

private def box5620_10_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run32.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a2918291984140319521432142302130))).map Grid.toRows)
private def box5620_10_gram64_run40 : Option (Grid 12) := box5620_10_gram64_run40Rows.map Grid.ofRows
private theorem box5620_10_gram64_run40_eq : (box5620_10_gram64_run32.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a2918291984140319521432142302130)) = box5620_10_gram64_run40 := by decide +kernel

private def box5620_10_gram64_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run40.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832))).map Grid.toRows)
private def box5620_10_gram64_run48 : Option (Grid 12) := box5620_10_gram64_run48Rows.map Grid.ofRows
private theorem box5620_10_gram64_run48_eq : (box5620_10_gram64_run40.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832)) = box5620_10_gram64_run48 := by decide +kernel

private def box5620_10_gram64_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run48.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a2958194))).map Grid.toRows)
private def box5620_10_gram64_run56 : Option (Grid 12) := box5620_10_gram64_run56Rows.map Grid.ofRows
private theorem box5620_10_gram64_run56_eq : (box5620_10_gram64_run48.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a2958194)) = box5620_10_gram64_run56 := by decide +kernel

private def box5620_10_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run56.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120))).map Grid.toRows)
private def box5620_10_gram64_run64 : Option (Grid 12) := box5620_10_gram64_run64Rows.map Grid.ofRows
private theorem box5620_10_gram64_run64_eq : (box5620_10_gram64_run56.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120)) = box5620_10_gram64_run64 := by decide +kernel

private def box5620_10_gram64_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run64.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a2918291429198418031))).map Grid.toRows)
private def box5620_10_gram64_run72 : Option (Grid 12) := box5620_10_gram64_run72Rows.map Grid.ofRows
private theorem box5620_10_gram64_run72_eq : (box5620_10_gram64_run64.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a2918291429198418031)) = box5620_10_gram64_run72 := by decide +kernel

private def box5620_10_gram64_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run72.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062))).map Grid.toRows)
private def box5620_10_gram64_run80 : Option (Grid 12) := box5620_10_gram64_run80Rows.map Grid.ofRows
private theorem box5620_10_gram64_run80_eq : (box5620_10_gram64_run72.bind (run row5620Orientation.signs 8 0xa05454a3a483a0834083a8435043a4925492a092536280625062)) = box5620_10_gram64_run80 := by decide +kernel

private def box5620_10_gram64_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram64_run80.bind (run row5620Orientation.signs 5 0xa05454a3a483a0834083))).map Grid.toRows)
private def box5620_10_gram64_run88 : Option (Grid 12) := box5620_10_gram64_run88Rows.map Grid.ofRows
private theorem box5620_10_gram64_run88_eq : (box5620_10_gram64_run80.bind (run row5620Orientation.signs 5 0xa05454a3a483a0834083)) = box5620_10_gram64_run88 := by decide +kernel

private theorem box5620_10_gram64_run : box5620_10_gram63_left.bind (run row5620Orientation.signs 93 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a2659281629832a1324391a291829192619841) = box5620_10_gram64_run88 :=
  run_from_eq row5620Orientation.signs 8 85 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a2659281629832a1324391a291829192619841 box5620_10_gram64_run0_eq (run_from_eq row5620Orientation.signs 8 77 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a26592 box5620_10_gram64_run8_eq (run_from_eq row5620Orientation.signs 8 69 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a29182914291926198414031 box5620_10_gram64_run16_eq (run_from_eq row5620Orientation.signs 8 61 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832 box5620_10_gram64_run24_eq (run_from_eq row5620Orientation.signs 8 53 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194 box5620_10_gram64_run32_eq (run_from_eq row5620Orientation.signs 8 45 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a2918291984140319521432142302130 box5620_10_gram64_run40_eq (run_from_eq row5620Orientation.signs 8 37 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832 box5620_10_gram64_run48_eq (run_from_eq row5620Orientation.signs 8 29 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a2958194 box5620_10_gram64_run56_eq (run_from_eq row5620Orientation.signs 8 21 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120 box5620_10_gram64_run64_eq (run_from_eq row5620Orientation.signs 8 13 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a2918291429198418031 box5620_10_gram64_run72_eq (run_from_eq row5620Orientation.signs 8 5 0xa05454a3a483a0834083a8435043a4925492a092536280625062 box5620_10_gram64_run80_eq (box5620_10_gram64_run88_eq)))))))))))

def box5620_10_gram64 : Tree 12 := .close 93 0xa05454a3a483a0834083a8435043a4925492a092536280625062a83254326032a291829142919841803140316521542143214230213053205120321053a951a98396329692a5a295819498a3a893a293428395a265928162a832a29182919841403195214321423021305120321051a9839632969286a2958194a8934283408395a28162806250629832a1326032a291829142919261984140312130839632969286a295819495a2659281629832a1324391a291829192619841
private theorem box5620_10_gram64_checked : box5620_10_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box5620_10_gram64_run (by decide +kernel)

private def box5620_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram63_right.bind (run row5620Orientation.signs 8 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031))).map Grid.toRows)
private def box5620_10_gram65_run0 : Option (Grid 12) := box5620_10_gram65_run0Rows.map Grid.ofRows
private theorem box5620_10_gram65_run0_eq : (box5620_10_gram63_right.bind (run row5620Orientation.signs 8 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031)) = box5620_10_gram65_run0 := by decide +kernel

private def box5620_10_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram65_run0.bind (run row5620Orientation.signs 8 0x218442838162829142919281984198214230813021308396329692868194))).map Grid.toRows)
private def box5620_10_gram65_run8 : Option (Grid 12) := box5620_10_gram65_run8Rows.map Grid.ofRows
private theorem box5620_10_gram65_run8_eq : (box5620_10_gram65_run0.bind (run row5620Orientation.signs 8 0x218442838162829142919281984198214230813021308396329692868194)) = box5620_10_gram65_run8 := by decide +kernel

private def box5620_10_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_10_gram65_run8.bind (run row5620Orientation.signs 7 0x2184428381628291429192819841))).map Grid.toRows)
private def box5620_10_gram65_run16 : Option (Grid 12) := box5620_10_gram65_run16Rows.map Grid.ofRows
private theorem box5620_10_gram65_run16_eq : (box5620_10_gram65_run8.bind (run row5620Orientation.signs 7 0x2184428381628291429192819841)) = box5620_10_gram65_run16 := by decide +kernel

private theorem box5620_10_gram65_run : box5620_10_gram63_right.bind (run row5620Orientation.signs 23 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031) = box5620_10_gram65_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031 box5620_10_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x218442838162829142919281984198214230813021308396329692868194 box5620_10_gram65_run8_eq (box5620_10_gram65_run16_eq))

def box5620_10_gram65 : Tree 12 := .close 23 0x21844283816282914291928198419821423081302130839632969286819480438062983243918291409198419031
private theorem box5620_10_gram65_checked : box5620_10_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box5620_10_gram65_run (by decide +kernel)

def box5620_10_gram63 : Tree 12 := .split 11 0xa29595a2a132a29595a2a176a2937163a697a3977693 1 9 (55687826738900) box5620_10_gram64 box5620_10_gram65
private theorem box5620_10_gram63_checked : box5620_10_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram59_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram63_run box5620_10_gram63_left_eq box5620_10_gram63_right_eq box5620_10_gram64_checked box5620_10_gram65_checked

def box5620_10_gram59 : Tree 12 := .split 27 0x816282918031819498328291321083968194983221303210829121303210819498322130321021303210a8734290213032968293a193 7 9 (-150524815848986) box5620_10_gram60 box5620_10_gram63
private theorem box5620_10_gram59_checked : box5620_10_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram59_run box5620_10_gram59_left_eq box5620_10_gram59_right_eq box5620_10_gram60_checked box5620_10_gram63_checked

def box5620_10_gram57 : Tree 12 := .split 2 0x40314391 3 9 (-148663832876677) box5620_10_gram58 box5620_10_gram59
private theorem box5620_10_gram57_checked : box5620_10_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box5620_10_gram57_run box5620_10_gram57_left_eq box5620_10_gram57_right_eq box5620_10_gram58_checked box5620_10_gram59_checked

def box5620_10_gram51 : Tree 12 := .split 1 0xa397 1 9 (45260457447350) box5620_10_gram52 box5620_10_gram57
theorem box5620_10_gram51_checked : box5620_10_gram51.checkToFrom row5620Orientation.signs (fun _ => false) box5620_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box5620_10_gram51_run box5620_10_gram51_left_eq box5620_10_gram51_right_eq box5620_10_gram52_checked box5620_10_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_3_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1047_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083))).map Grid.toRows)
private def box17503_3_gram1077_run0 : Option (Grid 11) := box17503_3_gram1077_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1077_run0_eq : (box17503_3_gram1047_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083)) = box17503_3_gram1077_run0 := by decide +kernel

private theorem box17503_3_gram1077_run : box17503_3_gram1047_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083) = box17503_3_gram1077_run0 :=
  box17503_3_gram1077_run0_eq

private def box17503_3_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1077_run0 0 0 1 8 (171043600849265) false).map Grid.toRows)
private def box17503_3_gram1077_left : Option (Grid 11) := box17503_3_gram1077_leftRows.map Grid.ofRows
private theorem box17503_3_gram1077_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1077_run0 0 0 1 8 (171043600849265) false = box17503_3_gram1077_left := by decide +kernel

private def box17503_3_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1077_run0 0 0 1 8 (171043600849265) true).map Grid.toRows)
private def box17503_3_gram1077_right : Option (Grid 11) := box17503_3_gram1077_rightRows.map Grid.ofRows
private theorem box17503_3_gram1077_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1077_run0 0 0 1 8 (171043600849265) true = box17503_3_gram1077_right := by decide +kernel

private def box17503_3_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1077_left.bind (run row17503Orientation.signs 6 0x9381918393814381a0818031))).map Grid.toRows)
private def box17503_3_gram1078_run0 : Option (Grid 11) := box17503_3_gram1078_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1078_run0_eq : (box17503_3_gram1077_left.bind (run row17503Orientation.signs 6 0x9381918393814381a0818031)) = box17503_3_gram1078_run0 := by decide +kernel

private theorem box17503_3_gram1078_run : box17503_3_gram1077_left.bind (run row17503Orientation.signs 6 0x9381918393814381a0818031) = box17503_3_gram1078_run0 :=
  box17503_3_gram1078_run0_eq

private def box17503_3_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1078_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram1078_left : Option (Grid 11) := box17503_3_gram1078_leftRows.map Grid.ofRows
private theorem box17503_3_gram1078_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1078_run0 0 0 1 10 (157345831954457) false = box17503_3_gram1078_left := by decide +kernel

private def box17503_3_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1078_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram1078_right : Option (Grid 11) := box17503_3_gram1078_rightRows.map Grid.ofRows
private theorem box17503_3_gram1078_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1078_run0 0 0 1 10 (157345831954457) true = box17503_3_gram1078_right := by decide +kernel

private def box17503_3_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1078_left.bind (run row17503Orientation.signs 8 0xa251a94182a051a454a1a251903151a851a4918484a154a140a1a081))).map Grid.toRows)
private def box17503_3_gram1079_run0 : Option (Grid 11) := box17503_3_gram1079_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1079_run0_eq : (box17503_3_gram1078_left.bind (run row17503Orientation.signs 8 0xa251a94182a051a454a1a251903151a851a4918484a154a140a1a081)) = box17503_3_gram1079_run0 := by decide +kernel

private def box17503_3_gram1079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1079_run0.bind (run row17503Orientation.signs 6 0xa251a94182a051a454a1a251))).map Grid.toRows)
private def box17503_3_gram1079_run8 : Option (Grid 11) := box17503_3_gram1079_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1079_run8_eq : (box17503_3_gram1079_run0.bind (run row17503Orientation.signs 6 0xa251a94182a051a454a1a251)) = box17503_3_gram1079_run8 := by decide +kernel

private theorem box17503_3_gram1079_run : box17503_3_gram1078_left.bind (run row17503Orientation.signs 14 0xa251a94182a051a454a1a251903151a851a4918484a154a140a1a081) = box17503_3_gram1079_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa251a94182a051a454a1a251903151a851a4918484a154a140a1a081 box17503_3_gram1079_run0_eq (box17503_3_gram1079_run8_eq)

private def box17503_3_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1079_run8 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1079_left : Option (Grid 11) := box17503_3_gram1079_leftRows.map Grid.ofRows
private theorem box17503_3_gram1079_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1079_run8 0 0 8 10 (-2980382994956) false = box17503_3_gram1079_left := by decide +kernel

private def box17503_3_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1079_run8 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1079_right : Option (Grid 11) := box17503_3_gram1079_rightRows.map Grid.ofRows
private theorem box17503_3_gram1079_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1079_run8 0 0 8 10 (-2980382994956) true = box17503_3_gram1079_right := by decide +kernel

private def box17503_3_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1079_left.bind (run row17503Orientation.signs 8 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285a94182a0a285918382a0a285a381a380))).map Grid.toRows)
private def box17503_3_gram1080_run0 : Option (Grid 11) := box17503_3_gram1080_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1080_run0_eq : (box17503_3_gram1079_left.bind (run row17503Orientation.signs 8 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285a94182a0a285918382a0a285a381a380)) = box17503_3_gram1080_run0 := by decide +kernel

private def box17503_3_gram1080_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1080_run0.bind (run row17503Orientation.signs 8 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285))).map Grid.toRows)
private def box17503_3_gram1080_run8 : Option (Grid 11) := box17503_3_gram1080_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1080_run8_eq : (box17503_3_gram1080_run0.bind (run row17503Orientation.signs 8 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285)) = box17503_3_gram1080_run8 := by decide +kernel

private def box17503_3_gram1080_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1080_run8.bind (run row17503Orientation.signs 8 0x312021a4429342a0324093a892a84298a285a941923182a0))).map Grid.toRows)
private def box17503_3_gram1080_run16 : Option (Grid 11) := box17503_3_gram1080_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1080_run16_eq : (box17503_3_gram1080_run8.bind (run row17503Orientation.signs 8 0x312021a4429342a0324093a892a84298a285a941923182a0)) = box17503_3_gram1080_run16 := by decide +kernel

private def box17503_3_gram1080_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1080_run16.bind (run row17503Orientation.signs 4 0x312021a4429342a0))).map Grid.toRows)
private def box17503_3_gram1080_run24 : Option (Grid 11) := box17503_3_gram1080_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1080_run24_eq : (box17503_3_gram1080_run16.bind (run row17503Orientation.signs 4 0x312021a4429342a0)) = box17503_3_gram1080_run24 := by decide +kernel

private theorem box17503_3_gram1080_run : box17503_3_gram1079_left.bind (run row17503Orientation.signs 28 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285a94182a0a285918382a0a285a381a380) = box17503_3_gram1080_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285a94182a0a285918382a0a285a381a380 box17503_3_gram1080_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285 box17503_3_gram1080_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a4429342a0324093a892a84298a285a941923182a0 box17503_3_gram1080_run16_eq (box17503_3_gram1080_run24_eq)))

def box17503_3_gram1080 : Tree 11 := .close 28 0x312021a4429342a0324093a892a84298a285a941923182a042a0213032a8a285918382a093a8a285a94182a0a285918382a0a285a381a380
private theorem box17503_3_gram1080_checked : box17503_3_gram1080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1079_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1080_run (by decide +kernel)

private def box17503_3_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1079_right.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a093a853a851a8439884a1a381a081a380))).map Grid.toRows)
private def box17503_3_gram1081_run0 : Option (Grid 11) := box17503_3_gram1081_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1081_run0_eq : (box17503_3_gram1079_right.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a093a853a851a8439884a1a381a081a380)) = box17503_3_gram1081_run0 := by decide +kernel

private def box17503_3_gram1081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1081_run0.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a0))).map Grid.toRows)
private def box17503_3_gram1081_run8 : Option (Grid 11) := box17503_3_gram1081_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1081_run8_eq : (box17503_3_gram1081_run0.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a0)) = box17503_3_gram1081_run8 := by decide +kernel

private def box17503_3_gram1081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1081_run8.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a38021303285))).map Grid.toRows)
private def box17503_3_gram1081_run16 : Option (Grid 11) := box17503_3_gram1081_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1081_run16_eq : (box17503_3_gram1081_run8.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a38021303285)) = box17503_3_gram1081_run16 := by decide +kernel

private def box17503_3_gram1081_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1081_run16.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1))).map Grid.toRows)
private def box17503_3_gram1081_run24 : Option (Grid 11) := box17503_3_gram1081_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1081_run24_eq : (box17503_3_gram1081_run16.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1)) = box17503_3_gram1081_run24 := by decide +kernel

private def box17503_3_gram1081_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1081_run24.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a94192314031))).map Grid.toRows)
private def box17503_3_gram1081_run32 : Option (Grid 11) := box17503_3_gram1081_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1081_run32_eq : (box17503_3_gram1081_run24.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a94192314031)) = box17503_3_gram1081_run32 := by decide +kernel

private def box17503_3_gram1081_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1081_run32.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a8))).map Grid.toRows)
private def box17503_3_gram1081_run40 : Option (Grid 11) := box17503_3_gram1081_run40Rows.map Grid.ofRows
private theorem box17503_3_gram1081_run40_eq : (box17503_3_gram1081_run32.bind (run row17503Orientation.signs 8 0x6073639260929062603292312130321090a870a82193a9413240213093a8)) = box17503_3_gram1081_run40 := by decide +kernel

private def box17503_3_gram1081_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1081_run40.bind (run row17503Orientation.signs 7 0x6073639260929062603292312130))).map Grid.toRows)
private def box17503_3_gram1081_run48 : Option (Grid 11) := box17503_3_gram1081_run48Rows.map Grid.ofRows
private theorem box17503_3_gram1081_run48_eq : (box17503_3_gram1081_run40.bind (run row17503Orientation.signs 7 0x6073639260929062603292312130)) = box17503_3_gram1081_run48 := by decide +kernel

private theorem box17503_3_gram1081_run : box17503_3_gram1079_right.bind (run row17503Orientation.signs 55 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a093a853a851a8439884a1a381a081a380) = box17503_3_gram1081_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a093a853a851a8439884a1a381a081a380 box17503_3_gram1081_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a0 box17503_3_gram1081_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a38021303285 box17503_3_gram1081_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1 box17503_3_gram1081_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a94192314031 box17503_3_gram1081_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x6073639260929062603292312130321090a870a82193a9413240213093a8 box17503_3_gram1081_run40_eq (box17503_3_gram1081_run48_eq))))))

def box17503_3_gram1081 : Tree 11 := .close 55 0x6073639260929062603292312130321090a870a82193a9413240213093a84298328587a391834251a9419231403182a0213093a8439832859184a08454a1a981a251a94184a082a0a3802130328551a49184a084918354a1a251403182a093a853a851a8439884a1a381a081a380
private theorem box17503_3_gram1081_checked : box17503_3_gram1081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1079_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1081_run (by decide +kernel)

def box17503_3_gram1079 : Tree 11 := .split 14 0xa251a94182a051a454a1a251903151a851a4918484a154a140a1a081 8 10 (-2980382994956) box17503_3_gram1080 box17503_3_gram1081
private theorem box17503_3_gram1079_checked : box17503_3_gram1079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1078_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1079_run box17503_3_gram1079_left_eq box17503_3_gram1079_right_eq box17503_3_gram1080_checked box17503_3_gram1081_checked

private def box17503_3_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1078_right.bind (run row17503Orientation.signs 8 0x82a0a25151a4918484a154a140a1a371a041))).map Grid.toRows)
private def box17503_3_gram1082_run0 : Option (Grid 11) := box17503_3_gram1082_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1082_run0_eq : (box17503_3_gram1078_right.bind (run row17503Orientation.signs 8 0x82a0a25151a4918484a154a140a1a371a041)) = box17503_3_gram1082_run0 := by decide +kernel

private def box17503_3_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1082_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_3_gram1082_run8 : Option (Grid 11) := box17503_3_gram1082_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1082_run8_eq : (box17503_3_gram1082_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_3_gram1082_run8 := by decide +kernel

private theorem box17503_3_gram1082_run : box17503_3_gram1078_right.bind (run row17503Orientation.signs 9 0x82a0a25151a4918484a154a140a1a371a041) = box17503_3_gram1082_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a25151a4918484a154a140a1a371a041 box17503_3_gram1082_run0_eq (box17503_3_gram1082_run8_eq)

private def box17503_3_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1082_run8 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1082_left : Option (Grid 11) := box17503_3_gram1082_leftRows.map Grid.ofRows
private theorem box17503_3_gram1082_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1082_run8 0 0 8 10 (-2980382994956) false = box17503_3_gram1082_left := by decide +kernel

private def box17503_3_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1082_run8 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1082_right : Option (Grid 11) := box17503_3_gram1082_rightRows.map Grid.ofRows
private theorem box17503_3_gram1082_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1082_run8 0 0 8 10 (-2980382994956) true = box17503_3_gram1082_right := by decide +kernel

private def box17503_3_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1082_left.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a28582a0a285a94182a053a851a8a285a381))).map Grid.toRows)
private def box17503_3_gram1083_run0 : Option (Grid 11) := box17503_3_gram1083_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1083_run0_eq : (box17503_3_gram1082_left.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a28582a0a285a94182a053a851a8a285a381)) = box17503_3_gram1083_run0 := by decide +kernel

private def box17503_3_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1083_run0.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a285))).map Grid.toRows)
private def box17503_3_gram1083_run8 : Option (Grid 11) := box17503_3_gram1083_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1083_run8_eq : (box17503_3_gram1083_run0.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a285)) = box17503_3_gram1083_run8 := by decide +kernel

private def box17503_3_gram1083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1083_run8.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a941))).map Grid.toRows)
private def box17503_3_gram1083_run16 : Option (Grid 11) := box17503_3_gram1083_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1083_run16_eq : (box17503_3_gram1083_run8.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a941)) = box17503_3_gram1083_run16 := by decide +kernel

private def box17503_3_gram1083_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1083_run16.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_3_gram1083_run24 : Option (Grid 11) := box17503_3_gram1083_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1083_run24_eq : (box17503_3_gram1083_run16.bind (run row17503Orientation.signs 8 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a285)) = box17503_3_gram1083_run24 := by decide +kernel

private def box17503_3_gram1083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1083_run24.bind (run row17503Orientation.signs 7 0x4298425193a892a8a285a94182a0))).map Grid.toRows)
private def box17503_3_gram1083_run32 : Option (Grid 11) := box17503_3_gram1083_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1083_run32_eq : (box17503_3_gram1083_run24.bind (run row17503Orientation.signs 7 0x4298425193a892a8a285a94182a0)) = box17503_3_gram1083_run32 := by decide +kernel

private theorem box17503_3_gram1083_run : box17503_3_gram1082_left.bind (run row17503Orientation.signs 39 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a28582a0a285a94182a053a851a8a285a381) = box17503_3_gram1083_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a28582a0a285a94182a053a851a8a285a381 box17503_3_gram1083_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a285 box17503_3_gram1083_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a941 box17503_3_gram1083_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a285 box17503_3_gram1083_run24_eq (box17503_3_gram1083_run32_eq))))

private def box17503_3_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1083_run32 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1083_left : Option (Grid 11) := box17503_3_gram1083_leftRows.map Grid.ofRows
private theorem box17503_3_gram1083_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1083_run32 0 0 1 8 (158596804176731) false = box17503_3_gram1083_left := by decide +kernel

private def box17503_3_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1083_run32 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1083_right : Option (Grid 11) := box17503_3_gram1083_rightRows.map Grid.ofRows
private theorem box17503_3_gram1083_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1083_run32 0 0 1 8 (158596804176731) true = box17503_3_gram1083_right := by decide +kernel

private def box17503_3_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1083_left.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a943a38143813240))).map Grid.toRows)
private def box17503_3_gram1084_run0 : Option (Grid 11) := box17503_3_gram1084_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1084_run0_eq : (box17503_3_gram1083_left.bind (run row17503Orientation.signs 8 0x312032a993a821a44293a943a38143813240)) = box17503_3_gram1084_run0 := by decide +kernel

private def box17503_3_gram1084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1084_run0.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_3_gram1084_run8 : Option (Grid 11) := box17503_3_gram1084_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1084_run8_eq : (box17503_3_gram1084_run0.bind (run row17503Orientation.signs 1 0x3120)) = box17503_3_gram1084_run8 := by decide +kernel

private theorem box17503_3_gram1084_run : box17503_3_gram1083_left.bind (run row17503Orientation.signs 9 0x312032a993a821a44293a943a38143813240) = box17503_3_gram1084_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x312032a993a821a44293a943a38143813240 box17503_3_gram1084_run0_eq (box17503_3_gram1084_run8_eq)

def box17503_3_gram1084 : Tree 11 := .close 9 0x312032a993a821a44293a943a38143813240
private theorem box17503_3_gram1084_checked : box17503_3_gram1084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1083_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1084_run (by decide +kernel)

private def box17503_3_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1083_right.bind (run row17503Orientation.signs 8 0x321032a993a821a44293a943a381438132402130))).map Grid.toRows)
private def box17503_3_gram1085_run0 : Option (Grid 11) := box17503_3_gram1085_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1085_run0_eq : (box17503_3_gram1083_right.bind (run row17503Orientation.signs 8 0x321032a993a821a44293a943a381438132402130)) = box17503_3_gram1085_run0 := by decide +kernel

private def box17503_3_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1085_run0.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_3_gram1085_run8 : Option (Grid 11) := box17503_3_gram1085_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1085_run8_eq : (box17503_3_gram1085_run0.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_3_gram1085_run8 := by decide +kernel

private theorem box17503_3_gram1085_run : box17503_3_gram1083_right.bind (run row17503Orientation.signs 10 0x321032a993a821a44293a943a381438132402130) = box17503_3_gram1085_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x321032a993a821a44293a943a381438132402130 box17503_3_gram1085_run0_eq (box17503_3_gram1085_run8_eq)

def box17503_3_gram1085 : Tree 11 := .close 10 0x321032a993a821a44293a943a381438132402130
private theorem box17503_3_gram1085_checked : box17503_3_gram1085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1083_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1085_run (by decide +kernel)

def box17503_3_gram1083 : Tree 11 := .split 39 0x4298425193a892a8a285a94182a0a285918382a0a28582a0a28582a0a28582a093a832a8a2859285954354a1a94182a0a28551a4918354a182a093a8a28582a0a285a94182a053a851a8a285a381 1 8 (158596804176731) box17503_3_gram1084 box17503_3_gram1085
private theorem box17503_3_gram1083_checked : box17503_3_gram1083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1082_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1083_run box17503_3_gram1083_left_eq box17503_3_gram1083_right_eq box17503_3_gram1084_checked box17503_3_gram1085_checked

private def box17503_3_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1082_right.bind (run row17503Orientation.signs 8 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251a941903153a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_3_gram1086_run0 : Option (Grid 11) := box17503_3_gram1086_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1086_run0_eq : (box17503_3_gram1082_right.bind (run row17503Orientation.signs 8 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251a941903153a851a8918484a1a381a081)) = box17503_3_gram1086_run0 := by decide +kernel

private def box17503_3_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1086_run0.bind (run row17503Orientation.signs 8 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251))).map Grid.toRows)
private def box17503_3_gram1086_run8 : Option (Grid 11) := box17503_3_gram1086_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1086_run8_eq : (box17503_3_gram1086_run0.bind (run row17503Orientation.signs 8 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251)) = box17503_3_gram1086_run8 := by decide +kernel

private def box17503_3_gram1086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1086_run8.bind (run row17503Orientation.signs 8 0x93a8328554a150a1a251a94182a02130328551a4))).map Grid.toRows)
private def box17503_3_gram1086_run16 : Option (Grid 11) := box17503_3_gram1086_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1086_run16_eq : (box17503_3_gram1086_run8.bind (run row17503Orientation.signs 8 0x93a8328554a150a1a251a94182a02130328551a4)) = box17503_3_gram1086_run16 := by decide +kernel

private def box17503_3_gram1086_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1086_run16.bind (run row17503Orientation.signs 2 0x93a83285))).map Grid.toRows)
private def box17503_3_gram1086_run24 : Option (Grid 11) := box17503_3_gram1086_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1086_run24_eq : (box17503_3_gram1086_run16.bind (run row17503Orientation.signs 2 0x93a83285)) = box17503_3_gram1086_run24 := by decide +kernel

private theorem box17503_3_gram1086_run : box17503_3_gram1082_right.bind (run row17503Orientation.signs 26 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251a941903153a851a8918484a1a381a081) = box17503_3_gram1086_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251a941903153a851a8918484a1a381a081 box17503_3_gram1086_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251 box17503_3_gram1086_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8328554a150a1a251a94182a02130328551a4 box17503_3_gram1086_run16_eq (box17503_3_gram1086_run24_eq)))

private def box17503_3_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1086_run24 0 0 1 8 (158596804176731) false).map Grid.toRows)
private def box17503_3_gram1086_left : Option (Grid 11) := box17503_3_gram1086_leftRows.map Grid.ofRows
private theorem box17503_3_gram1086_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1086_run24 0 0 1 8 (158596804176731) false = box17503_3_gram1086_left := by decide +kernel

private def box17503_3_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1086_run24 0 0 1 8 (158596804176731) true).map Grid.toRows)
private def box17503_3_gram1086_right : Option (Grid 11) := box17503_3_gram1086_rightRows.map Grid.ofRows
private theorem box17503_3_gram1086_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1086_run24 0 0 1 8 (158596804176731) true = box17503_3_gram1086_right := by decide +kernel

private def box17503_3_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1086_left.bind (run row17503Orientation.signs 8 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1a981a3814381a0814251803182a02130))).map Grid.toRows)
private def box17503_3_gram1087_run0 : Option (Grid 11) := box17503_3_gram1087_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1087_run0_eq : (box17503_3_gram1086_left.bind (run row17503Orientation.signs 8 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1a981a3814381a0814251803182a02130)) = box17503_3_gram1087_run0 := by decide +kernel

private def box17503_3_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1087_run0.bind (run row17503Orientation.signs 8 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1))).map Grid.toRows)
private def box17503_3_gram1087_run8 : Option (Grid 11) := box17503_3_gram1087_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1087_run8_eq : (box17503_3_gram1087_run0.bind (run row17503Orientation.signs 8 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1)) = box17503_3_gram1087_run8 := by decide +kernel

private def box17503_3_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1087_run8.bind (run row17503Orientation.signs 8 0x607363926092905295a192313240213095a893a891a890a870a840a8))).map Grid.toRows)
private def box17503_3_gram1087_run16 : Option (Grid 11) := box17503_3_gram1087_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1087_run16_eq : (box17503_3_gram1087_run8.bind (run row17503Orientation.signs 8 0x607363926092905295a192313240213095a893a891a890a870a840a8)) = box17503_3_gram1087_run16 := by decide +kernel

private def box17503_3_gram1087_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1087_run16.bind (run row17503Orientation.signs 6 0x607363926092905295a19231))).map Grid.toRows)
private def box17503_3_gram1087_run24 : Option (Grid 11) := box17503_3_gram1087_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1087_run24_eq : (box17503_3_gram1087_run16.bind (run row17503Orientation.signs 6 0x607363926092905295a19231)) = box17503_3_gram1087_run24 := by decide +kernel

private theorem box17503_3_gram1087_run : box17503_3_gram1086_left.bind (run row17503Orientation.signs 30 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1a981a3814381a0814251803182a02130) = box17503_3_gram1087_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1a981a3814381a0814251803182a02130 box17503_3_gram1087_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1 box17503_3_gram1087_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x607363926092905295a192313240213095a893a891a890a870a840a8 box17503_3_gram1087_run16_eq (box17503_3_gram1087_run24_eq)))

def box17503_3_gram1087 : Tree 11 := .close 30 0x607363926092905295a192313240213095a893a891a890a870a840a842989285328595a4a98487a3a94384a1a981a3814381a0814251803182a02130
private theorem box17503_3_gram1087_checked : box17503_3_gram1087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1086_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1087_run (by decide +kernel)

private def box17503_3_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1086_right.bind (run row17503Orientation.signs 8 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a19581a3814381508140814251803182a0))).map Grid.toRows)
private def box17503_3_gram1088_run0 : Option (Grid 11) := box17503_3_gram1088_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1088_run0_eq : (box17503_3_gram1086_right.bind (run row17503Orientation.signs 8 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a19581a3814381508140814251803182a0)) = box17503_3_gram1088_run0 := by decide +kernel

private def box17503_3_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1088_run0.bind (run row17503Orientation.signs 8 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a1))).map Grid.toRows)
private def box17503_3_gram1088_run8 : Option (Grid 11) := box17503_3_gram1088_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1088_run8_eq : (box17503_3_gram1088_run0.bind (run row17503Orientation.signs 8 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a1)) = box17503_3_gram1088_run8 := by decide +kernel

private def box17503_3_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1088_run8.bind (run row17503Orientation.signs 8 0x4098809490529541923140313240213095a891a851a84398))).map Grid.toRows)
private def box17503_3_gram1088_run16 : Option (Grid 11) := box17503_3_gram1088_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1088_run16_eq : (box17503_3_gram1088_run8.bind (run row17503Orientation.signs 8 0x4098809490529541923140313240213095a891a851a84398)) = box17503_3_gram1088_run16 := by decide +kernel

private def box17503_3_gram1088_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1088_run16.bind (run row17503Orientation.signs 4 0x4098809490529541))).map Grid.toRows)
private def box17503_3_gram1088_run24 : Option (Grid 11) := box17503_3_gram1088_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1088_run24_eq : (box17503_3_gram1088_run16.bind (run row17503Orientation.signs 4 0x4098809490529541)) = box17503_3_gram1088_run24 := by decide +kernel

private theorem box17503_3_gram1088_run : box17503_3_gram1086_right.bind (run row17503Orientation.signs 28 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a19581a3814381508140814251803182a0) = box17503_3_gram1088_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a19581a3814381508140814251803182a0 box17503_3_gram1088_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a1 box17503_3_gram1088_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490529541923140313240213095a891a851a84398 box17503_3_gram1088_run16_eq (box17503_3_gram1088_run24_eq)))

def box17503_3_gram1088 : Tree 11 := .close 28 0x4098809490529541923140313240213095a891a851a84398429892853285a984a9839183a94384a19581a3814381508140814251803182a0
private theorem box17503_3_gram1088_checked : box17503_3_gram1088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1086_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1088_run (by decide +kernel)

def box17503_3_gram1086 : Tree 11 := .split 26 0x93a8328554a150a1a251a94182a02130328551a4918354a1a25182a093a851a454a1a251a941903153a851a8918484a1a381a081 1 8 (158596804176731) box17503_3_gram1087 box17503_3_gram1088
private theorem box17503_3_gram1086_checked : box17503_3_gram1086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1082_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1086_run box17503_3_gram1086_left_eq box17503_3_gram1086_right_eq box17503_3_gram1087_checked box17503_3_gram1088_checked

def box17503_3_gram1082 : Tree 11 := .split 9 0x82a0a25151a4918484a154a140a1a371a041 8 10 (-2980382994956) box17503_3_gram1083 box17503_3_gram1086
private theorem box17503_3_gram1082_checked : box17503_3_gram1082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1078_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1082_run box17503_3_gram1082_left_eq box17503_3_gram1082_right_eq box17503_3_gram1083_checked box17503_3_gram1086_checked

def box17503_3_gram1078 : Tree 11 := .split 6 0x9381918393814381a0818031 1 10 (157345831954457) box17503_3_gram1079 box17503_3_gram1082
private theorem box17503_3_gram1078_checked : box17503_3_gram1078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1077_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1078_run box17503_3_gram1078_left_eq box17503_3_gram1078_right_eq box17503_3_gram1079_checked box17503_3_gram1082_checked

private def box17503_3_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1077_right.bind (run row17503Orientation.signs 5 0x9031938191a491838031))).map Grid.toRows)
private def box17503_3_gram1089_run0 : Option (Grid 11) := box17503_3_gram1089_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1089_run0_eq : (box17503_3_gram1077_right.bind (run row17503Orientation.signs 5 0x9031938191a491838031)) = box17503_3_gram1089_run0 := by decide +kernel

private theorem box17503_3_gram1089_run : box17503_3_gram1077_right.bind (run row17503Orientation.signs 5 0x9031938191a491838031) = box17503_3_gram1089_run0 :=
  box17503_3_gram1089_run0_eq

private def box17503_3_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1089_run0 0 0 1 10 (157345831954457) false).map Grid.toRows)
private def box17503_3_gram1089_left : Option (Grid 11) := box17503_3_gram1089_leftRows.map Grid.ofRows
private theorem box17503_3_gram1089_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1089_run0 0 0 1 10 (157345831954457) false = box17503_3_gram1089_left := by decide +kernel

private def box17503_3_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1089_run0 0 0 1 10 (157345831954457) true).map Grid.toRows)
private def box17503_3_gram1089_right : Option (Grid 11) := box17503_3_gram1089_rightRows.map Grid.ofRows
private theorem box17503_3_gram1089_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1089_run0 0 0 1 10 (157345831954457) true = box17503_3_gram1089_right := by decide +kernel

private def box17503_3_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1089_left.bind (run row17503Orientation.signs 8 0x93a891a851a454a1a94151a4918393a854a1a251a94151a89183a371))).map Grid.toRows)
private def box17503_3_gram1090_run0 : Option (Grid 11) := box17503_3_gram1090_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1090_run0_eq : (box17503_3_gram1089_left.bind (run row17503Orientation.signs 8 0x93a891a851a454a1a94151a4918393a854a1a251a94151a89183a371)) = box17503_3_gram1090_run0 := by decide +kernel

private def box17503_3_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1090_run0.bind (run row17503Orientation.signs 6 0x93a891a851a454a1a94151a4))).map Grid.toRows)
private def box17503_3_gram1090_run8 : Option (Grid 11) := box17503_3_gram1090_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1090_run8_eq : (box17503_3_gram1090_run0.bind (run row17503Orientation.signs 6 0x93a891a851a454a1a94151a4)) = box17503_3_gram1090_run8 := by decide +kernel

private theorem box17503_3_gram1090_run : box17503_3_gram1089_left.bind (run row17503Orientation.signs 14 0x93a891a851a454a1a94151a4918393a854a1a251a94151a89183a371) = box17503_3_gram1090_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a891a851a454a1a94151a4918393a854a1a251a94151a89183a371 box17503_3_gram1090_run0_eq (box17503_3_gram1090_run8_eq)

private def box17503_3_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1090_run8 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1090_left : Option (Grid 11) := box17503_3_gram1090_leftRows.map Grid.ofRows
private theorem box17503_3_gram1090_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1090_run8 0 0 8 10 (-2980382994956) false = box17503_3_gram1090_left := by decide +kernel

private def box17503_3_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1090_run8 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1090_right : Option (Grid 11) := box17503_3_gram1090_rightRows.map Grid.ofRows
private theorem box17503_3_gram1090_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1090_run8 0 0 8 10 (-2980382994956) true = box17503_3_gram1090_right := by decide +kernel

private def box17503_3_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1090_left.bind (run row17503Orientation.signs 8 0x93a851a4918354a1a251a94193a891a851a8a2859183a381a941))).map Grid.toRows)
private def box17503_3_gram1091_run0 : Option (Grid 11) := box17503_3_gram1091_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1091_run0_eq : (box17503_3_gram1090_left.bind (run row17503Orientation.signs 8 0x93a851a4918354a1a251a94193a891a851a8a2859183a381a941)) = box17503_3_gram1091_run0 := by decide +kernel

private def box17503_3_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1091_run0.bind (run row17503Orientation.signs 5 0x93a851a4918354a1a251))).map Grid.toRows)
private def box17503_3_gram1091_run8 : Option (Grid 11) := box17503_3_gram1091_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1091_run8_eq : (box17503_3_gram1091_run0.bind (run row17503Orientation.signs 5 0x93a851a4918354a1a251)) = box17503_3_gram1091_run8 := by decide +kernel

private theorem box17503_3_gram1091_run : box17503_3_gram1090_left.bind (run row17503Orientation.signs 13 0x93a851a4918354a1a251a94193a891a851a8a2859183a381a941) = box17503_3_gram1091_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a851a4918354a1a251a94193a891a851a8a2859183a381a941 box17503_3_gram1091_run0_eq (box17503_3_gram1091_run8_eq)

private def box17503_3_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1091_run8 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram1091_left : Option (Grid 11) := box17503_3_gram1091_leftRows.map Grid.ofRows
private theorem box17503_3_gram1091_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1091_run8 0 0 1 8 (183490397521799) false = box17503_3_gram1091_left := by decide +kernel

private def box17503_3_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1091_run8 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram1091_right : Option (Grid 11) := box17503_3_gram1091_rightRows.map Grid.ofRows
private theorem box17503_3_gram1091_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1091_run8 0 0 1 8 (183490397521799) true = box17503_3_gram1091_right := by decide +kernel

private def box17503_3_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1091_left.bind (run row17503Orientation.signs 8 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a843989184918384a1a381a08150818031))).map Grid.toRows)
private def box17503_3_gram1092_run0 : Option (Grid 11) := box17503_3_gram1092_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1092_run0_eq : (box17503_3_gram1091_left.bind (run row17503Orientation.signs 8 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a843989184918384a1a381a08150818031)) = box17503_3_gram1092_run0 := by decide +kernel

private def box17503_3_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1092_run0.bind (run row17503Orientation.signs 8 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a8))).map Grid.toRows)
private def box17503_3_gram1092_run8 : Option (Grid 11) := box17503_3_gram1092_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1092_run8_eq : (box17503_3_gram1092_run0.bind (run row17503Orientation.signs 8 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a8)) = box17503_3_gram1092_run8 := by decide +kernel

private def box17503_3_gram1092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1092_run8.bind (run row17503Orientation.signs 8 0x409880948493409390529541403193a891a890a89285))).map Grid.toRows)
private def box17503_3_gram1092_run16 : Option (Grid 11) := box17503_3_gram1092_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1092_run16_eq : (box17503_3_gram1092_run8.bind (run row17503Orientation.signs 8 0x409880948493409390529541403193a891a890a89285)) = box17503_3_gram1092_run16 := by decide +kernel

private def box17503_3_gram1092_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1092_run16.bind (run row17503Orientation.signs 3 0x409880948493))).map Grid.toRows)
private def box17503_3_gram1092_run24 : Option (Grid 11) := box17503_3_gram1092_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1092_run24_eq : (box17503_3_gram1092_run16.bind (run row17503Orientation.signs 3 0x409880948493)) = box17503_3_gram1092_run24 := by decide +kernel

private theorem box17503_3_gram1092_run : box17503_3_gram1091_left.bind (run row17503Orientation.signs 27 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a843989184918384a1a381a08150818031) = box17503_3_gram1092_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a843989184918384a1a381a08150818031 box17503_3_gram1092_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a8 box17503_3_gram1092_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x409880948493409390529541403193a891a890a89285 box17503_3_gram1092_run16_eq (box17503_3_gram1092_run24_eq)))

def box17503_3_gram1092 : Tree 11 := .close 27 0x409880948493409390529541403193a891a890a8928591834381a941954182a093a851a850a843989184918384a1a381a08150818031
private theorem box17503_3_gram1092_checked : box17503_3_gram1092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1091_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1092_run (by decide +kernel)

private def box17503_3_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1091_right.bind (run row17503Orientation.signs 8 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184918384a140a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_3_gram1093_run0 : Option (Grid 11) := box17503_3_gram1093_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1093_run0_eq : (box17503_3_gram1091_right.bind (run row17503Orientation.signs 8 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184918384a140a1a381a0815081a9418031)) = box17503_3_gram1093_run0 := by decide +kernel

private def box17503_3_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1093_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184))).map Grid.toRows)
private def box17503_3_gram1093_run8 : Option (Grid 11) := box17503_3_gram1093_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1093_run8_eq : (box17503_3_gram1093_run0.bind (run row17503Orientation.signs 8 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184)) = box17503_3_gram1093_run8 := by decide +kernel

private def box17503_3_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1093_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905292a14381a251a941))).map Grid.toRows)
private def box17503_3_gram1093_run16 : Option (Grid 11) := box17503_3_gram1093_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1093_run16_eq : (box17503_3_gram1093_run8.bind (run row17503Orientation.signs 8 0x4098809484934093905292a14381a251a941)) = box17503_3_gram1093_run16 := by decide +kernel

private def box17503_3_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1093_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_3_gram1093_run24 : Option (Grid 11) := box17503_3_gram1093_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1093_run24_eq : (box17503_3_gram1093_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_3_gram1093_run24 := by decide +kernel

private theorem box17503_3_gram1093_run : box17503_3_gram1091_right.bind (run row17503Orientation.signs 25 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184918384a140a1a381a0815081a9418031) = box17503_3_gram1093_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184918384a140a1a381a0815081a9418031 box17503_3_gram1093_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184 box17503_3_gram1093_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809484934093905292a14381a251a941 box17503_3_gram1093_run16_eq (box17503_3_gram1093_run24_eq)))

def box17503_3_gram1093 : Tree 11 := .close 25 0x4098809484934093905292a14381a251a9419541215093a851a890a850a843989184918384a140a1a381a0815081a9418031
private theorem box17503_3_gram1093_checked : box17503_3_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1091_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1093_run (by decide +kernel)

def box17503_3_gram1091 : Tree 11 := .split 13 0x93a851a4918354a1a251a94193a891a851a8a2859183a381a941 1 8 (183490397521799) box17503_3_gram1092 box17503_3_gram1093
private theorem box17503_3_gram1091_checked : box17503_3_gram1091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1090_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1091_run box17503_3_gram1091_left_eq box17503_3_gram1091_right_eq box17503_3_gram1092_checked box17503_3_gram1093_checked

private def box17503_3_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1090_right.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a893a853a891a851a882a59183a081a941))).map Grid.toRows)
private def box17503_3_gram1094_run0 : Option (Grid 11) := box17503_3_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1094_run0_eq : (box17503_3_gram1090_right.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a893a853a891a851a882a59183a081a941)) = box17503_3_gram1094_run0 := by decide +kernel

private def box17503_3_gram1094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1094_run0.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a8))).map Grid.toRows)
private def box17503_3_gram1094_run8 : Option (Grid 11) := box17503_3_gram1094_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1094_run8_eq : (box17503_3_gram1094_run0.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a8)) = box17503_3_gram1094_run8 := by decide +kernel

private def box17503_3_gram1094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1094_run8.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5))).map Grid.toRows)
private def box17503_3_gram1094_run16 : Option (Grid 11) := box17503_3_gram1094_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1094_run16_eq : (box17503_3_gram1094_run8.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5)) = box17503_3_gram1094_run16 := by decide +kernel

private def box17503_3_gram1094_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1094_run16.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a1))).map Grid.toRows)
private def box17503_3_gram1094_run24 : Option (Grid 11) := box17503_3_gram1094_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1094_run24_eq : (box17503_3_gram1094_run16.bind (run row17503Orientation.signs 8 0x905250a1954191a890a8a098928551a49183905254a1)) = box17503_3_gram1094_run24 := by decide +kernel

private def box17503_3_gram1094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1094_run24.bind (run row17503Orientation.signs 3 0x905250a19541))).map Grid.toRows)
private def box17503_3_gram1094_run32 : Option (Grid 11) := box17503_3_gram1094_run32Rows.map Grid.ofRows
private theorem box17503_3_gram1094_run32_eq : (box17503_3_gram1094_run24.bind (run row17503Orientation.signs 3 0x905250a19541)) = box17503_3_gram1094_run32 := by decide +kernel

private theorem box17503_3_gram1094_run : box17503_3_gram1090_right.bind (run row17503Orientation.signs 35 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a893a853a891a851a882a59183a081a941) = box17503_3_gram1094_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a893a853a891a851a882a59183a081a941 box17503_3_gram1094_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a8 box17503_3_gram1094_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5 box17503_3_gram1094_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905250a1954191a890a8a098928551a49183905254a1 box17503_3_gram1094_run24_eq (box17503_3_gram1094_run32_eq))))

def box17503_3_gram1094 : Tree 11 := .close 35 0x905250a1954191a890a8a098928551a49183905254a150819251a9419541503193a891a882a5928551a4918354a1a251a941954195a893a853a891a851a882a59183a081a941
private theorem box17503_3_gram1094_checked : box17503_3_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1090_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1094_run (by decide +kernel)

def box17503_3_gram1090 : Tree 11 := .split 14 0x93a891a851a454a1a94151a4918393a854a1a251a94151a89183a371 8 10 (-2980382994956) box17503_3_gram1091 box17503_3_gram1094
private theorem box17503_3_gram1090_checked : box17503_3_gram1090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1089_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1090_run box17503_3_gram1090_left_eq box17503_3_gram1090_right_eq box17503_3_gram1091_checked box17503_3_gram1094_checked

private def box17503_3_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1089_right.bind (run row17503Orientation.signs 8 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a154a1a371a941))).map Grid.toRows)
private def box17503_3_gram1095_run0 : Option (Grid 11) := box17503_3_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1095_run0_eq : (box17503_3_gram1089_right.bind (run row17503Orientation.signs 8 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a154a1a371a941)) = box17503_3_gram1095_run0 := by decide +kernel

private def box17503_3_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1095_run0.bind (run row17503Orientation.signs 8 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a8))).map Grid.toRows)
private def box17503_3_gram1095_run8 : Option (Grid 11) := box17503_3_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1095_run8_eq : (box17503_3_gram1095_run0.bind (run row17503Orientation.signs 8 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a8)) = box17503_3_gram1095_run8 := by decide +kernel

private def box17503_3_gram1095_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1095_run8.bind (run row17503Orientation.signs 8 0x93a882a591a451a454a15081a251a94191a451a4918354a1))).map Grid.toRows)
private def box17503_3_gram1095_run16 : Option (Grid 11) := box17503_3_gram1095_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1095_run16_eq : (box17503_3_gram1095_run8.bind (run row17503Orientation.signs 8 0x93a882a591a451a454a15081a251a94191a451a4918354a1)) = box17503_3_gram1095_run16 := by decide +kernel

private def box17503_3_gram1095_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1095_run16.bind (run row17503Orientation.signs 4 0x93a882a591a451a4))).map Grid.toRows)
private def box17503_3_gram1095_run24 : Option (Grid 11) := box17503_3_gram1095_run24Rows.map Grid.ofRows
private theorem box17503_3_gram1095_run24_eq : (box17503_3_gram1095_run16.bind (run row17503Orientation.signs 4 0x93a882a591a451a4)) = box17503_3_gram1095_run24 := by decide +kernel

private theorem box17503_3_gram1095_run : box17503_3_gram1089_right.bind (run row17503Orientation.signs 28 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a154a1a371a941) = box17503_3_gram1095_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a154a1a371a941 box17503_3_gram1095_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a8 box17503_3_gram1095_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x93a882a591a451a454a15081a251a94191a451a4918354a1 box17503_3_gram1095_run16_eq (box17503_3_gram1095_run24_eq)))

private def box17503_3_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1095_run24 0 0 8 10 (-2980382994956) false).map Grid.toRows)
private def box17503_3_gram1095_left : Option (Grid 11) := box17503_3_gram1095_leftRows.map Grid.ofRows
private theorem box17503_3_gram1095_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1095_run24 0 0 8 10 (-2980382994956) false = box17503_3_gram1095_left := by decide +kernel

private def box17503_3_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1095_run24 0 0 8 10 (-2980382994956) true).map Grid.toRows)
private def box17503_3_gram1095_right : Option (Grid 11) := box17503_3_gram1095_rightRows.map Grid.ofRows
private theorem box17503_3_gram1095_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1095_run24 0 0 8 10 (-2980382994956) true = box17503_3_gram1095_right := by decide +kernel

private def box17503_3_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1095_left.bind (run row17503Orientation.signs 8 0x82a5928591a451a4918354a1a2519541503193a882a551a454a1a251a94153a851a89183))).map Grid.toRows)
private def box17503_3_gram1096_run0 : Option (Grid 11) := box17503_3_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1096_run0_eq : (box17503_3_gram1095_left.bind (run row17503Orientation.signs 8 0x82a5928591a451a4918354a1a2519541503193a882a551a454a1a251a94153a851a89183)) = box17503_3_gram1096_run0 := by decide +kernel

private def box17503_3_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1096_run0.bind (run row17503Orientation.signs 8 0x82a5928591a451a4918354a1a2519541503193a8))).map Grid.toRows)
private def box17503_3_gram1096_run8 : Option (Grid 11) := box17503_3_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1096_run8_eq : (box17503_3_gram1096_run0.bind (run row17503Orientation.signs 8 0x82a5928591a451a4918354a1a2519541503193a8)) = box17503_3_gram1096_run8 := by decide +kernel

private def box17503_3_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1096_run8.bind (run row17503Orientation.signs 2 0x82a59285))).map Grid.toRows)
private def box17503_3_gram1096_run16 : Option (Grid 11) := box17503_3_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1096_run16_eq : (box17503_3_gram1096_run8.bind (run row17503Orientation.signs 2 0x82a59285)) = box17503_3_gram1096_run16 := by decide +kernel

private theorem box17503_3_gram1096_run : box17503_3_gram1095_left.bind (run row17503Orientation.signs 18 0x82a5928591a451a4918354a1a2519541503193a882a551a454a1a251a94153a851a89183) = box17503_3_gram1096_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x82a5928591a451a4918354a1a2519541503193a882a551a454a1a251a94153a851a89183 box17503_3_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x82a5928591a451a4918354a1a2519541503193a8 box17503_3_gram1096_run8_eq (box17503_3_gram1096_run16_eq))

private def box17503_3_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1096_run16 0 0 1 8 (183490397521799) false).map Grid.toRows)
private def box17503_3_gram1096_left : Option (Grid 11) := box17503_3_gram1096_leftRows.map Grid.ofRows
private theorem box17503_3_gram1096_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1096_run16 0 0 1 8 (183490397521799) false = box17503_3_gram1096_left := by decide +kernel

private def box17503_3_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1096_run16 0 0 1 8 (183490397521799) true).map Grid.toRows)
private def box17503_3_gram1096_right : Option (Grid 11) := box17503_3_gram1096_rightRows.map Grid.ofRows
private theorem box17503_3_gram1096_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1096_run16 0 0 1 8 (183490397521799) true = box17503_3_gram1096_right := by decide +kernel

private def box17503_3_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1096_left.bind (run row17503Orientation.signs 8 0x9052954192a0918091a890a850a8a098a9439052a3814381a081508195418031))).map Grid.toRows)
private def box17503_3_gram1097_run0 : Option (Grid 11) := box17503_3_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1097_run0_eq : (box17503_3_gram1096_left.bind (run row17503Orientation.signs 8 0x9052954192a0918091a890a850a8a098a9439052a3814381a081508195418031)) = box17503_3_gram1097_run0 := by decide +kernel

private def box17503_3_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1097_run0.bind (run row17503Orientation.signs 8 0x9052954192a0918091a890a850a8a098))).map Grid.toRows)
private def box17503_3_gram1097_run8 : Option (Grid 11) := box17503_3_gram1097_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1097_run8_eq : (box17503_3_gram1097_run0.bind (run row17503Orientation.signs 8 0x9052954192a0918091a890a850a8a098)) = box17503_3_gram1097_run8 := by decide +kernel

private theorem box17503_3_gram1097_run : box17503_3_gram1096_left.bind (run row17503Orientation.signs 16 0x9052954192a0918091a890a850a8a098a9439052a3814381a081508195418031) = box17503_3_gram1097_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9052954192a0918091a890a850a8a098a9439052a3814381a081508195418031 box17503_3_gram1097_run0_eq (box17503_3_gram1097_run8_eq)

def box17503_3_gram1097 : Tree 11 := .close 16 0x9052954192a0918091a890a850a8a098a9439052a3814381a081508195418031
private theorem box17503_3_gram1097_checked : box17503_3_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1096_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1097_run (by decide +kernel)

private def box17503_3_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1096_right.bind (run row17503Orientation.signs 8 0x90525031952051a890a850a8a0989285a94395439052a38153814381a081508195418031))).map Grid.toRows)
private def box17503_3_gram1098_run0 : Option (Grid 11) := box17503_3_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1098_run0_eq : (box17503_3_gram1096_right.bind (run row17503Orientation.signs 8 0x90525031952051a890a850a8a0989285a94395439052a38153814381a081508195418031)) = box17503_3_gram1098_run0 := by decide +kernel

private def box17503_3_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1098_run0.bind (run row17503Orientation.signs 8 0x90525031952051a890a850a8a0989285a9439543))).map Grid.toRows)
private def box17503_3_gram1098_run8 : Option (Grid 11) := box17503_3_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1098_run8_eq : (box17503_3_gram1098_run0.bind (run row17503Orientation.signs 8 0x90525031952051a890a850a8a0989285a9439543)) = box17503_3_gram1098_run8 := by decide +kernel

private def box17503_3_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1098_run8.bind (run row17503Orientation.signs 2 0x90525031))).map Grid.toRows)
private def box17503_3_gram1098_run16 : Option (Grid 11) := box17503_3_gram1098_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1098_run16_eq : (box17503_3_gram1098_run8.bind (run row17503Orientation.signs 2 0x90525031)) = box17503_3_gram1098_run16 := by decide +kernel

private theorem box17503_3_gram1098_run : box17503_3_gram1096_right.bind (run row17503Orientation.signs 18 0x90525031952051a890a850a8a0989285a94395439052a38153814381a081508195418031) = box17503_3_gram1098_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x90525031952051a890a850a8a0989285a94395439052a38153814381a081508195418031 box17503_3_gram1098_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x90525031952051a890a850a8a0989285a9439543 box17503_3_gram1098_run8_eq (box17503_3_gram1098_run16_eq))

def box17503_3_gram1098 : Tree 11 := .close 18 0x90525031952051a890a850a8a0989285a94395439052a38153814381a081508195418031
private theorem box17503_3_gram1098_checked : box17503_3_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1096_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1098_run (by decide +kernel)

def box17503_3_gram1096 : Tree 11 := .split 18 0x82a5928591a451a4918354a1a2519541503193a882a551a454a1a251a94153a851a89183 1 8 (183490397521799) box17503_3_gram1097 box17503_3_gram1098
private theorem box17503_3_gram1096_checked : box17503_3_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1095_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1096_run box17503_3_gram1096_left_eq box17503_3_gram1096_right_eq box17503_3_gram1097_checked box17503_3_gram1098_checked

private def box17503_3_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1095_right.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541))).map Grid.toRows)
private def box17503_3_gram1099_run0 : Option (Grid 11) := box17503_3_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_3_gram1099_run0_eq : (box17503_3_gram1095_right.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541)) = box17503_3_gram1099_run0 := by decide +kernel

private def box17503_3_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1099_run0.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a8))).map Grid.toRows)
private def box17503_3_gram1099_run8 : Option (Grid 11) := box17503_3_gram1099_run8Rows.map Grid.ofRows
private theorem box17503_3_gram1099_run8_eq : (box17503_3_gram1099_run0.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a8)) = box17503_3_gram1099_run8 := by decide +kernel

private def box17503_3_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1099_run8.bind (run row17503Orientation.signs 1 0x8490))).map Grid.toRows)
private def box17503_3_gram1099_run16 : Option (Grid 11) := box17503_3_gram1099_run16Rows.map Grid.ofRows
private theorem box17503_3_gram1099_run16_eq : (box17503_3_gram1099_run8.bind (run row17503Orientation.signs 1 0x8490)) = box17503_3_gram1099_run16 := by decide +kernel

private theorem box17503_3_gram1099_run : box17503_3_gram1095_right.bind (run row17503Orientation.signs 17 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541) = box17503_3_gram1099_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541 box17503_3_gram1099_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8490409884a5905254a140519541503195a8 box17503_3_gram1099_run8_eq (box17503_3_gram1099_run16_eq))

def box17503_3_gram1099 : Tree 11 := .close 17 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541
private theorem box17503_3_gram1099_checked : box17503_3_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1095_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram1099_run (by decide +kernel)

def box17503_3_gram1095 : Tree 11 := .split 28 0x93a882a591a451a454a15081a251a94191a451a4918354a1a94193a891a451a4918354a1a94193a851a891a451a4918384a154a1a371a941 8 10 (-2980382994956) box17503_3_gram1096 box17503_3_gram1099
private theorem box17503_3_gram1095_checked : box17503_3_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1089_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1095_run box17503_3_gram1095_left_eq box17503_3_gram1095_right_eq box17503_3_gram1096_checked box17503_3_gram1099_checked

def box17503_3_gram1089 : Tree 11 := .split 5 0x9031938191a491838031 1 10 (157345831954457) box17503_3_gram1090 box17503_3_gram1095
private theorem box17503_3_gram1089_checked : box17503_3_gram1089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1077_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1089_run box17503_3_gram1089_left_eq box17503_3_gram1089_right_eq box17503_3_gram1090_checked box17503_3_gram1095_checked

def box17503_3_gram1077 : Tree 11 := .split 5 0x84a554a151a451a8a083 1 8 (171043600849265) box17503_3_gram1078 box17503_3_gram1089
theorem box17503_3_gram1077_checked : box17503_3_gram1077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram1047_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram1077_run box17503_3_gram1077_left_eq box17503_3_gram1077_right_eq box17503_3_gram1078_checked box17503_3_gram1089_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

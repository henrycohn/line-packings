module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1346_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram1372_run0 : Option (Grid 12) := box27686_17_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1372_run0_eq : (box27686_17_gram1346_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram1372_run0 := by decide +kernel

private theorem box27686_17_gram1372_run : box27686_17_gram1346_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram1372_run0 :=
  box27686_17_gram1372_run0_eq

private def box27686_17_gram1372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1372_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram1372_left : Option (Grid 12) := box27686_17_gram1372_leftRows.map Grid.ofRows
private theorem box27686_17_gram1372_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1372_run0 0 0 3 7 (75957669076354) false = box27686_17_gram1372_left := by decide +kernel

private def box27686_17_gram1372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1372_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram1372_right : Option (Grid 12) := box27686_17_gram1372_rightRows.map Grid.ofRows
private theorem box27686_17_gram1372_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1372_run0 0 0 3 7 (75957669076354) true = box27686_17_gram1372_right := by decide +kernel

private def box27686_17_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1372_left.bind (run row27686Orientation.signs 3 0x923043a7a371))).map Grid.toRows)
private def box27686_17_gram1373_run0 : Option (Grid 12) := box27686_17_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1373_run0_eq : (box27686_17_gram1372_left.bind (run row27686Orientation.signs 3 0x923043a7a371)) = box27686_17_gram1373_run0 := by decide +kernel

private theorem box27686_17_gram1373_run : box27686_17_gram1372_left.bind (run row27686Orientation.signs 3 0x923043a7a371) = box27686_17_gram1373_run0 :=
  box27686_17_gram1373_run0_eq

private def box27686_17_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1373_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1373_left : Option (Grid 12) := box27686_17_gram1373_leftRows.map Grid.ofRows
private theorem box27686_17_gram1373_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1373_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1373_left := by decide +kernel

private def box27686_17_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1373_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1373_right : Option (Grid 12) := box27686_17_gram1373_rightRows.map Grid.ofRows
private theorem box27686_17_gram1373_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1373_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1373_right := by decide +kernel

private def box27686_17_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1373_left.bind (run row27686Orientation.signs 11 0x637276536372537132705073a07275a1437197317031))).map Grid.toRows)
private def box27686_17_gram1374_run0 : Option (Grid 12) := box27686_17_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1374_run0_eq : (box27686_17_gram1373_left.bind (run row27686Orientation.signs 11 0x637276536372537132705073a07275a1437197317031)) = box27686_17_gram1374_run0 := by decide +kernel

private theorem box27686_17_gram1374_run : box27686_17_gram1373_left.bind (run row27686Orientation.signs 11 0x637276536372537132705073a07275a1437197317031) = box27686_17_gram1374_run0 :=
  box27686_17_gram1374_run0_eq

private def box27686_17_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1374_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1374_left : Option (Grid 12) := box27686_17_gram1374_leftRows.map Grid.ofRows
private theorem box27686_17_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1374_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1374_left := by decide +kernel

private def box27686_17_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1374_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1374_right : Option (Grid 12) := box27686_17_gram1374_rightRows.map Grid.ofRows
private theorem box27686_17_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1374_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1374_right := by decide +kernel

private def box27686_17_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1374_left.bind (run row27686Orientation.signs 12 0xa05150319840403184a743a7807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_17_gram1375_run0 : Option (Grid 12) := box27686_17_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1375_run0_eq : (box27686_17_gram1374_left.bind (run row27686Orientation.signs 12 0xa05150319840403184a743a7807387a175a182a1a471a371)) = box27686_17_gram1375_run0 := by decide +kernel

private theorem box27686_17_gram1375_run : box27686_17_gram1374_left.bind (run row27686Orientation.signs 12 0xa05150319840403184a743a7807387a175a182a1a471a371) = box27686_17_gram1375_run0 :=
  box27686_17_gram1375_run0_eq

private def box27686_17_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1375_run0 0 0 3 7 (69996071929783) false).map Grid.toRows)
private def box27686_17_gram1375_left : Option (Grid 12) := box27686_17_gram1375_leftRows.map Grid.ofRows
private theorem box27686_17_gram1375_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1375_run0 0 0 3 7 (69996071929783) false = box27686_17_gram1375_left := by decide +kernel

private def box27686_17_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1375_run0 0 0 3 7 (69996071929783) true).map Grid.toRows)
private def box27686_17_gram1375_right : Option (Grid 12) := box27686_17_gram1375_rightRows.map Grid.ofRows
private theorem box27686_17_gram1375_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1375_run0 0 0 3 7 (69996071929783) true = box27686_17_gram1375_right := by decide +kernel

private def box27686_17_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1375_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758193987396719571973186217621974061a581939873827321738073a65391439043769296726352403192a03270a9409840974084a743a787a380a38493a27352739043a072a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1376_run0 : Option (Grid 12) := box27686_17_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1376_run0_eq : (box27686_17_gram1375_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6967561758193987396719571973186217621974061a581939873827321738073a65391439043769296726352403192a03270a9409840974084a743a787a380a38493a27352739043a072a3715371437170313270)) = box27686_17_gram1376_run0 := by decide +kernel

private def box27686_17_gram1376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1376_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b898b69675617581939873967195719731862176219740))).map Grid.toRows)
private def box27686_17_gram1376_run32 : Option (Grid 12) := box27686_17_gram1376_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1376_run32_eq : (box27686_17_gram1376_run0.bind (run row27686Orientation.signs 16 0x70627681608186b996b898b69675617581939873967195719731862176219740)) = box27686_17_gram1376_run32 := by decide +kernel

private theorem box27686_17_gram1376_run : box27686_17_gram1375_left.bind (run row27686Orientation.signs 48 0x70627681608186b996b898b6967561758193987396719571973186217621974061a581939873827321738073a65391439043769296726352403192a03270a9409840974084a743a787a380a38493a27352739043a072a3715371437170313270) = box27686_17_gram1376_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x70627681608186b996b898b6967561758193987396719571973186217621974061a581939873827321738073a65391439043769296726352403192a03270a9409840974084a743a787a380a38493a27352739043a072a3715371437170313270 box27686_17_gram1376_run0_eq (box27686_17_gram1376_run32_eq)

def box27686_17_gram1376 : Tree 12 := .close 48 0x70627681608186b996b898b6967561758193987396719571973186217621974061a581939873827321738073a65391439043769296726352403192a03270a9409840974084a743a787a380a38493a27352739043a072a3715371437170313270
private theorem box27686_17_gram1376_checked : box27686_17_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1375_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1376_run (by decide +kernel)

private def box27686_17_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1375_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675617581939873967195718621762198a0974061a58193827321738073a653765391439043635240313270a940984084a743a732a787a380a35273a073a371537170313270))).map Grid.toRows)
private def box27686_17_gram1377_run0 : Option (Grid 12) := box27686_17_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1377_run0_eq : (box27686_17_gram1375_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69675617581939873967195718621762198a0974061a58193827321738073a653765391439043635240313270a940984084a743a732a787a380a35273a073a371537170313270)) = box27686_17_gram1377_run0 := by decide +kernel

private def box27686_17_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1377_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b898b6967561758193))).map Grid.toRows)
private def box27686_17_gram1377_run32 : Option (Grid 12) := box27686_17_gram1377_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1377_run32_eq : (box27686_17_gram1377_run0.bind (run row27686Orientation.signs 9 0x70627681608186b996b898b6967561758193)) = box27686_17_gram1377_run32 := by decide +kernel

private theorem box27686_17_gram1377_run : box27686_17_gram1375_right.bind (run row27686Orientation.signs 41 0x70627681608186b996b898b69675617581939873967195718621762198a0974061a58193827321738073a653765391439043635240313270a940984084a743a732a787a380a35273a073a371537170313270) = box27686_17_gram1377_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x70627681608186b996b898b69675617581939873967195718621762198a0974061a58193827321738073a653765391439043635240313270a940984084a743a732a787a380a35273a073a371537170313270 box27686_17_gram1377_run0_eq (box27686_17_gram1377_run32_eq)

def box27686_17_gram1377 : Tree 12 := .close 41 0x70627681608186b996b898b69675617581939873967195718621762198a0974061a58193827321738073a653765391439043635240313270a940984084a743a732a787a380a35273a073a371537170313270
private theorem box27686_17_gram1377_checked : box27686_17_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1375_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1377_run (by decide +kernel)

def box27686_17_gram1375 : Tree 12 := .split 12 0xa05150319840403184a743a7807387a175a182a1a471a371 3 7 (69996071929783) box27686_17_gram1376 box27686_17_gram1377
private theorem box27686_17_gram1375_checked : box27686_17_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1374_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1375_run box27686_17_gram1375_left_eq box27686_17_gram1375_right_eq box27686_17_gram1376_checked box27686_17_gram1377_checked

private def box27686_17_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1374_right.bind (run row27686Orientation.signs 32 0x61a5a671a94061a590a38273a671a651762132a0a940213021a761a590a3a273a671762132a06175a273762132a0a940213021a761a590a3a27376a2a62132a0a940213061a5a273a0515031a62132a021a761a5a2732173a65363525371403132a043a732a787a3a273527387a175a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram1378_run0 : Option (Grid 12) := box27686_17_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1378_run0_eq : (box27686_17_gram1374_right.bind (run row27686Orientation.signs 32 0x61a5a671a94061a590a38273a671a651762132a0a940213021a761a590a3a273a671762132a06175a273762132a0a940213021a761a590a3a27376a2a62132a0a940213061a5a273a0515031a62132a021a761a5a2732173a65363525371403132a043a732a787a3a273527387a175a1a471a371a051)) = box27686_17_gram1378_run0 := by decide +kernel

private def box27686_17_gram1378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1378_run0.bind (run row27686Orientation.signs 27 0x61a5a671a94061a590a38273a671a651762132a0a940213021a761a590a3a273a671762132a06175a273762132a0a940213021a761a5))).map Grid.toRows)
private def box27686_17_gram1378_run32 : Option (Grid 12) := box27686_17_gram1378_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1378_run32_eq : (box27686_17_gram1378_run0.bind (run row27686Orientation.signs 27 0x61a5a671a94061a590a38273a671a651762132a0a940213021a761a590a3a273a671762132a06175a273762132a0a940213021a761a5)) = box27686_17_gram1378_run32 := by decide +kernel

private theorem box27686_17_gram1378_run : box27686_17_gram1374_right.bind (run row27686Orientation.signs 59 0x61a5a671a94061a590a38273a671a651762132a0a940213021a761a590a3a273a671762132a06175a273762132a0a940213021a761a590a3a27376a2a62132a0a940213061a5a273a0515031a62132a021a761a5a2732173a65363525371403132a043a732a787a3a273527387a175a1a471a371a051) = box27686_17_gram1378_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x61a5a671a94061a590a38273a671a651762132a0a940213021a761a590a3a273a671762132a06175a273762132a0a940213021a761a590a3a27376a2a62132a0a940213061a5a273a0515031a62132a021a761a5a2732173a65363525371403132a043a732a787a3a273527387a175a1a471a371a051 box27686_17_gram1378_run0_eq (box27686_17_gram1378_run32_eq)

private def box27686_17_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1378_run32 0 0 3 7 (69996071929783) false).map Grid.toRows)
private def box27686_17_gram1378_left : Option (Grid 12) := box27686_17_gram1378_leftRows.map Grid.ofRows
private theorem box27686_17_gram1378_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1378_run32 0 0 3 7 (69996071929783) false = box27686_17_gram1378_left := by decide +kernel

private def box27686_17_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1378_run32 0 0 3 7 (69996071929783) true).map Grid.toRows)
private def box27686_17_gram1378_right : Option (Grid 12) := box27686_17_gram1378_rightRows.map Grid.ofRows
private theorem box27686_17_gram1378_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1378_run32 0 0 3 7 (69996071929783) true = box27686_17_gram1378_right := by decide +kernel

private def box27686_17_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1378_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3728732803296718261403186217621213086b921a798b661a5a27382738073a6719671a6218621762132a098409740213084a732a721a787a390a380a3a273827380739143a072a37143717031))).map Grid.toRows)
private def box27686_17_gram1379_run0 : Option (Grid 12) := box27686_17_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1379_run0_eq : (box27686_17_gram1378_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3728732803296718261403186217621213086b921a798b661a5a27382738073a6719671a6218621762132a098409740213084a732a721a787a390a380a3a273827380739143a072a37143717031)) = box27686_17_gram1379_run0 := by decide +kernel

private def box27686_17_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1379_run0.bind (run row27686Orientation.signs 11 0x409884a798b687a3a372873280329671826140318621))).map Grid.toRows)
private def box27686_17_gram1379_run32 : Option (Grid 12) := box27686_17_gram1379_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1379_run32_eq : (box27686_17_gram1379_run0.bind (run row27686Orientation.signs 11 0x409884a798b687a3a372873280329671826140318621)) = box27686_17_gram1379_run32 := by decide +kernel

private theorem box27686_17_gram1379_run : box27686_17_gram1378_left.bind (run row27686Orientation.signs 43 0x409884a798b687a3a3728732803296718261403186217621213086b921a798b661a5a27382738073a6719671a6218621762132a098409740213084a732a721a787a390a380a3a273827380739143a072a37143717031) = box27686_17_gram1379_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409884a798b687a3a3728732803296718261403186217621213086b921a798b661a5a27382738073a6719671a6218621762132a098409740213084a732a721a787a390a380a3a273827380739143a072a37143717031 box27686_17_gram1379_run0_eq (box27686_17_gram1379_run32_eq)

def box27686_17_gram1379 : Tree 12 := .close 43 0x409884a798b687a3a3728732803296718261403186217621213086b921a798b661a5a27382738073a6719671a6218621762132a098409740213084a732a721a787a390a380a3a273827380739143a072a37143717031
private theorem box27686_17_gram1379_checked : box27686_17_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1378_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1379_run (by decide +kernel)

private def box27686_17_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1378_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a02130321086b921a798b661a587a3a2738273a372a6719671a6218621762132a098409740213084a732a721a761a587a390a3a273827380739143a072a671a3714371826170318621))).map Grid.toRows)
private def box27686_17_gram1380_run0 : Option (Grid 12) := box27686_17_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1380_run0_eq : (box27686_17_gram1378_right.bind (run row27686Orientation.signs 32 0xa283a2738273a382a372826132a02130321086b921a798b661a587a3a2738273a372a6719671a6218621762132a098409740213084a732a721a761a587a390a3a273827380739143a072a671a3714371826170318621)) = box27686_17_gram1380_run0 := by decide +kernel

private def box27686_17_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1380_run0.bind (run row27686Orientation.signs 11 0xa283a2738273a382a372826132a02130321086b921a7))).map Grid.toRows)
private def box27686_17_gram1380_run32 : Option (Grid 12) := box27686_17_gram1380_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1380_run32_eq : (box27686_17_gram1380_run0.bind (run row27686Orientation.signs 11 0xa283a2738273a382a372826132a02130321086b921a7)) = box27686_17_gram1380_run32 := by decide +kernel

private theorem box27686_17_gram1380_run : box27686_17_gram1378_right.bind (run row27686Orientation.signs 43 0xa283a2738273a382a372826132a02130321086b921a798b661a587a3a2738273a372a6719671a6218621762132a098409740213084a732a721a761a587a390a3a273827380739143a072a671a3714371826170318621) = box27686_17_gram1380_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa283a2738273a382a372826132a02130321086b921a798b661a587a3a2738273a372a6719671a6218621762132a098409740213084a732a721a761a587a390a3a273827380739143a072a671a3714371826170318621 box27686_17_gram1380_run0_eq (box27686_17_gram1380_run32_eq)

def box27686_17_gram1380 : Tree 12 := .close 43 0xa283a2738273a382a372826132a02130321086b921a798b661a587a3a2738273a372a6719671a6218621762132a098409740213084a732a721a761a587a390a3a273827380739143a072a671a3714371826170318621
private theorem box27686_17_gram1380_checked : box27686_17_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1378_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1380_run (by decide +kernel)

def box27686_17_gram1378 : Tree 12 := .split 59 0x61a5a671a94061a590a38273a671a651762132a0a940213021a761a590a3a273a671762132a06175a273762132a0a940213021a761a590a3a27376a2a62132a0a940213061a5a273a0515031a62132a021a761a5a2732173a65363525371403132a043a732a787a3a273527387a175a1a471a371a051 3 7 (69996071929783) box27686_17_gram1379 box27686_17_gram1380
private theorem box27686_17_gram1378_checked : box27686_17_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1374_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1378_run box27686_17_gram1378_left_eq box27686_17_gram1378_right_eq box27686_17_gram1379_checked box27686_17_gram1380_checked

def box27686_17_gram1374 : Tree 12 := .split 11 0x637276536372537132705073a07275a1437197317031 1 10 (149506922515527) box27686_17_gram1375 box27686_17_gram1378
private theorem box27686_17_gram1374_checked : box27686_17_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1373_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1374_run box27686_17_gram1374_left_eq box27686_17_gram1374_right_eq box27686_17_gram1375_checked box27686_17_gram1378_checked

private def box27686_17_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1373_right.bind (run row27686Orientation.signs 13 0x637232a0a2732173a0739731403132709143a072a37143717031))).map Grid.toRows)
private def box27686_17_gram1381_run0 : Option (Grid 12) := box27686_17_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1381_run0_eq : (box27686_17_gram1373_right.bind (run row27686Orientation.signs 13 0x637232a0a2732173a0739731403132709143a072a37143717031)) = box27686_17_gram1381_run0 := by decide +kernel

private theorem box27686_17_gram1381_run : box27686_17_gram1373_right.bind (run row27686Orientation.signs 13 0x637232a0a2732173a0739731403132709143a072a37143717031) = box27686_17_gram1381_run0 :=
  box27686_17_gram1381_run0_eq

private def box27686_17_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1381_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1381_left : Option (Grid 12) := box27686_17_gram1381_leftRows.map Grid.ofRows
private theorem box27686_17_gram1381_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1381_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1381_left := by decide +kernel

private def box27686_17_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1381_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1381_right : Option (Grid 12) := box27686_17_gram1381_rightRows.map Grid.ofRows
private theorem box27686_17_gram1381_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1381_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1381_right := by decide +kernel

private def box27686_17_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1381_left.bind (run row27686Orientation.signs 32 0x61a5a67161a5a671762121a761a52173a671762132a061a5a2738273a671762132a061a5a273217332a0a940a0515031a62121a761a5a27321735073a653765363525371403132a043a7a273527387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1382_run0 : Option (Grid 12) := box27686_17_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1382_run0_eq : (box27686_17_gram1381_left.bind (run row27686Orientation.signs 32 0x61a5a67161a5a671762121a761a52173a671762132a061a5a2738273a671762132a061a5a273217332a0a940a0515031a62121a761a5a27321735073a653765363525371403132a043a7a273527387a175a1a471a371)) = box27686_17_gram1382_run0 := by decide +kernel

private def box27686_17_gram1382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1382_run0.bind (run row27686Orientation.signs 11 0x61a5a67161a5a671762121a761a52173a671762132a0))).map Grid.toRows)
private def box27686_17_gram1382_run32 : Option (Grid 12) := box27686_17_gram1382_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1382_run32_eq : (box27686_17_gram1382_run0.bind (run row27686Orientation.signs 11 0x61a5a67161a5a671762121a761a52173a671762132a0)) = box27686_17_gram1382_run32 := by decide +kernel

private theorem box27686_17_gram1382_run : box27686_17_gram1381_left.bind (run row27686Orientation.signs 43 0x61a5a67161a5a671762121a761a52173a671762132a061a5a2738273a671762132a061a5a273217332a0a940a0515031a62121a761a5a27321735073a653765363525371403132a043a7a273527387a175a1a471a371) = box27686_17_gram1382_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a67161a5a671762121a761a52173a671762132a061a5a2738273a671762132a061a5a273217332a0a940a0515031a62121a761a5a27321735073a653765363525371403132a043a7a273527387a175a1a471a371 box27686_17_gram1382_run0_eq (box27686_17_gram1382_run32_eq)

private def box27686_17_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1382_run32 0 0 3 7 (69996071929783) false).map Grid.toRows)
private def box27686_17_gram1382_left : Option (Grid 12) := box27686_17_gram1382_leftRows.map Grid.ofRows
private theorem box27686_17_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1382_run32 0 0 3 7 (69996071929783) false = box27686_17_gram1382_left := by decide +kernel

private def box27686_17_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1382_run32 0 0 3 7 (69996071929783) true).map Grid.toRows)
private def box27686_17_gram1382_right : Option (Grid 12) := box27686_17_gram1382_rightRows.map Grid.ofRows
private theorem box27686_17_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1382_run32 0 0 3 7 (69996071929783) true = box27686_17_gram1382_right := by decide +kernel

private def box27686_17_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1382_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b661a5a273827381732173a372a671967197318621762198a082a032a0a940974021a761a587a390a380a3a273217380739143a072a671a3714371826170318621))).map Grid.toRows)
private def box27686_17_gram1383_run0 : Option (Grid 12) := box27686_17_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1383_run0_eq : (box27686_17_gram1382_left.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b821a798b661a5a273827381732173a372a671967197318621762198a082a032a0a940974021a761a587a390a380a3a273217380739143a072a671a3714371826170318621)) = box27686_17_gram1383_run0 := by decide +kernel

private def box27686_17_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1383_run0.bind (run row27686Orientation.signs 8 0x81628132826132a086b996b821a798b6))).map Grid.toRows)
private def box27686_17_gram1383_run32 : Option (Grid 12) := box27686_17_gram1383_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1383_run32_eq : (box27686_17_gram1383_run0.bind (run row27686Orientation.signs 8 0x81628132826132a086b996b821a798b6)) = box27686_17_gram1383_run32 := by decide +kernel

private theorem box27686_17_gram1383_run : box27686_17_gram1382_left.bind (run row27686Orientation.signs 40 0x81628132826132a086b996b821a798b661a5a273827381732173a372a671967197318621762198a082a032a0a940974021a761a587a390a380a3a273217380739143a072a671a3714371826170318621) = box27686_17_gram1383_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x81628132826132a086b996b821a798b661a5a273827381732173a372a671967197318621762198a082a032a0a940974021a761a587a390a380a3a273217380739143a072a671a3714371826170318621 box27686_17_gram1383_run0_eq (box27686_17_gram1383_run32_eq)

def box27686_17_gram1383 : Tree 12 := .close 40 0x81628132826132a086b996b821a798b661a5a273827381732173a372a671967197318621762198a082a032a0a940974021a761a587a390a380a3a273217380739143a072a671a3714371826170318621
private theorem box27686_17_gram1383_checked : box27686_17_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1382_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1383_run (by decide +kernel)

private def box27686_17_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1382_right.bind (run row27686Orientation.signs 26 0x862186b996b821a798b6617582a3a2738273a37296718671826197318621762198a032a0213032a787a380a3a2739143a3714371))).map Grid.toRows)
private def box27686_17_gram1384_run0 : Option (Grid 12) := box27686_17_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1384_run0_eq : (box27686_17_gram1382_right.bind (run row27686Orientation.signs 26 0x862186b996b821a798b6617582a3a2738273a37296718671826197318621762198a032a0213032a787a380a3a2739143a3714371)) = box27686_17_gram1384_run0 := by decide +kernel

private theorem box27686_17_gram1384_run : box27686_17_gram1382_right.bind (run row27686Orientation.signs 26 0x862186b996b821a798b6617582a3a2738273a37296718671826197318621762198a032a0213032a787a380a3a2739143a3714371) = box27686_17_gram1384_run0 :=
  box27686_17_gram1384_run0_eq

def box27686_17_gram1384 : Tree 12 := .close 26 0x862186b996b821a798b6617582a3a2738273a37296718671826197318621762198a032a0213032a787a380a3a2739143a3714371
private theorem box27686_17_gram1384_checked : box27686_17_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1382_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1384_run (by decide +kernel)

def box27686_17_gram1382 : Tree 12 := .split 43 0x61a5a67161a5a671762121a761a52173a671762132a061a5a2738273a671762132a061a5a273217332a0a940a0515031a62121a761a5a27321735073a653765363525371403132a043a7a273527387a175a1a471a371 3 7 (69996071929783) box27686_17_gram1383 box27686_17_gram1384
private theorem box27686_17_gram1382_checked : box27686_17_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1381_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1382_run box27686_17_gram1382_left_eq box27686_17_gram1382_right_eq box27686_17_gram1383_checked box27686_17_gram1384_checked

private def box27686_17_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1381_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a390a380a38573a07370a2a672a472a3729671a051423150317621a32197402130321042a721a761a587a390a3a273a3725371a62132a0a94098402130321084a732a721a761a5a67587a380a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1385_run0 : Option (Grid 12) := box27686_17_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1385_run0_eq : (box27686_17_gram1381_right.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a390a380a38573a07370a2a672a472a3729671a051423150317621a32197402130321042a721a761a587a390a3a273a3725371a62132a0a94098402130321084a732a721a761a5a67587a380a3a273a073507387a175a1a471a371)) = box27686_17_gram1385_run0 := by decide +kernel

private def box27686_17_gram1385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1385_run0.bind (run row27686Orientation.signs 19 0x409884a798b686a587a385a390a380a38573a07370a2a672a472a3729671a051423150317621))).map Grid.toRows)
private def box27686_17_gram1385_run32 : Option (Grid 12) := box27686_17_gram1385_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1385_run32_eq : (box27686_17_gram1385_run0.bind (run row27686Orientation.signs 19 0x409884a798b686a587a385a390a380a38573a07370a2a672a472a3729671a051423150317621)) = box27686_17_gram1385_run32 := by decide +kernel

private theorem box27686_17_gram1385_run : box27686_17_gram1381_right.bind (run row27686Orientation.signs 51 0x409884a798b686a587a385a390a380a38573a07370a2a672a472a3729671a051423150317621a32197402130321042a721a761a587a390a3a273a3725371a62132a0a94098402130321084a732a721a761a5a67587a380a3a273a073507387a175a1a471a371) = box27686_17_gram1385_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x409884a798b686a587a385a390a380a38573a07370a2a672a472a3729671a051423150317621a32197402130321042a721a761a587a390a3a273a3725371a62132a0a94098402130321084a732a721a761a5a67587a380a3a273a073507387a175a1a471a371 box27686_17_gram1385_run0_eq (box27686_17_gram1385_run32_eq)

def box27686_17_gram1385 : Tree 12 := .close 51 0x409884a798b686a587a385a390a380a38573a07370a2a672a472a3729671a051423150317621a32197402130321042a721a761a587a390a3a273a3725371a62132a0a94098402130321084a732a721a761a5a67587a380a3a273a073507387a175a1a471a371
private theorem box27686_17_gram1385_checked : box27686_17_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1381_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1385_run (by decide +kernel)

def box27686_17_gram1381 : Tree 12 := .split 13 0x637232a0a2732173a0739731403132709143a072a37143717031 1 10 (149506922515527) box27686_17_gram1382 box27686_17_gram1385
private theorem box27686_17_gram1381_checked : box27686_17_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1373_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1381_run box27686_17_gram1381_left_eq box27686_17_gram1381_right_eq box27686_17_gram1382_checked box27686_17_gram1385_checked

def box27686_17_gram1373 : Tree 12 := .split 3 0x923043a7a371 1 7 (-57337508458919) box27686_17_gram1374 box27686_17_gram1381
private theorem box27686_17_gram1373_checked : box27686_17_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1372_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1373_run box27686_17_gram1373_left_eq box27686_17_gram1373_right_eq box27686_17_gram1374_checked box27686_17_gram1381_checked

private def box27686_17_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1372_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_17_gram1386_run0 : Option (Grid 12) := box27686_17_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1386_run0_eq : (box27686_17_gram1372_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_17_gram1386_run0 := by decide +kernel

private theorem box27686_17_gram1386_run : box27686_17_gram1372_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_17_gram1386_run0 :=
  box27686_17_gram1386_run0_eq

private def box27686_17_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1386_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1386_left : Option (Grid 12) := box27686_17_gram1386_leftRows.map Grid.ofRows
private theorem box27686_17_gram1386_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1386_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1386_left := by decide +kernel

private def box27686_17_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1386_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1386_right : Option (Grid 12) := box27686_17_gram1386_rightRows.map Grid.ofRows
private theorem box27686_17_gram1386_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1386_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1386_right := by decide +kernel

private def box27686_17_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1386_left.bind (run row27686Orientation.signs 12 0x503195715371327032a75073914375a1a371437197317031))).map Grid.toRows)
private def box27686_17_gram1387_run0 : Option (Grid 12) := box27686_17_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1387_run0_eq : (box27686_17_gram1386_left.bind (run row27686Orientation.signs 12 0x503195715371327032a75073914375a1a371437197317031)) = box27686_17_gram1387_run0 := by decide +kernel

private theorem box27686_17_gram1387_run : box27686_17_gram1386_left.bind (run row27686Orientation.signs 12 0x503195715371327032a75073914375a1a371437197317031) = box27686_17_gram1387_run0 :=
  box27686_17_gram1387_run0_eq

private def box27686_17_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1387_run0 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1387_left : Option (Grid 12) := box27686_17_gram1387_leftRows.map Grid.ofRows
private theorem box27686_17_gram1387_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1387_run0 0 0 1 10 (149506922515527) false = box27686_17_gram1387_left := by decide +kernel

private def box27686_17_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1387_run0 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1387_right : Option (Grid 12) := box27686_17_gram1387_rightRows.map Grid.ofRows
private theorem box27686_17_gram1387_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1387_run0 0 0 1 10 (149506922515527) true = box27686_17_gram1387_right := by decide +kernel

private def box27686_17_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1387_left.bind (run row27686Orientation.signs 3 0x403175a1a471))).map Grid.toRows)
private def box27686_17_gram1388_run0 : Option (Grid 12) := box27686_17_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1388_run0_eq : (box27686_17_gram1387_left.bind (run row27686Orientation.signs 3 0x403175a1a471)) = box27686_17_gram1388_run0 := by decide +kernel

private theorem box27686_17_gram1388_run : box27686_17_gram1387_left.bind (run row27686Orientation.signs 3 0x403175a1a471) = box27686_17_gram1388_run0 :=
  box27686_17_gram1388_run0_eq

private def box27686_17_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1388_run0 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram1388_left : Option (Grid 12) := box27686_17_gram1388_leftRows.map Grid.ofRows
private theorem box27686_17_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1388_run0 0 0 3 7 (81919266222924) false = box27686_17_gram1388_left := by decide +kernel

private def box27686_17_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1388_run0 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram1388_right : Option (Grid 12) := box27686_17_gram1388_rightRows.map Grid.ofRows
private theorem box27686_17_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1388_run0 0 0 3 7 (81919266222924) true = box27686_17_gram1388_right := by decide +kernel

private def box27686_17_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1388_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561758193984395718621762184a09740213061a58493819382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a072a371537170313270))).map Grid.toRows)
private def box27686_17_gram1389_run0 : Option (Grid 12) := box27686_17_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1389_run0_eq : (box27686_17_gram1388_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561758193984395718621762184a09740213061a58493819382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a072a371537170313270)) = box27686_17_gram1389_run0 := by decide +kernel

private def box27686_17_gram1389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1389_run0.bind (run row27686Orientation.signs 9 0x862186b996b898b696756175819398439571))).map Grid.toRows)
private def box27686_17_gram1389_run32 : Option (Grid 12) := box27686_17_gram1389_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1389_run32_eq : (box27686_17_gram1389_run0.bind (run row27686Orientation.signs 9 0x862186b996b898b696756175819398439571)) = box27686_17_gram1389_run32 := by decide +kernel

private theorem box27686_17_gram1389_run : box27686_17_gram1388_left.bind (run row27686Orientation.signs 41 0x862186b996b898b6967561758193984395718621762184a09740213061a58493819382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a072a371537170313270) = box27686_17_gram1389_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862186b996b898b6967561758193984395718621762184a09740213061a58493819382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a072a371537170313270 box27686_17_gram1389_run0_eq (box27686_17_gram1389_run32_eq)

def box27686_17_gram1389 : Tree 12 := .close 41 0x862186b996b898b6967561758193984395718621762184a09740213061a58493819382738073a6537653914390436352a051503140313270984084a743a732a787a3527380736372a072a371537170313270
private theorem box27686_17_gram1389_checked : box27686_17_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1388_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1389_run (by decide +kernel)

private def box27686_17_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1388_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675984395718621762184a09740213061a58493819382738073a653765391436352a05140313270984084a743a732a787a380a35273a0736372a37153717031))).map Grid.toRows)
private def box27686_17_gram1390_run0 : Option (Grid 12) := box27686_17_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1390_run0_eq : (box27686_17_gram1388_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675984395718621762184a09740213061a58493819382738073a653765391436352a05140313270984084a743a732a787a380a35273a0736372a37153717031)) = box27686_17_gram1390_run0 := by decide +kernel

private def box27686_17_gram1390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1390_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6))).map Grid.toRows)
private def box27686_17_gram1390_run32 : Option (Grid 12) := box27686_17_gram1390_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1390_run32_eq : (box27686_17_gram1390_run0.bind (run row27686Orientation.signs 3 0x86b996b898b6)) = box27686_17_gram1390_run32 := by decide +kernel

private theorem box27686_17_gram1390_run : box27686_17_gram1388_right.bind (run row27686Orientation.signs 35 0x86b996b898b69675984395718621762184a09740213061a58493819382738073a653765391436352a05140313270984084a743a732a787a380a35273a0736372a37153717031) = box27686_17_gram1390_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86b996b898b69675984395718621762184a09740213061a58493819382738073a653765391436352a05140313270984084a743a732a787a380a35273a0736372a37153717031 box27686_17_gram1390_run0_eq (box27686_17_gram1390_run32_eq)

def box27686_17_gram1390 : Tree 12 := .close 35 0x86b996b898b69675984395718621762184a09740213061a58493819382738073a653765391436352a05140313270984084a743a732a787a380a35273a0736372a37153717031
private theorem box27686_17_gram1390_checked : box27686_17_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1388_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1390_run (by decide +kernel)

def box27686_17_gram1388 : Tree 12 := .split 3 0x403175a1a471 3 7 (81919266222924) box27686_17_gram1389 box27686_17_gram1390
private theorem box27686_17_gram1388_checked : box27686_17_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1387_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1388_run box27686_17_gram1388_left_eq box27686_17_gram1388_right_eq box27686_17_gram1389_checked box27686_17_gram1390_checked

private def box27686_17_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1387_right.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271a05150317621327098409740632061a5217480739543914376a2547153714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram1391_run0 : Option (Grid 12) := box27686_17_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1391_run0_eq : (box27686_17_gram1387_right.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271a05150317621327098409740632061a5217480739543914376a2547153714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371)) = box27686_17_gram1391_run0 := by decide +kernel

private def box27686_17_gram1391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1391_run0.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271))).map Grid.toRows)
private def box27686_17_gram1391_run32 : Option (Grid 12) := box27686_17_gram1391_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1391_run32_eq : (box27686_17_gram1391_run0.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271)) = box27686_17_gram1391_run32 := by decide +kernel

private def box27686_17_gram1391_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1391_run32.bind (run row27686Orientation.signs 14 0x436563946493643163b996b8b39898b661a56375a671967186217621))).map Grid.toRows)
private def box27686_17_gram1391_run64 : Option (Grid 12) := box27686_17_gram1391_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1391_run64_eq : (box27686_17_gram1391_run32.bind (run row27686Orientation.signs 14 0x436563946493643163b996b8b39898b661a56375a671967186217621)) = box27686_17_gram1391_run64 := by decide +kernel

private theorem box27686_17_gram1391_run : box27686_17_gram1387_right.bind (run row27686Orientation.signs 78 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271a05150317621327098409740632061a5217480739543914376a2547153714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371) = box27686_17_gram1391_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271a05150317621327098409740632061a5217480739543914376a2547153714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371 box27686_17_gram1391_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271 box27686_17_gram1391_run32_eq (box27686_17_gram1391_run64_eq))

def box27686_17_gram1391 : Tree 12 := .close 78 0x436563946493643163b996b8b39898b661a56375a67196718621762198409740213086b998b6917661a521748273807370a2a671967164714271a62186217621327098409740213086b9967561752174a2738273807370a295714271a05150317621327098409740632061a5217480739543914376a2547153714271705142314031a621213084a743a742a732a761a5a675a27387a175a1a471a371
private theorem box27686_17_gram1391_checked : box27686_17_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1387_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1391_run (by decide +kernel)

def box27686_17_gram1387 : Tree 12 := .split 12 0x503195715371327032a75073914375a1a371437197317031 1 10 (149506922515527) box27686_17_gram1388 box27686_17_gram1391
private theorem box27686_17_gram1387_checked : box27686_17_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1386_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1387_run box27686_17_gram1387_left_eq box27686_17_gram1387_right_eq box27686_17_gram1388_checked box27686_17_gram1391_checked

private def box27686_17_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1386_right.bind (run row27686Orientation.signs 32 0xa273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a372a051503132a0a273537197314031327032a7a07350739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_17_gram1392_run0 : Option (Grid 12) := box27686_17_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1392_run0_eq : (box27686_17_gram1386_right.bind (run row27686Orientation.signs 32 0xa273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a372a051503132a0a273537197314031327032a7a07350739143a07275a1a37143717031)) = box27686_17_gram1392_run0 := by decide +kernel

private def box27686_17_gram1392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1392_run0.bind (run row27686Orientation.signs 2 0xa273a372))).map Grid.toRows)
private def box27686_17_gram1392_run32 : Option (Grid 12) := box27686_17_gram1392_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1392_run32_eq : (box27686_17_gram1392_run0.bind (run row27686Orientation.signs 2 0xa273a372)) = box27686_17_gram1392_run32 := by decide +kernel

private theorem box27686_17_gram1392_run : box27686_17_gram1386_right.bind (run row27686Orientation.signs 34 0xa273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a372a051503132a0a273537197314031327032a7a07350739143a07275a1a37143717031) = box27686_17_gram1392_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a372a051503132a0a273537197314031327032a7a07350739143a07275a1a37143717031 box27686_17_gram1392_run0_eq (box27686_17_gram1392_run32_eq)

private def box27686_17_gram1392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1392_run32 0 0 1 10 (149506922515527) false).map Grid.toRows)
private def box27686_17_gram1392_left : Option (Grid 12) := box27686_17_gram1392_leftRows.map Grid.ofRows
private theorem box27686_17_gram1392_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1392_run32 0 0 1 10 (149506922515527) false = box27686_17_gram1392_left := by decide +kernel

private def box27686_17_gram1392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1392_run32 0 0 1 10 (149506922515527) true).map Grid.toRows)
private def box27686_17_gram1392_right : Option (Grid 12) := box27686_17_gram1392_rightRows.map Grid.ofRows
private theorem box27686_17_gram1392_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1392_run32 0 0 1 10 (149506922515527) true = box27686_17_gram1392_right := by decide +kernel

private def box27686_17_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1392_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a2738273807370a2a67182618621762132a0a9406175a273a0515031762132a0213021a761a5a27376a25371a62132a0213082a721a761a587a3a273827375a1a471a37132a0))).map Grid.toRows)
private def box27686_17_gram1393_run0 : Option (Grid 12) := box27686_17_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1393_run0_eq : (box27686_17_gram1392_left.bind (run row27686Orientation.signs 32 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a2738273807370a2a67182618621762132a0a9406175a273a0515031762132a0213021a761a5a27376a25371a62132a0213082a721a761a587a3a273827375a1a471a37132a0)) = box27686_17_gram1393_run0 := by decide +kernel

private def box27686_17_gram1393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1393_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a27382738073))).map Grid.toRows)
private def box27686_17_gram1393_run32 : Option (Grid 12) := box27686_17_gram1393_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1393_run32_eq : (box27686_17_gram1393_run0.bind (run row27686Orientation.signs 32 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a27382738073)) = box27686_17_gram1393_run32 := by decide +kernel

private def box27686_17_gram1393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1393_run32.bind (run row27686Orientation.signs 32 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761))).map Grid.toRows)
private def box27686_17_gram1393_run64 : Option (Grid 12) := box27686_17_gram1393_run64Rows.map Grid.ofRows
private theorem box27686_17_gram1393_run64_eq : (box27686_17_gram1393_run32.bind (run row27686Orientation.signs 32 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761)) = box27686_17_gram1393_run64 := by decide +kernel

private def box27686_17_gram1393_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1393_run64.bind (run row27686Orientation.signs 4 0xa283a2738273a382))).map Grid.toRows)
private def box27686_17_gram1393_run96 : Option (Grid 12) := box27686_17_gram1393_run96Rows.map Grid.ofRows
private theorem box27686_17_gram1393_run96_eq : (box27686_17_gram1393_run64.bind (run row27686Orientation.signs 4 0xa283a2738273a382)) = box27686_17_gram1393_run96 := by decide +kernel

private theorem box27686_17_gram1393_run : box27686_17_gram1392_left.bind (run row27686Orientation.signs 100 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a2738273807370a2a67182618621762132a0a9406175a273a0515031762132a0213021a761a5a27376a25371a62132a0213082a721a761a587a3a273827375a1a471a37132a0) = box27686_17_gram1393_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a2738273807370a2a67182618621762132a0a9406175a273a0515031762132a0213021a761a5a27376a25371a62132a0213082a721a761a587a3a273827375a1a471a37132a0 box27686_17_gram1393_run0_eq (run_from_eq row27686Orientation.signs 32 36 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a27382738073 box27686_17_gram1393_run32_eq (run_from_eq row27686Orientation.signs 32 4 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761 box27686_17_gram1393_run64_eq (box27686_17_gram1393_run96_eq)))

def box27686_17_gram1393 : Tree 12 := .close 100 0xa283a2738273a382a3728271826132a0213086b996b832a721a798b661a587a3a273a382a67196718261862186b921a798b661a5a2738273984086b984a798b680a2a67196718761826186217621213086b921a798b661a5a671967198a032a086b998b661a5a2738273807370a2a67196718621762198a032a09740213021a761a5a2738273807370a2a67182618621762132a0a9406175a273a0515031762132a0213021a761a5a27376a25371a62132a0213082a721a761a587a3a273827375a1a471a37132a0
private theorem box27686_17_gram1393_checked : box27686_17_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1392_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1393_run (by decide +kernel)

private def box27686_17_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1392_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_17_gram1394_run0 : Option (Grid 12) := box27686_17_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1394_run0_eq : (box27686_17_gram1392_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_17_gram1394_run0 := by decide +kernel

private theorem box27686_17_gram1394_run : box27686_17_gram1392_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_17_gram1394_run0 :=
  box27686_17_gram1394_run0_eq

def box27686_17_gram1394 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_17_gram1394_checked : box27686_17_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1392_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1394_run (by decide +kernel)

def box27686_17_gram1392 : Tree 12 := .split 34 0xa273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a37232a0a273a372a051503132a0a273537197314031327032a7a07350739143a07275a1a37143717031 1 10 (149506922515527) box27686_17_gram1393 box27686_17_gram1394
private theorem box27686_17_gram1392_checked : box27686_17_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1386_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1392_run box27686_17_gram1392_left_eq box27686_17_gram1392_right_eq box27686_17_gram1393_checked box27686_17_gram1394_checked

def box27686_17_gram1386 : Tree 12 := .split 2 0x43a7a371 1 7 (-57337508458919) box27686_17_gram1387 box27686_17_gram1392
private theorem box27686_17_gram1386_checked : box27686_17_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1372_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1386_run box27686_17_gram1386_left_eq box27686_17_gram1386_right_eq box27686_17_gram1387_checked box27686_17_gram1392_checked

def box27686_17_gram1372 : Tree 12 := .split 1 0xa471 3 7 (75957669076354) box27686_17_gram1373 box27686_17_gram1386
theorem box27686_17_gram1372_checked : box27686_17_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1346_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1372_run box27686_17_gram1372_left_eq box27686_17_gram1372_right_eq box27686_17_gram1373_checked box27686_17_gram1386_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

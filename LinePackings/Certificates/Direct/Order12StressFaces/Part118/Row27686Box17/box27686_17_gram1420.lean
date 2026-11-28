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
private def box27686_17_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1419_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_17_gram1420_run0 : Option (Grid 12) := box27686_17_gram1420_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1420_run0_eq : (box27686_17_gram1419_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_17_gram1420_run0 := by decide +kernel

private theorem box27686_17_gram1420_run : box27686_17_gram1419_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_17_gram1420_run0 :=
  box27686_17_gram1420_run0_eq

private def box27686_17_gram1420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1420_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram1420_left : Option (Grid 12) := box27686_17_gram1420_leftRows.map Grid.ofRows
private theorem box27686_17_gram1420_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1420_run0 0 0 3 7 (99804057662636) false = box27686_17_gram1420_left := by decide +kernel

private def box27686_17_gram1420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1420_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram1420_right : Option (Grid 12) := box27686_17_gram1420_rightRows.map Grid.ofRows
private theorem box27686_17_gram1420_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1420_run0 0 0 3 7 (99804057662636) true = box27686_17_gram1420_right := by decide +kernel

private def box27686_17_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1420_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_17_gram1421_run0 : Option (Grid 12) := box27686_17_gram1421_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1421_run0_eq : (box27686_17_gram1420_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_17_gram1421_run0 := by decide +kernel

private theorem box27686_17_gram1421_run : box27686_17_gram1420_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_17_gram1421_run0 :=
  box27686_17_gram1421_run0_eq

private def box27686_17_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1421_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1421_left : Option (Grid 12) := box27686_17_gram1421_leftRows.map Grid.ofRows
private theorem box27686_17_gram1421_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1421_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1421_left := by decide +kernel

private def box27686_17_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1421_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1421_right : Option (Grid 12) := box27686_17_gram1421_rightRows.map Grid.ofRows
private theorem box27686_17_gram1421_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1421_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1421_right := by decide +kernel

private def box27686_17_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1421_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_17_gram1422_run0 : Option (Grid 12) := box27686_17_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1422_run0_eq : (box27686_17_gram1421_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031)) = box27686_17_gram1422_run0 := by decide +kernel

private theorem box27686_17_gram1422_run : box27686_17_gram1421_left.bind (run row27686Orientation.signs 12 0x819398a0a9408073403187a3a0739143a471a37143717031) = box27686_17_gram1422_run0 :=
  box27686_17_gram1422_run0_eq

private def box27686_17_gram1422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1422_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1422_left : Option (Grid 12) := box27686_17_gram1422_leftRows.map Grid.ofRows
private theorem box27686_17_gram1422_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1422_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1422_left := by decide +kernel

private def box27686_17_gram1422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1422_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1422_right : Option (Grid 12) := box27686_17_gram1422_rightRows.map Grid.ofRows
private theorem box27686_17_gram1422_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1422_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1422_right := by decide +kernel

private def box27686_17_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1422_left.bind (run row27686Orientation.signs 32 0x52b6b573b781b2818271873121a0b398b198b1848193b1839173a27184a021a084909840b3989174b79397838273807387a184a084908193a273527321739843a051503198a084a0327091749783807387a184a15371705187a375a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram1423_run0 : Option (Grid 12) := box27686_17_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1423_run0_eq : (box27686_17_gram1422_left.bind (run row27686Orientation.signs 32 0x52b6b573b781b2818271873121a0b398b198b1848193b1839173a27184a021a084909840b3989174b79397838273807387a184a084908193a273527321739843a051503198a084a0327091749783807387a184a15371705187a375a1a471a371a051)) = box27686_17_gram1423_run0 := by decide +kernel

private def box27686_17_gram1423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1423_run0.bind (run row27686Orientation.signs 17 0x52b6b573b781b2818271873121a0b398b198b1848193b1839173a27184a021a08490))).map Grid.toRows)
private def box27686_17_gram1423_run32 : Option (Grid 12) := box27686_17_gram1423_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1423_run32_eq : (box27686_17_gram1423_run0.bind (run row27686Orientation.signs 17 0x52b6b573b781b2818271873121a0b398b198b1848193b1839173a27184a021a08490)) = box27686_17_gram1423_run32 := by decide +kernel

private theorem box27686_17_gram1423_run : box27686_17_gram1422_left.bind (run row27686Orientation.signs 49 0x52b6b573b781b2818271873121a0b398b198b1848193b1839173a27184a021a084909840b3989174b79397838273807387a184a084908193a273527321739843a051503198a084a0327091749783807387a184a15371705187a375a1a471a371a051) = box27686_17_gram1423_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b573b781b2818271873121a0b398b198b1848193b1839173a27184a021a084909840b3989174b79397838273807387a184a084908193a273527321739843a051503198a084a0327091749783807387a184a15371705187a375a1a471a371a051 box27686_17_gram1423_run0_eq (box27686_17_gram1423_run32_eq)

def box27686_17_gram1423 : Tree 12 := .close 49 0x52b6b573b781b2818271873121a0b398b198b1848193b1839173a27184a021a084909840b3989174b79397838273807387a184a084908193a273527321739843a051503198a084a0327091749783807387a184a15371705187a375a1a471a371a051
private theorem box27686_17_gram1423_checked : box27686_17_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1422_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1423_run (by decide +kernel)

private def box27686_17_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1422_right.bind (run row27686Orientation.signs 12 0x7653637232705371705143a732a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram1424_run0 : Option (Grid 12) := box27686_17_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1424_run0_eq : (box27686_17_gram1422_right.bind (run row27686Orientation.signs 12 0x7653637232705371705143a732a787a375a1a471a371a051)) = box27686_17_gram1424_run0 := by decide +kernel

private theorem box27686_17_gram1424_run : box27686_17_gram1422_right.bind (run row27686Orientation.signs 12 0x7653637232705371705143a732a787a375a1a471a371a051) = box27686_17_gram1424_run0 :=
  box27686_17_gram1424_run0_eq

private def box27686_17_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1424_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram1424_left : Option (Grid 12) := box27686_17_gram1424_leftRows.map Grid.ofRows
private theorem box27686_17_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1424_run0 0 0 3 7 (93842460516065) false = box27686_17_gram1424_left := by decide +kernel

private def box27686_17_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1424_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram1424_right : Option (Grid 12) := box27686_17_gram1424_rightRows.map Grid.ofRows
private theorem box27686_17_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1424_run0 0 0 3 7 (93842460516065) true = box27686_17_gram1424_right := by decide +kernel

private def box27686_17_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1424_left.bind (run row27686Orientation.signs 32 0x98b69675957186217621984086b982a761a58273a653984376929672635287a1874184a092a0a98097402130849381939783a2735273807391439043637287a14031327043a732a78193a073765391436372a3715371437170313270))).map Grid.toRows)
private def box27686_17_gram1425_run0 : Option (Grid 12) := box27686_17_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1425_run0_eq : (box27686_17_gram1424_left.bind (run row27686Orientation.signs 32 0x98b69675957186217621984086b982a761a58273a653984376929672635287a1874184a092a0a98097402130849381939783a2735273807391439043637287a14031327043a732a78193a073765391436372a3715371437170313270)) = box27686_17_gram1425_run0 := by decide +kernel

private def box27686_17_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1425_run0.bind (run row27686Orientation.signs 14 0x98b69675957186217621984086b982a761a58273a653984376929672))).map Grid.toRows)
private def box27686_17_gram1425_run32 : Option (Grid 12) := box27686_17_gram1425_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1425_run32_eq : (box27686_17_gram1425_run0.bind (run row27686Orientation.signs 14 0x98b69675957186217621984086b982a761a58273a653984376929672)) = box27686_17_gram1425_run32 := by decide +kernel

private theorem box27686_17_gram1425_run : box27686_17_gram1424_left.bind (run row27686Orientation.signs 46 0x98b69675957186217621984086b982a761a58273a653984376929672635287a1874184a092a0a98097402130849381939783a2735273807391439043637287a14031327043a732a78193a073765391436372a3715371437170313270) = box27686_17_gram1425_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b69675957186217621984086b982a761a58273a653984376929672635287a1874184a092a0a98097402130849381939783a2735273807391439043637287a14031327043a732a78193a073765391436372a3715371437170313270 box27686_17_gram1425_run0_eq (box27686_17_gram1425_run32_eq)

def box27686_17_gram1425 : Tree 12 := .close 46 0x98b69675957186217621984086b982a761a58273a653984376929672635287a1874184a092a0a98097402130849381939783a2735273807391439043637287a14031327043a732a78193a073765391436372a3715371437170313270
private theorem box27686_17_gram1425_checked : box27686_17_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1424_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1425_run (by decide +kernel)

private def box27686_17_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1424_right.bind (run row27686Orientation.signs 32 0x98b6967597839843954387a195718621762184a082a09740213061a581939783a273a6537653914380436352403184a0327043a732a784935273a073807363725471a37153713271705175317031))).map Grid.toRows)
private def box27686_17_gram1426_run0 : Option (Grid 12) := box27686_17_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1426_run0_eq : (box27686_17_gram1424_right.bind (run row27686Orientation.signs 32 0x98b6967597839843954387a195718621762184a082a09740213061a581939783a273a6537653914380436352403184a0327043a732a784935273a073807363725471a37153713271705175317031)) = box27686_17_gram1426_run0 := by decide +kernel

private def box27686_17_gram1426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1426_run0.bind (run row27686Orientation.signs 7 0x98b6967597839843954387a19571))).map Grid.toRows)
private def box27686_17_gram1426_run32 : Option (Grid 12) := box27686_17_gram1426_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1426_run32_eq : (box27686_17_gram1426_run0.bind (run row27686Orientation.signs 7 0x98b6967597839843954387a19571)) = box27686_17_gram1426_run32 := by decide +kernel

private theorem box27686_17_gram1426_run : box27686_17_gram1424_right.bind (run row27686Orientation.signs 39 0x98b6967597839843954387a195718621762184a082a09740213061a581939783a273a6537653914380436352403184a0327043a732a784935273a073807363725471a37153713271705175317031) = box27686_17_gram1426_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b6967597839843954387a195718621762184a082a09740213061a581939783a273a6537653914380436352403184a0327043a732a784935273a073807363725471a37153713271705175317031 box27686_17_gram1426_run0_eq (box27686_17_gram1426_run32_eq)

def box27686_17_gram1426 : Tree 12 := .close 39 0x98b6967597839843954387a195718621762184a082a09740213061a581939783a273a6537653914380436352403184a0327043a732a784935273a073807363725471a37153713271705175317031
private theorem box27686_17_gram1426_checked : box27686_17_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1424_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1426_run (by decide +kernel)

def box27686_17_gram1424 : Tree 12 := .split 12 0x7653637232705371705143a732a787a375a1a471a371a051 3 7 (93842460516065) box27686_17_gram1425 box27686_17_gram1426
private theorem box27686_17_gram1424_checked : box27686_17_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1422_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1424_run box27686_17_gram1424_left_eq box27686_17_gram1424_right_eq box27686_17_gram1425_checked box27686_17_gram1426_checked

def box27686_17_gram1422 : Tree 12 := .split 12 0x819398a0a9408073403187a3a0739143a471a37143717031 1 10 (126464569001375) box27686_17_gram1423 box27686_17_gram1424
private theorem box27686_17_gram1422_checked : box27686_17_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1421_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1422_run box27686_17_gram1422_left_eq box27686_17_gram1422_right_eq box27686_17_gram1423_checked box27686_17_gram1424_checked

private def box27686_17_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1421_right.bind (run row27686Orientation.signs 8 0x4031327043a787a3a072a471a3717031))).map Grid.toRows)
private def box27686_17_gram1427_run0 : Option (Grid 12) := box27686_17_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1427_run0_eq : (box27686_17_gram1421_right.bind (run row27686Orientation.signs 8 0x4031327043a787a3a072a471a3717031)) = box27686_17_gram1427_run0 := by decide +kernel

private theorem box27686_17_gram1427_run : box27686_17_gram1421_right.bind (run row27686Orientation.signs 8 0x4031327043a787a3a072a471a3717031) = box27686_17_gram1427_run0 :=
  box27686_17_gram1427_run0_eq

private def box27686_17_gram1427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1427_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1427_left : Option (Grid 12) := box27686_17_gram1427_leftRows.map Grid.ofRows
private theorem box27686_17_gram1427_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1427_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1427_left := by decide +kernel

private def box27686_17_gram1427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1427_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1427_right : Option (Grid 12) := box27686_17_gram1427_rightRows.map Grid.ofRows
private theorem box27686_17_gram1427_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1427_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1427_right := by decide +kernel

private def box27686_17_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1427_left.bind (run row27686Orientation.signs 13 0x984087a18193914398a084a0a94084a743a7a073807375a1a471))).map Grid.toRows)
private def box27686_17_gram1428_run0 : Option (Grid 12) := box27686_17_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1428_run0_eq : (box27686_17_gram1427_left.bind (run row27686Orientation.signs 13 0x984087a18193914398a084a0a94084a743a7a073807375a1a471)) = box27686_17_gram1428_run0 := by decide +kernel

private theorem box27686_17_gram1428_run : box27686_17_gram1427_left.bind (run row27686Orientation.signs 13 0x984087a18193914398a084a0a94084a743a7a073807375a1a471) = box27686_17_gram1428_run0 :=
  box27686_17_gram1428_run0_eq

private def box27686_17_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1428_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram1428_left : Option (Grid 12) := box27686_17_gram1428_leftRows.map Grid.ofRows
private theorem box27686_17_gram1428_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1428_run0 0 0 3 7 (93842460516065) false = box27686_17_gram1428_left := by decide +kernel

private def box27686_17_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1428_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram1428_right : Option (Grid 12) := box27686_17_gram1428_rightRows.map Grid.ofRows
private theorem box27686_17_gram1428_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1428_run0 0 0 3 7 (93842460516065) true = box27686_17_gram1428_right := by decide +kernel

private def box27686_17_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1428_left.bind (run row27686Orientation.signs 32 0x769196719761762196b8867561759174978387a185a18621762161a58193a65376926352637098409174978376929672637287a1973184a092a082a0a940819397838573a27352732173807391439043769287a19731403192a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_17_gram1429_run0 : Option (Grid 12) := box27686_17_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1429_run0_eq : (box27686_17_gram1428_left.bind (run row27686Orientation.signs 32 0x769196719761762196b8867561759174978387a185a18621762161a58193a65376926352637098409174978376929672637287a1973184a092a082a0a940819397838573a27352732173807391439043769287a19731403192a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031)) = box27686_17_gram1429_run0 := by decide +kernel

private def box27686_17_gram1429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1429_run0.bind (run row27686Orientation.signs 30 0x769196719761762196b8867561759174978387a185a18621762161a58193a65376926352637098409174978376929672637287a1973184a092a082a0))).map Grid.toRows)
private def box27686_17_gram1429_run32 : Option (Grid 12) := box27686_17_gram1429_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1429_run32_eq : (box27686_17_gram1429_run0.bind (run row27686Orientation.signs 30 0x769196719761762196b8867561759174978387a185a18621762161a58193a65376926352637098409174978376929672637287a1973184a092a082a0)) = box27686_17_gram1429_run32 := by decide +kernel

private theorem box27686_17_gram1429_run : box27686_17_gram1428_left.bind (run row27686Orientation.signs 62 0x769196719761762196b8867561759174978387a185a18621762161a58193a65376926352637098409174978376929672637287a1973184a092a082a0a940819397838573a27352732173807391439043769287a19731403192a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031) = box27686_17_gram1429_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x769196719761762196b8867561759174978387a185a18621762161a58193a65376926352637098409174978376929672637287a1973184a092a082a0a940819397838573a27352732173807391439043769287a19731403192a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031 box27686_17_gram1429_run0_eq (box27686_17_gram1429_run32_eq)

def box27686_17_gram1429 : Tree 12 := .close 62 0x769196719761762196b8867561759174978387a185a18621762161a58193a65376926352637098409174978376929672637287a1973184a092a082a0a940819397838573a27352732173807391439043769287a19731403192a03270a94043a732a784938193a9839783a273a0739143a0726072a371537143717031
private theorem box27686_17_gram1429_checked : box27686_17_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1428_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1429_run (by decide +kernel)

private def box27686_17_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1428_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586758621762196b861a5a65376926352984096b863729571862184a0827380737692615287a185a1974192a082a0a940984021308493819397838573a2735273914387a1403184a0327043a732a78193a983a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_17_gram1430_run0 : Option (Grid 12) := box27686_17_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1430_run0_eq : (box27686_17_gram1428_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586758621762196b861a5a65376926352984096b863729571862184a0827380737692615287a185a1974192a082a0a940984021308493819397838573a2735273914387a1403184a0327043a732a78193a983a07380739143a072a371537143717031)) = box27686_17_gram1430_run0 := by decide +kernel

private def box27686_17_gram1430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1430_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967586758621762196b861a5a65376926352984096b863729571862184a0827380737692))).map Grid.toRows)
private def box27686_17_gram1430_run32 : Option (Grid 12) := box27686_17_gram1430_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1430_run32_eq : (box27686_17_gram1430_run0.bind (run row27686Orientation.signs 21 0x86b996b898b6967586758621762196b861a5a65376926352984096b863729571862184a0827380737692)) = box27686_17_gram1430_run32 := by decide +kernel

private theorem box27686_17_gram1430_run : box27686_17_gram1428_right.bind (run row27686Orientation.signs 53 0x86b996b898b6967586758621762196b861a5a65376926352984096b863729571862184a0827380737692615287a185a1974192a082a0a940984021308493819397838573a2735273914387a1403184a0327043a732a78193a983a07380739143a072a371537143717031) = box27686_17_gram1430_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b6967586758621762196b861a5a65376926352984096b863729571862184a0827380737692615287a185a1974192a082a0a940984021308493819397838573a2735273914387a1403184a0327043a732a78193a983a07380739143a072a371537143717031 box27686_17_gram1430_run0_eq (box27686_17_gram1430_run32_eq)

def box27686_17_gram1430 : Tree 12 := .close 53 0x86b996b898b6967586758621762196b861a5a65376926352984096b863729571862184a0827380737692615287a185a1974192a082a0a940984021308493819397838573a2735273914387a1403184a0327043a732a78193a983a07380739143a072a371537143717031
private theorem box27686_17_gram1430_checked : box27686_17_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1428_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1430_run (by decide +kernel)

def box27686_17_gram1428 : Tree 12 := .split 13 0x984087a18193914398a084a0a94084a743a7a073807375a1a471 3 7 (93842460516065) box27686_17_gram1429 box27686_17_gram1430
private theorem box27686_17_gram1428_checked : box27686_17_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1427_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1428_run box27686_17_gram1428_left_eq box27686_17_gram1428_right_eq box27686_17_gram1429_checked box27686_17_gram1430_checked

private def box27686_17_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1427_right.bind (run row27686Orientation.signs 10 0x7653637276536372537132a7a07375a1a471a371))).map Grid.toRows)
private def box27686_17_gram1431_run0 : Option (Grid 12) := box27686_17_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1431_run0_eq : (box27686_17_gram1427_right.bind (run row27686Orientation.signs 10 0x7653637276536372537132a7a07375a1a471a371)) = box27686_17_gram1431_run0 := by decide +kernel

private theorem box27686_17_gram1431_run : box27686_17_gram1427_right.bind (run row27686Orientation.signs 10 0x7653637276536372537132a7a07375a1a471a371) = box27686_17_gram1431_run0 :=
  box27686_17_gram1431_run0_eq

private def box27686_17_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1431_run0 0 0 3 7 (93842460516065) false).map Grid.toRows)
private def box27686_17_gram1431_left : Option (Grid 12) := box27686_17_gram1431_leftRows.map Grid.ofRows
private theorem box27686_17_gram1431_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1431_run0 0 0 3 7 (93842460516065) false = box27686_17_gram1431_left := by decide +kernel

private def box27686_17_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1431_run0 0 0 3 7 (93842460516065) true).map Grid.toRows)
private def box27686_17_gram1431_right : Option (Grid 12) := box27686_17_gram1431_rightRows.map Grid.ofRows
private theorem box27686_17_gram1431_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1431_run0 0 0 3 7 (93842460516065) true = box27686_17_gram1431_right := by decide +kernel

private def box27686_17_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1431_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a0984096b861a582738073984387a195719731a621862184a082a0213021a784938193a2738073914390436152a0515031403198a03270a940213043a782a732a787a352738073a072a371537170313270))).map Grid.toRows)
private def box27686_17_gram1432_run0 : Option (Grid 12) := box27686_17_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1432_run0_eq : (box27686_17_gram1431_left.bind (run row27686Orientation.signs 32 0x409898b696758621762184a082a0984096b861a582738073984387a195719731a621862184a082a0213021a784938193a2738073914390436152a0515031403198a03270a940213043a782a732a787a352738073a072a371537170313270)) = box27686_17_gram1432_run0 := by decide +kernel

private def box27686_17_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1432_run0.bind (run row27686Orientation.signs 15 0x409898b696758621762184a082a0984096b861a582738073984387a19571))).map Grid.toRows)
private def box27686_17_gram1432_run32 : Option (Grid 12) := box27686_17_gram1432_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1432_run32_eq : (box27686_17_gram1432_run0.bind (run row27686Orientation.signs 15 0x409898b696758621762184a082a0984096b861a582738073984387a19571)) = box27686_17_gram1432_run32 := by decide +kernel

private theorem box27686_17_gram1432_run : box27686_17_gram1431_left.bind (run row27686Orientation.signs 47 0x409898b696758621762184a082a0984096b861a582738073984387a195719731a621862184a082a0213021a784938193a2738073914390436152a0515031403198a03270a940213043a782a732a787a352738073a072a371537170313270) = box27686_17_gram1432_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x409898b696758621762184a082a0984096b861a582738073984387a195719731a621862184a082a0213021a784938193a2738073914390436152a0515031403198a03270a940213043a782a732a787a352738073a072a371537170313270 box27686_17_gram1432_run0_eq (box27686_17_gram1432_run32_eq)

def box27686_17_gram1432 : Tree 12 := .close 47 0x409898b696758621762184a082a0984096b861a582738073984387a195719731a621862184a082a0213021a784938193a2738073914390436152a0515031403198a03270a940213043a782a732a787a352738073a072a371537170313270
private theorem box27686_17_gram1432_checked : box27686_17_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1431_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1432_run (by decide +kernel)

private def box27686_17_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1431_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843957197318621762184a082a021a761a584938193a27382738073a65376539143635252a198a03270a9409740213043a732a787a35273a07380736372a072a371537170313270))).map Grid.toRows)
private def box27686_17_gram1433_run0 : Option (Grid 12) := box27686_17_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1433_run0_eq : (box27686_17_gram1431_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759843957197318621762184a082a021a761a584938193a27382738073a65376539143635252a198a03270a9409740213043a732a787a35273a07380736372a072a371537170313270)) = box27686_17_gram1433_run0 := by decide +kernel

private def box27686_17_gram1433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1433_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967563759843957197318621))).map Grid.toRows)
private def box27686_17_gram1433_run32 : Option (Grid 12) := box27686_17_gram1433_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1433_run32_eq : (box27686_17_gram1433_run0.bind (run row27686Orientation.signs 10 0x63b996b8b39898b6967563759843957197318621)) = box27686_17_gram1433_run32 := by decide +kernel

private theorem box27686_17_gram1433_run : box27686_17_gram1431_right.bind (run row27686Orientation.signs 42 0x63b996b8b39898b6967563759843957197318621762184a082a021a761a584938193a27382738073a65376539143635252a198a03270a9409740213043a732a787a35273a07380736372a072a371537170313270) = box27686_17_gram1433_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x63b996b8b39898b6967563759843957197318621762184a082a021a761a584938193a27382738073a65376539143635252a198a03270a9409740213043a732a787a35273a07380736372a072a371537170313270 box27686_17_gram1433_run0_eq (box27686_17_gram1433_run32_eq)

def box27686_17_gram1433 : Tree 12 := .close 42 0x63b996b8b39898b6967563759843957197318621762184a082a021a761a584938193a27382738073a65376539143635252a198a03270a9409740213043a732a787a35273a07380736372a072a371537170313270
private theorem box27686_17_gram1433_checked : box27686_17_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1431_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1433_run (by decide +kernel)

def box27686_17_gram1431 : Tree 12 := .split 10 0x7653637276536372537132a7a07375a1a471a371 3 7 (93842460516065) box27686_17_gram1432 box27686_17_gram1433
private theorem box27686_17_gram1431_checked : box27686_17_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1427_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1431_run box27686_17_gram1431_left_eq box27686_17_gram1431_right_eq box27686_17_gram1432_checked box27686_17_gram1433_checked

def box27686_17_gram1427 : Tree 12 := .split 8 0x4031327043a787a3a072a471a3717031 1 10 (126464569001375) box27686_17_gram1428 box27686_17_gram1431
private theorem box27686_17_gram1427_checked : box27686_17_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1421_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1427_run box27686_17_gram1427_left_eq box27686_17_gram1427_right_eq box27686_17_gram1428_checked box27686_17_gram1431_checked

def box27686_17_gram1421 : Tree 12 := .split 1 0x9230 1 7 (-57337508458919) box27686_17_gram1422 box27686_17_gram1427
private theorem box27686_17_gram1421_checked : box27686_17_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1420_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1421_run box27686_17_gram1421_left_eq box27686_17_gram1421_right_eq box27686_17_gram1422_checked box27686_17_gram1427_checked

private def box27686_17_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1420_right.bind (run row27686Orientation.signs 5 0x9541914343a7a273a371))).map Grid.toRows)
private def box27686_17_gram1434_run0 : Option (Grid 12) := box27686_17_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1434_run0_eq : (box27686_17_gram1420_right.bind (run row27686Orientation.signs 5 0x9541914343a7a273a371)) = box27686_17_gram1434_run0 := by decide +kernel

private theorem box27686_17_gram1434_run : box27686_17_gram1420_right.bind (run row27686Orientation.signs 5 0x9541914343a7a273a371) = box27686_17_gram1434_run0 :=
  box27686_17_gram1434_run0_eq

private def box27686_17_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1434_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram1434_left : Option (Grid 12) := box27686_17_gram1434_leftRows.map Grid.ofRows
private theorem box27686_17_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1434_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram1434_left := by decide +kernel

private def box27686_17_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1434_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram1434_right : Option (Grid 12) := box27686_17_gram1434_rightRows.map Grid.ofRows
private theorem box27686_17_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1434_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram1434_right := by decide +kernel

private def box27686_17_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1434_left.bind (run row27686Orientation.signs 27 0x403160218043615284a0213043a75273a073a451435154314031327054715371705184a743a7807375a1a471a3713271873175317031))).map Grid.toRows)
private def box27686_17_gram1435_run0 : Option (Grid 12) := box27686_17_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1435_run0_eq : (box27686_17_gram1434_left.bind (run row27686Orientation.signs 27 0x403160218043615284a0213043a75273a073a451435154314031327054715371705184a743a7807375a1a471a3713271873175317031)) = box27686_17_gram1435_run0 := by decide +kernel

private theorem box27686_17_gram1435_run : box27686_17_gram1434_left.bind (run row27686Orientation.signs 27 0x403160218043615284a0213043a75273a073a451435154314031327054715371705184a743a7807375a1a471a3713271873175317031) = box27686_17_gram1435_run0 :=
  box27686_17_gram1435_run0_eq

private def box27686_17_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1435_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1435_left : Option (Grid 12) := box27686_17_gram1435_leftRows.map Grid.ofRows
private theorem box27686_17_gram1435_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1435_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1435_left := by decide +kernel

private def box27686_17_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1435_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1435_right : Option (Grid 12) := box27686_17_gram1435_rightRows.map Grid.ofRows
private theorem box27686_17_gram1435_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1435_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1435_right := by decide +kernel

private def box27686_17_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1435_left.bind (run row27686Orientation.signs 32 0x98b696759783975387a1957187418621762182a098409540213061a5849381939753765395439143804395714351a05150314031a62184a03270632097839143804361525471537143517051403198a084a0a94043a75273a073804375a154a1a471a371a271a05184a0))).map Grid.toRows)
private def box27686_17_gram1436_run0 : Option (Grid 12) := box27686_17_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1436_run0_eq : (box27686_17_gram1435_left.bind (run row27686Orientation.signs 32 0x98b696759783975387a1957187418621762182a098409540213061a5849381939753765395439143804395714351a05150314031a62184a03270632097839143804361525471537143517051403198a084a0a94043a75273a073804375a154a1a471a371a271a05184a0)) = box27686_17_gram1436_run0 := by decide +kernel

private def box27686_17_gram1436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1436_run0.bind (run row27686Orientation.signs 21 0x98b696759783975387a1957187418621762182a098409540213061a58493819397537653954391438043))).map Grid.toRows)
private def box27686_17_gram1436_run32 : Option (Grid 12) := box27686_17_gram1436_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1436_run32_eq : (box27686_17_gram1436_run0.bind (run row27686Orientation.signs 21 0x98b696759783975387a1957187418621762182a098409540213061a58493819397537653954391438043)) = box27686_17_gram1436_run32 := by decide +kernel

private theorem box27686_17_gram1436_run : box27686_17_gram1435_left.bind (run row27686Orientation.signs 53 0x98b696759783975387a1957187418621762182a098409540213061a5849381939753765395439143804395714351a05150314031a62184a03270632097839143804361525471537143517051403198a084a0a94043a75273a073804375a154a1a471a371a271a05184a0) = box27686_17_gram1436_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b696759783975387a1957187418621762182a098409540213061a5849381939753765395439143804395714351a05150314031a62184a03270632097839143804361525471537143517051403198a084a0a94043a75273a073804375a154a1a471a371a271a05184a0 box27686_17_gram1436_run0_eq (box27686_17_gram1436_run32_eq)

def box27686_17_gram1436 : Tree 12 := .close 53 0x98b696759783975387a1957187418621762182a098409540213061a5849381939753765395439143804395714351a05150314031a62184a03270632097839143804361525471537143517051403198a084a0a94043a75273a073804375a154a1a471a371a271a05184a0
private theorem box27686_17_gram1436_checked : box27686_17_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1435_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1436_run (by decide +kernel)

private def box27686_17_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1435_right.bind (run row27686Orientation.signs 32 0x98b696759843954395714351974154318621762184a082a0213061a58193a073a653765391438043635254715371a27184a032a098402130632043a732a7a3755273a07375a1a471a371a271a451a0515431))).map Grid.toRows)
private def box27686_17_gram1437_run0 : Option (Grid 12) := box27686_17_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1437_run0_eq : (box27686_17_gram1435_right.bind (run row27686Orientation.signs 32 0x98b696759843954395714351974154318621762184a082a0213061a58193a073a653765391438043635254715371a27184a032a098402130632043a732a7a3755273a07375a1a471a371a271a451a0515431)) = box27686_17_gram1437_run0 := by decide +kernel

private def box27686_17_gram1437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1437_run0.bind (run row27686Orientation.signs 9 0x98b696759843954395714351974154318621))).map Grid.toRows)
private def box27686_17_gram1437_run32 : Option (Grid 12) := box27686_17_gram1437_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1437_run32_eq : (box27686_17_gram1437_run0.bind (run row27686Orientation.signs 9 0x98b696759843954395714351974154318621)) = box27686_17_gram1437_run32 := by decide +kernel

private theorem box27686_17_gram1437_run : box27686_17_gram1435_right.bind (run row27686Orientation.signs 41 0x98b696759843954395714351974154318621762184a082a0213061a58193a073a653765391438043635254715371a27184a032a098402130632043a732a7a3755273a07375a1a471a371a271a451a0515431) = box27686_17_gram1437_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696759843954395714351974154318621762184a082a0213061a58193a073a653765391438043635254715371a27184a032a098402130632043a732a7a3755273a07375a1a471a371a271a451a0515431 box27686_17_gram1437_run0_eq (box27686_17_gram1437_run32_eq)

def box27686_17_gram1437 : Tree 12 := .close 41 0x98b696759843954395714351974154318621762184a082a0213061a58193a073a653765391438043635254715371a27184a032a098402130632043a732a7a3755273a07375a1a471a371a271a451a0515431
private theorem box27686_17_gram1437_checked : box27686_17_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1435_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1437_run (by decide +kernel)

def box27686_17_gram1435 : Tree 12 := .split 27 0x403160218043615284a0213043a75273a073a451435154314031327054715371705184a743a7807375a1a471a3713271873175317031 1 10 (126464569001375) box27686_17_gram1436 box27686_17_gram1437
private theorem box27686_17_gram1435_checked : box27686_17_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1434_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1435_run box27686_17_gram1435_left_eq box27686_17_gram1435_right_eq box27686_17_gram1436_checked box27686_17_gram1437_checked

private def box27686_17_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1434_right.bind (run row27686Orientation.signs 5 0x327032a7a37197317031))).map Grid.toRows)
private def box27686_17_gram1438_run0 : Option (Grid 12) := box27686_17_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1438_run0_eq : (box27686_17_gram1434_right.bind (run row27686Orientation.signs 5 0x327032a7a37197317031)) = box27686_17_gram1438_run0 := by decide +kernel

private theorem box27686_17_gram1438_run : box27686_17_gram1434_right.bind (run row27686Orientation.signs 5 0x327032a7a37197317031) = box27686_17_gram1438_run0 :=
  box27686_17_gram1438_run0_eq

private def box27686_17_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1438_run0 0 0 1 10 (126464569001375) false).map Grid.toRows)
private def box27686_17_gram1438_left : Option (Grid 12) := box27686_17_gram1438_leftRows.map Grid.ofRows
private theorem box27686_17_gram1438_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1438_run0 0 0 1 10 (126464569001375) false = box27686_17_gram1438_left := by decide +kernel

private def box27686_17_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1438_run0 0 0 1 10 (126464569001375) true).map Grid.toRows)
private def box27686_17_gram1438_right : Option (Grid 12) := box27686_17_gram1438_rightRows.map Grid.ofRows
private theorem box27686_17_gram1438_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1438_run0 0 0 1 10 (126464569001375) true = box27686_17_gram1438_right := by decide +kernel

private def box27686_17_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1438_left.bind (run row27686Orientation.signs 14 0x32708073914387a17051403184a743a787a375a154a1a471a371a051))).map Grid.toRows)
private def box27686_17_gram1439_run0 : Option (Grid 12) := box27686_17_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1439_run0_eq : (box27686_17_gram1438_left.bind (run row27686Orientation.signs 14 0x32708073914387a17051403184a743a787a375a154a1a471a371a051)) = box27686_17_gram1439_run0 := by decide +kernel

private theorem box27686_17_gram1439_run : box27686_17_gram1438_left.bind (run row27686Orientation.signs 14 0x32708073914387a17051403184a743a787a375a154a1a471a371a051) = box27686_17_gram1439_run0 :=
  box27686_17_gram1439_run0_eq

private def box27686_17_gram1439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1439_run0 0 0 3 7 (105765654809207) false).map Grid.toRows)
private def box27686_17_gram1439_left : Option (Grid 12) := box27686_17_gram1439_leftRows.map Grid.ofRows
private theorem box27686_17_gram1439_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1439_run0 0 0 3 7 (105765654809207) false = box27686_17_gram1439_left := by decide +kernel

private def box27686_17_gram1439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1439_run0 0 0 3 7 (105765654809207) true).map Grid.toRows)
private def box27686_17_gram1439_right : Option (Grid 12) := box27686_17_gram1439_rightRows.map Grid.ofRows
private theorem box27686_17_gram1439_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1439_run0 0 0 3 7 (105765654809207) true = box27686_17_gram1439_right := by decide +kernel

private def box27686_17_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1439_left.bind (run row27686Orientation.signs 32 0x98b69675867595717621984096b861a597838573807376539843635287a19731a621862184a021306320849381938273527380739143615287a152a1a271403160213270213043a732a787a381935273a07391436072a37153714371703132709840))).map Grid.toRows)
private def box27686_17_gram1440_run0 : Option (Grid 12) := box27686_17_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1440_run0_eq : (box27686_17_gram1439_left.bind (run row27686Orientation.signs 32 0x98b69675867595717621984096b861a597838573807376539843635287a19731a621862184a021306320849381938273527380739143615287a152a1a271403160213270213043a732a787a381935273a07391436072a37153714371703132709840)) = box27686_17_gram1440_run0 := by decide +kernel

private def box27686_17_gram1440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1440_run0.bind (run row27686Orientation.signs 17 0x98b69675867595717621984096b861a597838573807376539843635287a19731a621))).map Grid.toRows)
private def box27686_17_gram1440_run32 : Option (Grid 12) := box27686_17_gram1440_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1440_run32_eq : (box27686_17_gram1440_run0.bind (run row27686Orientation.signs 17 0x98b69675867595717621984096b861a597838573807376539843635287a19731a621)) = box27686_17_gram1440_run32 := by decide +kernel

private theorem box27686_17_gram1440_run : box27686_17_gram1439_left.bind (run row27686Orientation.signs 49 0x98b69675867595717621984096b861a597838573807376539843635287a19731a621862184a021306320849381938273527380739143615287a152a1a271403160213270213043a732a787a381935273a07391436072a37153714371703132709840) = box27686_17_gram1440_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b69675867595717621984096b861a597838573807376539843635287a19731a621862184a021306320849381938273527380739143615287a152a1a271403160213270213043a732a787a381935273a07391436072a37153714371703132709840 box27686_17_gram1440_run0_eq (box27686_17_gram1440_run32_eq)

def box27686_17_gram1440 : Tree 12 := .close 49 0x98b69675867595717621984096b861a597838573807376539843635287a19731a621862184a021306320849381938273527380739143615287a152a1a271403160213270213043a732a787a381935273a07391436072a37153714371703132709840
private theorem box27686_17_gram1440_checked : box27686_17_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1439_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1440_run (by decide +kernel)

private def box27686_17_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1439_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a58073984387a1a621862184a082a0a980a940213081939543914390438043615252a19571a27184a032709840213043a732a75273a0738073a371537132717031))).map Grid.toRows)
private def box27686_17_gram1441_run0 : Option (Grid 12) := box27686_17_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1441_run0_eq : (box27686_17_gram1439_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896a561a58073984387a1a621862184a082a0a980a940213081939543914390438043615252a19571a27184a032709840213043a732a75273a0738073a371537132717031)) = box27686_17_gram1441_run0 := by decide +kernel

private def box27686_17_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1441_run0.bind (run row27686Orientation.signs 6 0x862182a086b996b896a561a5))).map Grid.toRows)
private def box27686_17_gram1441_run32 : Option (Grid 12) := box27686_17_gram1441_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1441_run32_eq : (box27686_17_gram1441_run0.bind (run row27686Orientation.signs 6 0x862182a086b996b896a561a5)) = box27686_17_gram1441_run32 := by decide +kernel

private theorem box27686_17_gram1441_run : box27686_17_gram1439_right.bind (run row27686Orientation.signs 38 0x862182a086b996b896a561a58073984387a1a621862184a082a0a980a940213081939543914390438043615252a19571a27184a032709840213043a732a75273a0738073a371537132717031) = box27686_17_gram1441_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x862182a086b996b896a561a58073984387a1a621862184a082a0a980a940213081939543914390438043615252a19571a27184a032709840213043a732a75273a0738073a371537132717031 box27686_17_gram1441_run0_eq (box27686_17_gram1441_run32_eq)

def box27686_17_gram1441 : Tree 12 := .close 38 0x862182a086b996b896a561a58073984387a1a621862184a082a0a980a940213081939543914390438043615252a19571a27184a032709840213043a732a75273a0738073a371537132717031
private theorem box27686_17_gram1441_checked : box27686_17_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1439_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1441_run (by decide +kernel)

def box27686_17_gram1439 : Tree 12 := .split 14 0x32708073914387a17051403184a743a787a375a154a1a471a371a051 3 7 (105765654809207) box27686_17_gram1440 box27686_17_gram1441
private theorem box27686_17_gram1439_checked : box27686_17_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1438_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1439_run box27686_17_gram1439_left_eq box27686_17_gram1439_right_eq box27686_17_gram1440_checked box27686_17_gram1441_checked

private def box27686_17_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1438_right.bind (run row27686Orientation.signs 32 0x108381a280a2826182a086b921a7967561759753a27176219540213061a59571a0515031a62198a03270a9408073914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_17_gram1442_run0 : Option (Grid 12) := box27686_17_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1442_run0_eq : (box27686_17_gram1438_right.bind (run row27686Orientation.signs 32 0x108381a280a2826182a086b921a7967561759753a27176219540213061a59571a0515031a62198a03270a9408073914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371)) = box27686_17_gram1442_run0 := by decide +kernel

private def box27686_17_gram1442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1442_run0.bind (run row27686Orientation.signs 9 0x108381a280a2826182a086b921a796756175))).map Grid.toRows)
private def box27686_17_gram1442_run32 : Option (Grid 12) := box27686_17_gram1442_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1442_run32_eq : (box27686_17_gram1442_run0.bind (run row27686Orientation.signs 9 0x108381a280a2826182a086b921a796756175)) = box27686_17_gram1442_run32 := by decide +kernel

private theorem box27686_17_gram1442_run : box27686_17_gram1438_right.bind (run row27686Orientation.signs 41 0x108381a280a2826182a086b921a7967561759753a27176219540213061a59571a0515031a62198a03270a9408073914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371) = box27686_17_gram1442_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x108381a280a2826182a086b921a7967561759753a27176219540213061a59571a0515031a62198a03270a9408073914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371 box27686_17_gram1442_run0_eq (box27686_17_gram1442_run32_eq)

def box27686_17_gram1442 : Tree 12 := .close 41 0x108381a280a2826182a086b921a7967561759753a27176219540213061a59571a0515031a62198a03270a9408073914376a2615252a154715371a271527170514031213043a732a787a3a07375a1a471a371
private theorem box27686_17_gram1442_checked : box27686_17_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1438_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1442_run (by decide +kernel)

def box27686_17_gram1438 : Tree 12 := .split 5 0x327032a7a37197317031 1 10 (126464569001375) box27686_17_gram1439 box27686_17_gram1442
private theorem box27686_17_gram1438_checked : box27686_17_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1434_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1438_run box27686_17_gram1438_left_eq box27686_17_gram1438_right_eq box27686_17_gram1439_checked box27686_17_gram1442_checked

def box27686_17_gram1434 : Tree 12 := .split 5 0x9541914343a7a273a371 1 7 (-57337508458919) box27686_17_gram1435 box27686_17_gram1438
private theorem box27686_17_gram1434_checked : box27686_17_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1420_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1434_run box27686_17_gram1434_left_eq box27686_17_gram1434_right_eq box27686_17_gram1435_checked box27686_17_gram1438_checked

def box27686_17_gram1420 : Tree 12 := .split 3 0xa051507375a1 3 7 (99804057662636) box27686_17_gram1421 box27686_17_gram1434
theorem box27686_17_gram1420_checked : box27686_17_gram1420.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1419_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1420_run box27686_17_gram1420_left_eq box27686_17_gram1420_right_eq box27686_17_gram1421_checked box27686_17_gram1434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

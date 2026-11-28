module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram205_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_12_gram227_run0 : Option (Grid 11) := box36647_12_gram227_run0Rows.map Grid.ofRows
private theorem box36647_12_gram227_run0_eq : (box36647_12_gram205_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram227_run0 := by decide +kernel

private theorem box36647_12_gram227_run : box36647_12_gram205_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram227_run0 :=
  box36647_12_gram227_run0_eq

private def box36647_12_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram227_run0 0 0 4 5 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram227_left : Option (Grid 11) := box36647_12_gram227_leftRows.map Grid.ofRows
private theorem box36647_12_gram227_left_eq : splitChild? row36647Orientation.signs box36647_12_gram227_run0 0 0 4 5 (87961694398547) false = box36647_12_gram227_left := by decide +kernel

private def box36647_12_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram227_run0 0 0 4 5 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram227_right : Option (Grid 11) := box36647_12_gram227_rightRows.map Grid.ofRows
private theorem box36647_12_gram227_right_eq : splitChild? row36647Orientation.signs box36647_12_gram227_run0 0 0 4 5 (87961694398547) true = box36647_12_gram227_right := by decide +kernel

private def box36647_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram227_left.bind (run row36647Orientation.signs 8 0xa45242a6a452425121a66194915442a6a4659564))).map Grid.toRows)
private def box36647_12_gram228_run0 : Option (Grid 11) := box36647_12_gram228_run0Rows.map Grid.ofRows
private theorem box36647_12_gram228_run0_eq : (box36647_12_gram227_left.bind (run row36647Orientation.signs 8 0xa45242a6a452425121a66194915442a6a4659564)) = box36647_12_gram228_run0 := by decide +kernel

private def box36647_12_gram228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram228_run0.bind (run row36647Orientation.signs 2 0xa45242a6))).map Grid.toRows)
private def box36647_12_gram228_run8 : Option (Grid 11) := box36647_12_gram228_run8Rows.map Grid.ofRows
private theorem box36647_12_gram228_run8_eq : (box36647_12_gram228_run0.bind (run row36647Orientation.signs 2 0xa45242a6)) = box36647_12_gram228_run8 := by decide +kernel

private theorem box36647_12_gram228_run : box36647_12_gram227_left.bind (run row36647Orientation.signs 10 0xa45242a6a452425121a66194915442a6a4659564) = box36647_12_gram228_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa45242a6a452425121a66194915442a6a4659564 box36647_12_gram228_run0_eq (box36647_12_gram228_run8_eq)

private def box36647_12_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram228_run8 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram228_left : Option (Grid 11) := box36647_12_gram228_leftRows.map Grid.ofRows
private theorem box36647_12_gram228_left_eq : splitChild? row36647Orientation.signs box36647_12_gram228_run8 0 0 4 6 (-187378836967209) false = box36647_12_gram228_left := by decide +kernel

private def box36647_12_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram228_run8 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram228_right : Option (Grid 11) := box36647_12_gram228_rightRows.map Grid.ofRows
private theorem box36647_12_gram228_right_eq : splitChild? row36647Orientation.signs box36647_12_gram228_run8 0 0 4 6 (-187378836967209) true = box36647_12_gram228_right := by decide +kernel

private def box36647_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram228_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
private def box36647_12_gram229_run0 : Option (Grid 11) := box36647_12_gram229_run0Rows.map Grid.ofRows
private theorem box36647_12_gram229_run0_eq : (box36647_12_gram228_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_12_gram229_run0 := by decide +kernel

private theorem box36647_12_gram229_run : box36647_12_gram228_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_12_gram229_run0 :=
  box36647_12_gram229_run0_eq

private def box36647_12_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram229_run0 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram229_left : Option (Grid 11) := box36647_12_gram229_leftRows.map Grid.ofRows
private theorem box36647_12_gram229_left_eq : splitChild? row36647Orientation.signs box36647_12_gram229_run0 0 0 5 6 (87961694398547) false = box36647_12_gram229_left := by decide +kernel

private def box36647_12_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram229_run0 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram229_right : Option (Grid 11) := box36647_12_gram229_rightRows.map Grid.ofRows
private theorem box36647_12_gram229_right_eq : splitChild? row36647Orientation.signs box36647_12_gram229_run0 0 0 5 6 (87961694398547) true = box36647_12_gram229_right := by decide +kernel

private def box36647_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram229_left.bind (run row36647Orientation.signs 8 0x765182a642a67195a465a265956461546152))).map Grid.toRows)
private def box36647_12_gram230_run0 : Option (Grid 11) := box36647_12_gram230_run0Rows.map Grid.ofRows
private theorem box36647_12_gram230_run0_eq : (box36647_12_gram229_left.bind (run row36647Orientation.signs 8 0x765182a642a67195a465a265956461546152)) = box36647_12_gram230_run0 := by decide +kernel

private def box36647_12_gram230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram230_run0.bind (run row36647Orientation.signs 1 0x7651))).map Grid.toRows)
private def box36647_12_gram230_run8 : Option (Grid 11) := box36647_12_gram230_run8Rows.map Grid.ofRows
private theorem box36647_12_gram230_run8_eq : (box36647_12_gram230_run0.bind (run row36647Orientation.signs 1 0x7651)) = box36647_12_gram230_run8 := by decide +kernel

private theorem box36647_12_gram230_run : box36647_12_gram229_left.bind (run row36647Orientation.signs 9 0x765182a642a67195a465a265956461546152) = box36647_12_gram230_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x765182a642a67195a465a265956461546152 box36647_12_gram230_run0_eq (box36647_12_gram230_run8_eq)

private def box36647_12_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram230_run8 0 0 4 5 (81748122988006) false).map Grid.toRows)
private def box36647_12_gram230_left : Option (Grid 11) := box36647_12_gram230_leftRows.map Grid.ofRows
private theorem box36647_12_gram230_left_eq : splitChild? row36647Orientation.signs box36647_12_gram230_run8 0 0 4 5 (81748122988006) false = box36647_12_gram230_left := by decide +kernel

private def box36647_12_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram230_run8 0 0 4 5 (81748122988006) true).map Grid.toRows)
private def box36647_12_gram230_right : Option (Grid 11) := box36647_12_gram230_rightRows.map Grid.ofRows
private theorem box36647_12_gram230_right_eq : splitChild? row36647Orientation.signs box36647_12_gram230_run8 0 0 4 5 (81748122988006) true = box36647_12_gram230_right := by decide +kernel

private def box36647_12_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram230_left.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465a16586a49564915461542154a4524251))).map Grid.toRows)
private def box36647_12_gram231_run0 : Option (Grid 11) := box36647_12_gram231_run0Rows.map Grid.ofRows
private theorem box36647_12_gram231_run0_eq : (box36647_12_gram230_left.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465a16586a49564915461542154a4524251)) = box36647_12_gram231_run0 := by decide +kernel

private def box36647_12_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram231_run0.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465))).map Grid.toRows)
private def box36647_12_gram231_run8 : Option (Grid 11) := box36647_12_gram231_run8Rows.map Grid.ofRows
private theorem box36647_12_gram231_run8_eq : (box36647_12_gram231_run0.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465)) = box36647_12_gram231_run8 := by decide +kernel

private def box36647_12_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram231_run8.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a791))).map Grid.toRows)
private def box36647_12_gram231_run16 : Option (Grid 11) := box36647_12_gram231_run16Rows.map Grid.ofRows
private theorem box36647_12_gram231_run16_eq : (box36647_12_gram231_run8.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a791)) = box36647_12_gram231_run16 := by decide +kernel

private def box36647_12_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram231_run16.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a6))).map Grid.toRows)
private def box36647_12_gram231_run24 : Option (Grid 11) := box36647_12_gram231_run24Rows.map Grid.ofRows
private theorem box36647_12_gram231_run24_eq : (box36647_12_gram231_run16.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a6)) = box36647_12_gram231_run24 := by decide +kernel

private def box36647_12_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram231_run24.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a052))).map Grid.toRows)
private def box36647_12_gram231_run32 : Option (Grid 11) := box36647_12_gram231_run32Rows.map Grid.ofRows
private theorem box36647_12_gram231_run32_eq : (box36647_12_gram231_run24.bind (run row36647Orientation.signs 8 0x40a8a075a765a08470838073a452a052)) = box36647_12_gram231_run32 := by decide +kernel

private theorem box36647_12_gram231_run : box36647_12_gram230_left.bind (run row36647Orientation.signs 40 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465a16586a49564915461542154a4524251) = box36647_12_gram231_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465a16586a49564915461542154a4524251 box36647_12_gram231_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465 box36647_12_gram231_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a791 box36647_12_gram231_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a6 box36647_12_gram231_run24_eq (box36647_12_gram231_run32_eq))))

def box36647_12_gram231 : Tree 11 := .close 40 0x40a8a075a765a08470838073a452a05287427042769140518041502181a982a672a5a76598649154715421545042a7917691a9614051502142a674957195a465a16586a49564915461542154a4524251
private theorem box36647_12_gram231_checked : box36647_12_gram231.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram230_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram231_run (by decide +kernel)

private def box36647_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram230_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a674957195a46595648254915421544251))).map Grid.toRows)
private def box36647_12_gram232_run0 : Option (Grid 11) := box36647_12_gram232_run0Rows.map Grid.ofRows
private theorem box36647_12_gram232_run0_eq : (box36647_12_gram230_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a674957195a46595648254915421544251)) = box36647_12_gram232_run0 := by decide +kernel

private def box36647_12_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram232_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a6))).map Grid.toRows)
private def box36647_12_gram232_run8 : Option (Grid 11) := box36647_12_gram232_run8Rows.map Grid.ofRows
private theorem box36647_12_gram232_run8_eq : (box36647_12_gram232_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a6)) = box36647_12_gram232_run8 := by decide +kernel

private def box36647_12_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram232_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a452a05287427042504240518041502181a972a5a7659864))).map Grid.toRows)
private def box36647_12_gram232_run16 : Option (Grid 11) := box36647_12_gram232_run16Rows.map Grid.ofRows
private theorem box36647_12_gram232_run16_eq : (box36647_12_gram232_run8.bind (run row36647Orientation.signs 8 0x40a8a0848073a452a05287427042504240518041502181a972a5a7659864)) = box36647_12_gram232_run16 := by decide +kernel

private def box36647_12_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram232_run16.bind (run row36647Orientation.signs 7 0x40a8a0848073a452a05287427042))).map Grid.toRows)
private def box36647_12_gram232_run24 : Option (Grid 11) := box36647_12_gram232_run24Rows.map Grid.ofRows
private theorem box36647_12_gram232_run24_eq : (box36647_12_gram232_run16.bind (run row36647Orientation.signs 7 0x40a8a0848073a452a05287427042)) = box36647_12_gram232_run24 := by decide +kernel

private theorem box36647_12_gram232_run : box36647_12_gram230_right.bind (run row36647Orientation.signs 31 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a674957195a46595648254915421544251) = box36647_12_gram232_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a674957195a46595648254915421544251 box36647_12_gram232_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a6 box36647_12_gram232_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a0848073a452a05287427042504240518041502181a972a5a7659864 box36647_12_gram232_run16_eq (box36647_12_gram232_run24_eq)))

def box36647_12_gram232 : Tree 11 := .close 31 0x40a8a0848073a452a05287427042504240518041502181a972a5a765986421545042a7917691a9614051502142a674957195a46595648254915421544251
private theorem box36647_12_gram232_checked : box36647_12_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram230_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram232_run (by decide +kernel)

def box36647_12_gram230 : Tree 11 := .split 9 0x765182a642a67195a465a265956461546152 4 5 (81748122988006) box36647_12_gram231 box36647_12_gram232
private theorem box36647_12_gram230_checked : box36647_12_gram230.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram229_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram230_run box36647_12_gram230_left_eq box36647_12_gram230_right_eq box36647_12_gram231_checked box36647_12_gram232_checked

private def box36647_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram229_right.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a67495a465a265a1657165956461546152))).map Grid.toRows)
private def box36647_12_gram233_run0 : Option (Grid 11) := box36647_12_gram233_run0Rows.map Grid.ofRows
private theorem box36647_12_gram233_run0_eq : (box36647_12_gram229_right.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a67495a465a265a1657165956461546152)) = box36647_12_gram233_run0 := by decide +kernel

private def box36647_12_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram233_run0.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a6))).map Grid.toRows)
private def box36647_12_gram233_run8 : Option (Grid 11) := box36647_12_gram233_run8Rows.map Grid.ofRows
private theorem box36647_12_gram233_run8_eq : (box36647_12_gram233_run0.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a6)) = box36647_12_gram233_run8 := by decide +kernel

private def box36647_12_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram233_run8.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651))).map Grid.toRows)
private def box36647_12_gram233_run16 : Option (Grid 11) := box36647_12_gram233_run16Rows.map Grid.ofRows
private theorem box36647_12_gram233_run16_eq : (box36647_12_gram233_run8.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651)) = box36647_12_gram233_run16 := by decide +kernel

private def box36647_12_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram233_run16.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a79176914051715474925061))).map Grid.toRows)
private def box36647_12_gram233_run24 : Option (Grid 11) := box36647_12_gram233_run24Rows.map Grid.ofRows
private theorem box36647_12_gram233_run24_eq : (box36647_12_gram233_run16.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a79176914051715474925061)) = box36647_12_gram233_run24 := by decide +kernel

private def box36647_12_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram233_run24.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492))).map Grid.toRows)
private def box36647_12_gram233_run32 : Option (Grid 11) := box36647_12_gram233_run32Rows.map Grid.ofRows
private theorem box36647_12_gram233_run32_eq : (box36647_12_gram233_run24.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492)) = box36647_12_gram233_run32 := by decide +kernel

private def box36647_12_gram233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram233_run32.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8))).map Grid.toRows)
private def box36647_12_gram233_run40 : Option (Grid 11) := box36647_12_gram233_run40Rows.map Grid.ofRows
private theorem box36647_12_gram233_run40_eq : (box36647_12_gram233_run32.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8)) = box36647_12_gram233_run40 := by decide +kernel

private def box36647_12_gram233_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram233_run40.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a8))).map Grid.toRows)
private def box36647_12_gram233_run48 : Option (Grid 11) := box36647_12_gram233_run48Rows.map Grid.ofRows
private theorem box36647_12_gram233_run48_eq : (box36647_12_gram233_run40.bind (run row36647Orientation.signs 8 0xa254a4834283827343728742a342321082a943a8)) = box36647_12_gram233_run48 := by decide +kernel

private def box36647_12_gram233_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram233_run48.bind (run row36647Orientation.signs 2 0xa254a483))).map Grid.toRows)
private def box36647_12_gram233_run56 : Option (Grid 11) := box36647_12_gram233_run56Rows.map Grid.ofRows
private theorem box36647_12_gram233_run56_eq : (box36647_12_gram233_run48.bind (run row36647Orientation.signs 2 0xa254a483)) = box36647_12_gram233_run56 := by decide +kernel

private theorem box36647_12_gram233_run : box36647_12_gram229_right.bind (run row36647Orientation.signs 58 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a67495a465a265a1657165956461546152) = box36647_12_gram233_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a67495a465a265a1657165956461546152 box36647_12_gram233_run0_eq (run_from_eq row36647Orientation.signs 8 42 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a6 box36647_12_gram233_run8_eq (run_from_eq row36647Orientation.signs 8 34 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651 box36647_12_gram233_run16_eq (run_from_eq row36647Orientation.signs 8 26 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a79176914051715474925061 box36647_12_gram233_run24_eq (run_from_eq row36647Orientation.signs 8 18 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492 box36647_12_gram233_run32_eq (run_from_eq row36647Orientation.signs 8 10 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8 box36647_12_gram233_run40_eq (run_from_eq row36647Orientation.signs 8 2 0xa254a4834283827343728742a342321082a943a8 box36647_12_gram233_run48_eq (box36647_12_gram233_run56_eq)))))))

def box36647_12_gram233 : Tree 11 := .close 58 0xa254a4834283827343728742a342321082a943a831844372a342324043a87492a34243a8927672a5a7657691a361312071547492637272a5a7917691405171547492506181a9927672a598646052a791a9617651502186a4915471542154a45282a642a67495a465a265a1657165956461546152
private theorem box36647_12_gram233_checked : box36647_12_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram229_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram233_run (by decide +kernel)

def box36647_12_gram229 : Tree 11 := .split 1 0x8694 5 6 (87961694398547) box36647_12_gram230 box36647_12_gram233
private theorem box36647_12_gram229_checked : box36647_12_gram229.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram228_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram229_run box36647_12_gram229_left_eq box36647_12_gram229_right_eq box36647_12_gram230_checked box36647_12_gram233_checked

private def box36647_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram228_right.bind (run row36647Orientation.signs 3 0x654242a6a465))).map Grid.toRows)
private def box36647_12_gram234_run0 : Option (Grid 11) := box36647_12_gram234_run0Rows.map Grid.ofRows
private theorem box36647_12_gram234_run0_eq : (box36647_12_gram228_right.bind (run row36647Orientation.signs 3 0x654242a6a465)) = box36647_12_gram234_run0 := by decide +kernel

private theorem box36647_12_gram234_run : box36647_12_gram228_right.bind (run row36647Orientation.signs 3 0x654242a6a465) = box36647_12_gram234_run0 :=
  box36647_12_gram234_run0_eq

def box36647_12_gram234 : Tree 11 := .close 3 0x654242a6a465
private theorem box36647_12_gram234_checked : box36647_12_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram228_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram234_run (by decide +kernel)

def box36647_12_gram228 : Tree 11 := .split 10 0xa45242a6a452425121a66194915442a6a4659564 4 6 (-187378836967209) box36647_12_gram229 box36647_12_gram234
private theorem box36647_12_gram228_checked : box36647_12_gram228.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram227_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram228_run box36647_12_gram228_left_eq box36647_12_gram228_right_eq box36647_12_gram229_checked box36647_12_gram234_checked

private def box36647_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram227_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_12_gram235_run0 : Option (Grid 11) := box36647_12_gram235_run0Rows.map Grid.ofRows
private theorem box36647_12_gram235_run0_eq : (box36647_12_gram227_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_12_gram235_run0 := by decide +kernel

private theorem box36647_12_gram235_run : box36647_12_gram227_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_12_gram235_run0 :=
  box36647_12_gram235_run0_eq

private def box36647_12_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram235_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram235_left : Option (Grid 11) := box36647_12_gram235_leftRows.map Grid.ofRows
private theorem box36647_12_gram235_left_eq : splitChild? row36647Orientation.signs box36647_12_gram235_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram235_left := by decide +kernel

private def box36647_12_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram235_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram235_right : Option (Grid 11) := box36647_12_gram235_rightRows.map Grid.ofRows
private theorem box36647_12_gram235_right_eq : splitChild? row36647Orientation.signs box36647_12_gram235_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram235_right := by decide +kernel

private def box36647_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram235_left.bind (run row36647Orientation.signs 8 0xa0525042502182542154425121a661949864915442a6a49686949564))).map Grid.toRows)
private def box36647_12_gram236_run0 : Option (Grid 11) := box36647_12_gram236_run0Rows.map Grid.ofRows
private theorem box36647_12_gram236_run0_eq : (box36647_12_gram235_left.bind (run row36647Orientation.signs 8 0xa0525042502182542154425121a661949864915442a6a49686949564)) = box36647_12_gram236_run0 := by decide +kernel

private def box36647_12_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram236_run0.bind (run row36647Orientation.signs 6 0xa05250425021825421544251))).map Grid.toRows)
private def box36647_12_gram236_run8 : Option (Grid 11) := box36647_12_gram236_run8Rows.map Grid.ofRows
private theorem box36647_12_gram236_run8_eq : (box36647_12_gram236_run0.bind (run row36647Orientation.signs 6 0xa05250425021825421544251)) = box36647_12_gram236_run8 := by decide +kernel

private theorem box36647_12_gram236_run : box36647_12_gram235_left.bind (run row36647Orientation.signs 14 0xa0525042502182542154425121a661949864915442a6a49686949564) = box36647_12_gram236_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa0525042502182542154425121a661949864915442a6a49686949564 box36647_12_gram236_run0_eq (box36647_12_gram236_run8_eq)

private def box36647_12_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram236_run8 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram236_left : Option (Grid 11) := box36647_12_gram236_leftRows.map Grid.ofRows
private theorem box36647_12_gram236_left_eq : splitChild? row36647Orientation.signs box36647_12_gram236_run8 0 0 5 6 (87961694398547) false = box36647_12_gram236_left := by decide +kernel

private def box36647_12_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram236_run8 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram236_right : Option (Grid 11) := box36647_12_gram236_rightRows.map Grid.ofRows
private theorem box36647_12_gram236_right_eq : splitChild? row36647Orientation.signs box36647_12_gram236_run8 0 0 5 6 (87961694398547) true = box36647_12_gram236_right := by decide +kernel

private def box36647_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram236_left.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_12_gram237_run0 : Option (Grid 11) := box36647_12_gram237_run0Rows.map Grid.ofRows
private theorem box36647_12_gram237_run0_eq : (box36647_12_gram236_left.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495a465a265a16571652165956461546152)) = box36647_12_gram237_run0 := by decide +kernel

private def box36647_12_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run0.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495))).map Grid.toRows)
private def box36647_12_gram237_run8 : Option (Grid 11) := box36647_12_gram237_run8Rows.map Grid.ofRows
private theorem box36647_12_gram237_run8_eq : (box36647_12_gram237_run0.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495)) = box36647_12_gram237_run8 := by decide +kernel

private def box36647_12_gram237_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run8.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a96140517654))).map Grid.toRows)
private def box36647_12_gram237_run16 : Option (Grid 11) := box36647_12_gram237_run16Rows.map Grid.ofRows
private theorem box36647_12_gram237_run16_eq : (box36647_12_gram237_run8.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a96140517654)) = box36647_12_gram237_run16 := by decide +kernel

private def box36647_12_gram237_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run16.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a9))).map Grid.toRows)
private def box36647_12_gram237_run24 : Option (Grid 11) := box36647_12_gram237_run24Rows.map Grid.ofRows
private theorem box36647_12_gram237_run24_eq : (box36647_12_gram237_run16.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a9)) = box36647_12_gram237_run24 := by decide +kernel

private def box36647_12_gram237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run24.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492))).map Grid.toRows)
private def box36647_12_gram237_run32 : Option (Grid 11) := box36647_12_gram237_run32Rows.map Grid.ofRows
private theorem box36647_12_gram237_run32_eq : (box36647_12_gram237_run24.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492)) = box36647_12_gram237_run32 := by decide +kernel

private def box36647_12_gram237_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run32.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a361327031207165))).map Grid.toRows)
private def box36647_12_gram237_run40 : Option (Grid 11) := box36647_12_gram237_run40Rows.map Grid.ofRows
private theorem box36647_12_gram237_run40_eq : (box36647_12_gram237_run32.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a361327031207165)) = box36647_12_gram237_run40 := by decide +kernel

private def box36647_12_gram237_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run40.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a8))).map Grid.toRows)
private def box36647_12_gram237_run48 : Option (Grid 11) := box36647_12_gram237_run48Rows.map Grid.ofRows
private theorem box36647_12_gram237_run48_eq : (box36647_12_gram237_run40.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a8)) = box36647_12_gram237_run48 := by decide +kernel

private def box36647_12_gram237_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run48.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a34293427432))).map Grid.toRows)
private def box36647_12_gram237_run56 : Option (Grid 11) := box36647_12_gram237_run56Rows.map Grid.ofRows
private theorem box36647_12_gram237_run56_eq : (box36647_12_gram237_run48.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a34293427432)) = box36647_12_gram237_run56 := by decide +kernel

private def box36647_12_gram237_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run56.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a85397))).map Grid.toRows)
private def box36647_12_gram237_run64 : Option (Grid 11) := box36647_12_gram237_run64Rows.map Grid.ofRows
private theorem box36647_12_gram237_run64_eq : (box36647_12_gram237_run56.bind (run row36647Orientation.signs 8 0x2130317632a5637571657694a3846354437253427432324063a843a85397)) = box36647_12_gram237_run64 := by decide +kernel

private def box36647_12_gram237_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram237_run64.bind (run row36647Orientation.signs 7 0x2130317632a5637571657694a384))).map Grid.toRows)
private def box36647_12_gram237_run72 : Option (Grid 11) := box36647_12_gram237_run72Rows.map Grid.ofRows
private theorem box36647_12_gram237_run72_eq : (box36647_12_gram237_run64.bind (run row36647Orientation.signs 7 0x2130317632a5637571657694a384)) = box36647_12_gram237_run72 := by decide +kernel

private theorem box36647_12_gram237_run : box36647_12_gram236_left.bind (run row36647Orientation.signs 79 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495a465a265a16571652165956461546152) = box36647_12_gram237_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495a465a265a16571652165956461546152 box36647_12_gram237_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495 box36647_12_gram237_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a96140517654 box36647_12_gram237_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a9 box36647_12_gram237_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492 box36647_12_gram237_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a361327031207165 box36647_12_gram237_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a8 box36647_12_gram237_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a34293427432 box36647_12_gram237_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x2130317632a5637571657694a3846354437253427432324063a843a85397 box36647_12_gram237_run64_eq (box36647_12_gram237_run72_eq)))))))))

def box36647_12_gram237 : Tree 11 := .close 79 0x2130317632a5637571657694a3846354437253427432324063a843a8539742a6a475a76563724372a342934274327691324043a87165a3427691324043a87165a342769143a8a36132703120716570836372874270427691327071547492704272a5a7657492a7917691804181a992a672a57165a7917691a961405176549154715450424051502182a642a67495a465a265a16571652165956461546152
private theorem box36647_12_gram237_checked : box36647_12_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram236_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram237_run (by decide +kernel)

private def box36647_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram236_right.bind (run row36647Orientation.signs 4 0x82a6a26595646152))).map Grid.toRows)
private def box36647_12_gram238_run0 : Option (Grid 11) := box36647_12_gram238_run0Rows.map Grid.ofRows
private theorem box36647_12_gram238_run0_eq : (box36647_12_gram236_right.bind (run row36647Orientation.signs 4 0x82a6a26595646152)) = box36647_12_gram238_run0 := by decide +kernel

private theorem box36647_12_gram238_run : box36647_12_gram236_right.bind (run row36647Orientation.signs 4 0x82a6a26595646152) = box36647_12_gram238_run0 :=
  box36647_12_gram238_run0_eq

private def box36647_12_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram238_run0 0 0 4 5 (94175265809088) false).map Grid.toRows)
private def box36647_12_gram238_left : Option (Grid 11) := box36647_12_gram238_leftRows.map Grid.ofRows
private theorem box36647_12_gram238_left_eq : splitChild? row36647Orientation.signs box36647_12_gram238_run0 0 0 4 5 (94175265809088) false = box36647_12_gram238_left := by decide +kernel

private def box36647_12_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram238_run0 0 0 4 5 (94175265809088) true).map Grid.toRows)
private def box36647_12_gram238_right : Option (Grid 11) := box36647_12_gram238_rightRows.map Grid.ofRows
private theorem box36647_12_gram238_right_eq : splitChild? row36647Orientation.signs box36647_12_gram238_run0 0 0 4 5 (94175265809088) true = box36647_12_gram238_right := by decide +kernel

private def box36647_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram238_left.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195a465a165216595648254915461544251))).map Grid.toRows)
private def box36647_12_gram239_run0 : Option (Grid 11) := box36647_12_gram239_run0Rows.map Grid.ofRows
private theorem box36647_12_gram239_run0_eq : (box36647_12_gram238_left.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195a465a165216595648254915461544251)) = box36647_12_gram239_run0 := by decide +kernel

private def box36647_12_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram239_run0.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195))).map Grid.toRows)
private def box36647_12_gram239_run8 : Option (Grid 11) := box36647_12_gram239_run8Rows.map Grid.ofRows
private theorem box36647_12_gram239_run8_eq : (box36647_12_gram239_run0.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195)) = box36647_12_gram239_run8 := by decide +kernel

private def box36647_12_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram239_run8.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042))).map Grid.toRows)
private def box36647_12_gram239_run16 : Option (Grid 11) := box36647_12_gram239_run16Rows.map Grid.ofRows
private theorem box36647_12_gram239_run16_eq : (box36647_12_gram239_run8.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042)) = box36647_12_gram239_run16 := by decide +kernel

private def box36647_12_gram239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram239_run16.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041))).map Grid.toRows)
private def box36647_12_gram239_run24 : Option (Grid 11) := box36647_12_gram239_run24Rows.map Grid.ofRows
private theorem box36647_12_gram239_run24_eq : (box36647_12_gram239_run16.bind (run row36647Orientation.signs 8 0x40a8408580738742a04270427492405185418041)) = box36647_12_gram239_run24 := by decide +kernel

private def box36647_12_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram239_run24.bind (run row36647Orientation.signs 2 0x40a84085))).map Grid.toRows)
private def box36647_12_gram239_run32 : Option (Grid 11) := box36647_12_gram239_run32Rows.map Grid.ofRows
private theorem box36647_12_gram239_run32_eq : (box36647_12_gram239_run24.bind (run row36647Orientation.signs 2 0x40a84085)) = box36647_12_gram239_run32 := by decide +kernel

private theorem box36647_12_gram239_run : box36647_12_gram238_left.bind (run row36647Orientation.signs 34 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195a465a165216595648254915461544251) = box36647_12_gram239_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195a465a165216595648254915461544251 box36647_12_gram239_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195 box36647_12_gram239_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042 box36647_12_gram239_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8408580738742a04270427492405185418041 box36647_12_gram239_run24_eq (box36647_12_gram239_run32_eq))))

def box36647_12_gram239 : Tree 11 := .close 34 0x40a8408580738742a04270427492405185418041502181a97496927672a52154a4525042a7917691a96176514051502142a67195a465a165216595648254915461544251
private theorem box36647_12_gram239_checked : box36647_12_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram238_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram239_run (by decide +kernel)

private def box36647_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram238_right.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195a465a165216595648254915461544251))).map Grid.toRows)
private def box36647_12_gram240_run0 : Option (Grid 11) := box36647_12_gram240_run0Rows.map Grid.ofRows
private theorem box36647_12_gram240_run0_eq : (box36647_12_gram238_right.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195a465a165216595648254915461544251)) = box36647_12_gram240_run0 := by decide +kernel

private def box36647_12_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram240_run0.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195))).map Grid.toRows)
private def box36647_12_gram240_run8 : Option (Grid 11) := box36647_12_gram240_run8Rows.map Grid.ofRows
private theorem box36647_12_gram240_run8_eq : (box36647_12_gram240_run0.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195)) = box36647_12_gram240_run8 := by decide +kernel

private def box36647_12_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram240_run8.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042))).map Grid.toRows)
private def box36647_12_gram240_run16 : Option (Grid 11) := box36647_12_gram240_run16Rows.map Grid.ofRows
private theorem box36647_12_gram240_run16_eq : (box36647_12_gram240_run8.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042)) = box36647_12_gram240_run16 := by decide +kernel

private def box36647_12_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram240_run16.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a9))).map Grid.toRows)
private def box36647_12_gram240_run24 : Option (Grid 11) := box36647_12_gram240_run24Rows.map Grid.ofRows
private theorem box36647_12_gram240_run24_eq : (box36647_12_gram240_run16.bind (run row36647Orientation.signs 8 0x742040a8a0847083807387427042804181a9)) = box36647_12_gram240_run24 := by decide +kernel

private def box36647_12_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram240_run24.bind (run row36647Orientation.signs 1 0x7420))).map Grid.toRows)
private def box36647_12_gram240_run32 : Option (Grid 11) := box36647_12_gram240_run32Rows.map Grid.ofRows
private theorem box36647_12_gram240_run32_eq : (box36647_12_gram240_run24.bind (run row36647Orientation.signs 1 0x7420)) = box36647_12_gram240_run32 := by decide +kernel

private theorem box36647_12_gram240_run : box36647_12_gram238_right.bind (run row36647Orientation.signs 33 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195a465a165216595648254915461544251) = box36647_12_gram240_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195a465a165216595648254915461544251 box36647_12_gram240_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195 box36647_12_gram240_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042 box36647_12_gram240_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x742040a8a0847083807387427042804181a9 box36647_12_gram240_run24_eq (box36647_12_gram240_run32_eq))))

def box36647_12_gram240 : Tree 11 := .close 33 0x742040a8a0847083807387427042804181a97492a04240517496927672a5a7655042a7917691a96176514051502142a67195a465a165216595648254915461544251
private theorem box36647_12_gram240_checked : box36647_12_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram238_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram240_run (by decide +kernel)

def box36647_12_gram238 : Tree 11 := .split 4 0x82a6a26595646152 4 5 (94175265809088) box36647_12_gram239 box36647_12_gram240
private theorem box36647_12_gram238_checked : box36647_12_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram236_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram238_run box36647_12_gram238_left_eq box36647_12_gram238_right_eq box36647_12_gram239_checked box36647_12_gram240_checked

def box36647_12_gram236 : Tree 11 := .split 14 0xa0525042502182542154425121a661949864915442a6a49686949564 5 6 (87961694398547) box36647_12_gram237 box36647_12_gram238
private theorem box36647_12_gram236_checked : box36647_12_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram235_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram236_run box36647_12_gram236_left_eq box36647_12_gram236_right_eq box36647_12_gram237_checked box36647_12_gram238_checked

private def box36647_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram235_right.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265654242512154425142a621a6a4656194))).map Grid.toRows)
private def box36647_12_gram241_run0 : Option (Grid 11) := box36647_12_gram241_run0Rows.map Grid.ofRows
private theorem box36647_12_gram241_run0_eq : (box36647_12_gram235_right.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265654242512154425142a621a6a4656194)) = box36647_12_gram241_run0 := by decide +kernel

private def box36647_12_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram241_run0.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265))).map Grid.toRows)
private def box36647_12_gram241_run8 : Option (Grid 11) := box36647_12_gram241_run8Rows.map Grid.ofRows
private theorem box36647_12_gram241_run8_eq : (box36647_12_gram241_run0.bind (run row36647Orientation.signs 8 0x5164615464526152654242a6a465a265)) = box36647_12_gram241_run8 := by decide +kernel

private theorem box36647_12_gram241_run : box36647_12_gram235_right.bind (run row36647Orientation.signs 16 0x5164615464526152654242a6a465a265654242512154425142a621a6a4656194) = box36647_12_gram241_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x5164615464526152654242a6a465a265654242512154425142a621a6a4656194 box36647_12_gram241_run0_eq (box36647_12_gram241_run8_eq)

def box36647_12_gram241 : Tree 11 := .close 16 0x5164615464526152654242a6a465a265654242512154425142a621a6a4656194
private theorem box36647_12_gram241_checked : box36647_12_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram235_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram241_run (by decide +kernel)

def box36647_12_gram235 : Tree 11 := .split 2 0x91549564 4 6 (-187378836967209) box36647_12_gram236 box36647_12_gram241
private theorem box36647_12_gram235_checked : box36647_12_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram227_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram235_run box36647_12_gram235_left_eq box36647_12_gram235_right_eq box36647_12_gram236_checked box36647_12_gram241_checked

def box36647_12_gram227 : Tree 11 := .split 1 0xa265 4 5 (87961694398547) box36647_12_gram228 box36647_12_gram235
theorem box36647_12_gram227_checked : box36647_12_gram227.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram205_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram227_run box36647_12_gram227_left_eq box36647_12_gram227_right_eq box36647_12_gram228_checked box36647_12_gram235_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

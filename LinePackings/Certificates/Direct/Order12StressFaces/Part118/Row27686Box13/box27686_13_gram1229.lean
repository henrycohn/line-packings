module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram1229_run : box27686_13_gram1228_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram1228_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram1228_left

private def box27686_13_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1228_left 0 0 1 7 (-53435403529511) false).map Grid.toRows)
private def box27686_13_gram1229_left : Option (Grid 12) := box27686_13_gram1229_leftRows.map Grid.ofRows
private theorem box27686_13_gram1229_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1228_left 0 0 1 7 (-53435403529511) false = box27686_13_gram1229_left := by decide +kernel

private def box27686_13_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1228_left 0 0 1 7 (-53435403529511) true).map Grid.toRows)
private def box27686_13_gram1229_right : Option (Grid 12) := box27686_13_gram1229_rightRows.map Grid.ofRows
private theorem box27686_13_gram1229_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1228_left 0 0 1 7 (-53435403529511) true = box27686_13_gram1229_right := by decide +kernel

private def box27686_13_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1229_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731))).map Grid.toRows)
private def box27686_13_gram1230_run0 : Option (Grid 12) := box27686_13_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1230_run0_eq : (box27686_13_gram1229_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731)) = box27686_13_gram1230_run0 := by decide +kernel

private theorem box27686_13_gram1230_run : box27686_13_gram1229_left.bind (run row27686Orientation.signs 11 0x82a1a281a27182718731213071a881a7827332718731) = box27686_13_gram1230_run0 :=
  box27686_13_gram1230_run0_eq

def box27686_13_gram1230 : Tree 12 := .close 11 0x82a1a281a27182718731213071a881a7827332718731
private theorem box27686_13_gram1230_checked : box27686_13_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1229_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1230_run (by decide +kernel)

private def box27686_13_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1229_right.bind (run row27686Orientation.signs 9 0x718370838073914387a143717183817387a1))).map Grid.toRows)
private def box27686_13_gram1231_run0 : Option (Grid 12) := box27686_13_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1231_run0_eq : (box27686_13_gram1229_right.bind (run row27686Orientation.signs 9 0x718370838073914387a143717183817387a1)) = box27686_13_gram1231_run0 := by decide +kernel

private theorem box27686_13_gram1231_run : box27686_13_gram1229_right.bind (run row27686Orientation.signs 9 0x718370838073914387a143717183817387a1) = box27686_13_gram1231_run0 :=
  box27686_13_gram1231_run0_eq

private def box27686_13_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1231_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram1231_left : Option (Grid 12) := box27686_13_gram1231_leftRows.map Grid.ofRows
private theorem box27686_13_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1231_run0 0 0 1 10 (43826215105809) false = box27686_13_gram1231_left := by decide +kernel

private def box27686_13_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1231_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram1231_right : Option (Grid 12) := box27686_13_gram1231_rightRows.map Grid.ofRows
private theorem box27686_13_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1231_run0 0 0 1 10 (43826215105809) true = box27686_13_gram1231_right := by decide +kernel

private def box27686_13_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1231_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b084b193b783b1839183718384738173807387a175a173817081408198719731873180318490b3a884a7a38771838173807387a173819871a471973187317031))).map Grid.toRows)
private def box27686_13_gram1232_run0 : Option (Grid 12) := box27686_13_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1232_run0_eq : (box27686_13_gram1231_left.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b084b193b783b1839183718384738173807387a175a173817081408198719731873180318490b3a884a7a38771838173807387a173819871a471973187317031)) = box27686_13_gram1232_run0 := by decide +kernel

private def box27686_13_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1232_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270))).map Grid.toRows)
private def box27686_13_gram1232_run32 : Option (Grid 12) := box27686_13_gram1232_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1232_run32_eq : (box27686_13_gram1232_run0.bind (run row27686Orientation.signs 32 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270)) = box27686_13_gram1232_run32 := by decide +kernel

private def box27686_13_gram1232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1232_run32.bind (run row27686Orientation.signs 9 0x32103287218782b6217387a1b2a1ba817381))).map Grid.toRows)
private def box27686_13_gram1232_run64 : Option (Grid 12) := box27686_13_gram1232_run64Rows.map Grid.ofRows
private theorem box27686_13_gram1232_run64_eq : (box27686_13_gram1232_run32.bind (run row27686Orientation.signs 9 0x32103287218782b6217387a1b2a1ba817381)) = box27686_13_gram1232_run64 := by decide +kernel

private theorem box27686_13_gram1232_run : box27686_13_gram1231_left.bind (run row27686Orientation.signs 73 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b084b193b783b1839183718384738173807387a175a173817081408198719731873180318490b3a884a7a38771838173807387a173819871a471973187317031) = box27686_13_gram1232_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b084b193b783b1839183718384738173807387a175a173817081408198719731873180318490b3a884a7a38771838173807387a173819871a471973187317031 box27686_13_gram1232_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270 box27686_13_gram1232_run32_eq (box27686_13_gram1232_run64_eq))

def box27686_13_gram1232 : Tree 12 := .close 73 0x32103287218782b6217387a1b2a1ba817381ba71a271b18032708640b0986497b19764a591837183b0838173217376536372607287a1b7817381708140815471765198319731873190318031849097803270b084b193b783b1839183718384738173807387a175a173817081408198719731873180318490b3a884a7a38771838173807387a173819871a471973187317031
private theorem box27686_13_gram1232_checked : box27686_13_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1231_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1232_run (by decide +kernel)

private def box27686_13_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1231_right.bind (run row27686Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27686_13_gram1233_run0 : Option (Grid 12) := box27686_13_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1233_run0_eq : (box27686_13_gram1231_right.bind (run row27686Orientation.signs 1 0xa387)) = box27686_13_gram1233_run0 := by decide +kernel

private theorem box27686_13_gram1233_run : box27686_13_gram1231_right.bind (run row27686Orientation.signs 1 0xa387) = box27686_13_gram1233_run0 :=
  box27686_13_gram1233_run0_eq

private def box27686_13_gram1233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1233_run0 0 0 3 7 (132183471692949) false).map Grid.toRows)
private def box27686_13_gram1233_left : Option (Grid 12) := box27686_13_gram1233_leftRows.map Grid.ofRows
private theorem box27686_13_gram1233_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1233_run0 0 0 3 7 (132183471692949) false = box27686_13_gram1233_left := by decide +kernel

private def box27686_13_gram1233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1233_run0 0 0 3 7 (132183471692949) true).map Grid.toRows)
private def box27686_13_gram1233_right : Option (Grid 12) := box27686_13_gram1233_rightRows.map Grid.ofRows
private theorem box27686_13_gram1233_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1233_run0 0 0 3 7 (132183471692949) true = box27686_13_gram1233_right := by decide +kernel

private def box27686_13_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1233_left.bind (run row27686Orientation.signs 22 0x40818490b1838473b398983190318031b7839183b0839273817387a19780327098308173a073807387a17031))).map Grid.toRows)
private def box27686_13_gram1234_run0 : Option (Grid 12) := box27686_13_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1234_run0_eq : (box27686_13_gram1233_left.bind (run row27686Orientation.signs 22 0x40818490b1838473b398983190318031b7839183b0839273817387a19780327098308173a073807387a17031)) = box27686_13_gram1234_run0 := by decide +kernel

private theorem box27686_13_gram1234_run : box27686_13_gram1233_left.bind (run row27686Orientation.signs 22 0x40818490b1838473b398983190318031b7839183b0839273817387a19780327098308173a073807387a17031) = box27686_13_gram1234_run0 :=
  box27686_13_gram1234_run0_eq

private def box27686_13_gram1234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1234_run0 0 0 1 7 (-33129548049225) false).map Grid.toRows)
private def box27686_13_gram1234_left : Option (Grid 12) := box27686_13_gram1234_leftRows.map Grid.ofRows
private theorem box27686_13_gram1234_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1234_run0 0 0 1 7 (-33129548049225) false = box27686_13_gram1234_left := by decide +kernel

private def box27686_13_gram1234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1234_run0 0 0 1 7 (-33129548049225) true).map Grid.toRows)
private def box27686_13_gram1234_right : Option (Grid 12) := box27686_13_gram1234_rightRows.map Grid.ofRows
private theorem box27686_13_gram1234_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1234_run0 0 0 1 7 (-33129548049225) true = box27686_13_gram1234_right := by decide +kernel

private def box27686_13_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1234_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_13_gram1235_run0 : Option (Grid 12) := box27686_13_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1235_run0_eq : (box27686_13_gram1234_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_13_gram1235_run0 := by decide +kernel

private theorem box27686_13_gram1235_run : box27686_13_gram1234_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_13_gram1235_run0 :=
  box27686_13_gram1235_run0_eq

def box27686_13_gram1235 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_13_gram1235_checked : box27686_13_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1234_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1235_run (by decide +kernel)

private def box27686_13_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1234_right.bind (run row27686Orientation.signs 29 0x84906472b7814081b19784734273b781439097806320b1972173807360724081857176513270a983847375a17081637143719731873170314390))).map Grid.toRows)
private def box27686_13_gram1236_run0 : Option (Grid 12) := box27686_13_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1236_run0_eq : (box27686_13_gram1234_right.bind (run row27686Orientation.signs 29 0x84906472b7814081b19784734273b781439097806320b1972173807360724081857176513270a983847375a17081637143719731873170314390)) = box27686_13_gram1236_run0 := by decide +kernel

private theorem box27686_13_gram1236_run : box27686_13_gram1234_right.bind (run row27686Orientation.signs 29 0x84906472b7814081b19784734273b781439097806320b1972173807360724081857176513270a983847375a17081637143719731873170314390) = box27686_13_gram1236_run0 :=
  box27686_13_gram1236_run0_eq

private def box27686_13_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1236_run0 0 0 1 10 (55436766490183) false).map Grid.toRows)
private def box27686_13_gram1236_left : Option (Grid 12) := box27686_13_gram1236_leftRows.map Grid.ofRows
private theorem box27686_13_gram1236_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1236_run0 0 0 1 10 (55436766490183) false = box27686_13_gram1236_left := by decide +kernel

private def box27686_13_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1236_run0 0 0 1 10 (55436766490183) true).map Grid.toRows)
private def box27686_13_gram1236_right : Option (Grid 12) := box27686_13_gram1236_rightRows.map Grid.ofRows
private theorem box27686_13_gram1236_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1236_run0 0 0 1 10 (55436766490183) true = box27686_13_gram1236_right := by decide +kernel

private def box27686_13_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1236_left.bind (run row27686Orientation.signs 32 0x813080b990b8b0629831803160a996b8b297a685a98391838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271))).map Grid.toRows)
private def box27686_13_gram1237_run0 : Option (Grid 12) := box27686_13_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1237_run0_eq : (box27686_13_gram1236_left.bind (run row27686Orientation.signs 32 0x813080b990b8b0629831803160a996b8b297a685a98391838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271)) = box27686_13_gram1237_run0 := by decide +kernel

private def box27686_13_gram1237_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1237_run0.bind (run row27686Orientation.signs 13 0x813080b990b8b0629831803160a996b8b297a685a98391838173))).map Grid.toRows)
private def box27686_13_gram1237_run32 : Option (Grid 12) := box27686_13_gram1237_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1237_run32_eq : (box27686_13_gram1237_run0.bind (run row27686Orientation.signs 13 0x813080b990b8b0629831803160a996b8b297a685a98391838173)) = box27686_13_gram1237_run32 := by decide +kernel

private theorem box27686_13_gram1237_run : box27686_13_gram1236_left.bind (run row27686Orientation.signs 45 0x813080b990b8b0629831803160a996b8b297a685a98391838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271) = box27686_13_gram1237_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x813080b990b8b0629831803160a996b8b297a685a98391838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271 box27686_13_gram1237_run0_eq (box27686_13_gram1237_run32_eq)

def box27686_13_gram1237 : Tree 12 := .close 45 0x813080b990b8b0629831803160a996b8b297a685a98391838173607287a185a192a1b781a381a0817081a97198319731803192a097808640b197a387a9839183817380737653645387a175a184a154a1a081a971a471a371a271
private theorem box27686_13_gram1237_checked : box27686_13_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1236_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1237_run (by decide +kernel)

private def box27686_13_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1236_right.bind (run row27686Orientation.signs 23 0x408192a084908640607287a184a1a08170814081a971645161a5a685a983817387a185a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_13_gram1238_run0 : Option (Grid 12) := box27686_13_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1238_run0_eq : (box27686_13_gram1236_right.bind (run row27686Orientation.signs 23 0x408192a084908640607287a184a1a08170814081a971645161a5a685a983817387a185a184a154a1a471a371a271)) = box27686_13_gram1238_run0 := by decide +kernel

private theorem box27686_13_gram1238_run : box27686_13_gram1236_right.bind (run row27686Orientation.signs 23 0x408192a084908640607287a184a1a08170814081a971645161a5a685a983817387a185a184a154a1a471a371a271) = box27686_13_gram1238_run0 :=
  box27686_13_gram1238_run0_eq

private def box27686_13_gram1238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1238_run0 0 0 3 7 (121359224895276) false).map Grid.toRows)
private def box27686_13_gram1238_left : Option (Grid 12) := box27686_13_gram1238_leftRows.map Grid.ofRows
private theorem box27686_13_gram1238_left_eq : splitChild? row27686Orientation.signs box27686_13_gram1238_run0 0 0 3 7 (121359224895276) false = box27686_13_gram1238_left := by decide +kernel

private def box27686_13_gram1238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram1238_run0 0 0 3 7 (121359224895276) true).map Grid.toRows)
private def box27686_13_gram1238_right : Option (Grid 12) := box27686_13_gram1238_rightRows.map Grid.ofRows
private theorem box27686_13_gram1238_right_eq : splitChild? row27686Orientation.signs box27686_13_gram1238_run0 0 0 3 7 (121359224895276) true = box27686_13_gram1238_right := by decide +kernel

private def box27686_13_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1238_left.bind (run row27686Orientation.signs 32 0x7632637176806180637032708640762086b960a996b861a5a685817380739672607287a185a184a1708140819831973192a084908640a98391838173a0738073a3717031))).map Grid.toRows)
private def box27686_13_gram1239_run0 : Option (Grid 12) := box27686_13_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1239_run0_eq : (box27686_13_gram1238_left.bind (run row27686Orientation.signs 32 0x7632637176806180637032708640762086b960a996b861a5a685817380739672607287a185a184a1708140819831973192a084908640a98391838173a0738073a3717031)) = box27686_13_gram1239_run0 := by decide +kernel

private def box27686_13_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1239_run0.bind (run row27686Orientation.signs 2 0x76326371))).map Grid.toRows)
private def box27686_13_gram1239_run32 : Option (Grid 12) := box27686_13_gram1239_run32Rows.map Grid.ofRows
private theorem box27686_13_gram1239_run32_eq : (box27686_13_gram1239_run0.bind (run row27686Orientation.signs 2 0x76326371)) = box27686_13_gram1239_run32 := by decide +kernel

private theorem box27686_13_gram1239_run : box27686_13_gram1238_left.bind (run row27686Orientation.signs 34 0x7632637176806180637032708640762086b960a996b861a5a685817380739672607287a185a184a1708140819831973192a084908640a98391838173a0738073a3717031) = box27686_13_gram1239_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7632637176806180637032708640762086b960a996b861a5a685817380739672607287a185a184a1708140819831973192a084908640a98391838173a0738073a3717031 box27686_13_gram1239_run0_eq (box27686_13_gram1239_run32_eq)

def box27686_13_gram1239 : Tree 12 := .close 34 0x7632637176806180637032708640762086b960a996b861a5a685817380739672607287a185a184a1708140819831973192a084908640a98391838173a0738073a3717031
private theorem box27686_13_gram1239_checked : box27686_13_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1238_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1239_run (by decide +kernel)

private def box27686_13_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1238_right.bind (run row27686Orientation.signs 21 0x70627081768086b960a996b8a685a9837183708385738173a07380739672a9719871a371973187317031))).map Grid.toRows)
private def box27686_13_gram1240_run0 : Option (Grid 12) := box27686_13_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1240_run0_eq : (box27686_13_gram1238_right.bind (run row27686Orientation.signs 21 0x70627081768086b960a996b8a685a9837183708385738173a07380739672a9719871a371973187317031)) = box27686_13_gram1240_run0 := by decide +kernel

private theorem box27686_13_gram1240_run : box27686_13_gram1238_right.bind (run row27686Orientation.signs 21 0x70627081768086b960a996b8a685a9837183708385738173a07380739672a9719871a371973187317031) = box27686_13_gram1240_run0 :=
  box27686_13_gram1240_run0_eq

def box27686_13_gram1240 : Tree 12 := .close 21 0x70627081768086b960a996b8a685a9837183708385738173a07380739672a9719871a371973187317031
private theorem box27686_13_gram1240_checked : box27686_13_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1238_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1240_run (by decide +kernel)

def box27686_13_gram1238 : Tree 12 := .split 23 0x408192a084908640607287a184a1a08170814081a971645161a5a685a983817387a185a184a154a1a471a371a271 3 7 (121359224895276) box27686_13_gram1239 box27686_13_gram1240
private theorem box27686_13_gram1238_checked : box27686_13_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1236_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1238_run box27686_13_gram1238_left_eq box27686_13_gram1238_right_eq box27686_13_gram1239_checked box27686_13_gram1240_checked

def box27686_13_gram1236 : Tree 12 := .split 29 0x84906472b7814081b19784734273b781439097806320b1972173807360724081857176513270a983847375a17081637143719731873170314390 1 10 (55436766490183) box27686_13_gram1237 box27686_13_gram1238
private theorem box27686_13_gram1236_checked : box27686_13_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1234_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1236_run box27686_13_gram1236_left_eq box27686_13_gram1236_right_eq box27686_13_gram1237_checked box27686_13_gram1238_checked

def box27686_13_gram1234 : Tree 12 := .split 22 0x40818490b1838473b398983190318031b7839183b0839273817387a19780327098308173a073807387a17031 1 7 (-33129548049225) box27686_13_gram1235 box27686_13_gram1236
private theorem box27686_13_gram1234_checked : box27686_13_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1233_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1234_run box27686_13_gram1234_left_eq box27686_13_gram1234_right_eq box27686_13_gram1235_checked box27686_13_gram1236_checked

private def box27686_13_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram1233_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_13_gram1241_run0 : Option (Grid 12) := box27686_13_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_13_gram1241_run0_eq : (box27686_13_gram1233_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_13_gram1241_run0 := by decide +kernel

private theorem box27686_13_gram1241_run : box27686_13_gram1233_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_13_gram1241_run0 :=
  box27686_13_gram1241_run0_eq

def box27686_13_gram1241 : Tree 12 := .close 1 0x8731
private theorem box27686_13_gram1241_checked : box27686_13_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1233_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram1241_run (by decide +kernel)

def box27686_13_gram1233 : Tree 12 := .split 1 0xa387 3 7 (132183471692949) box27686_13_gram1234 box27686_13_gram1241
private theorem box27686_13_gram1233_checked : box27686_13_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1231_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1233_run box27686_13_gram1233_left_eq box27686_13_gram1233_right_eq box27686_13_gram1234_checked box27686_13_gram1241_checked

def box27686_13_gram1231 : Tree 12 := .split 9 0x718370838073914387a143717183817387a1 1 10 (43826215105809) box27686_13_gram1232 box27686_13_gram1233
private theorem box27686_13_gram1231_checked : box27686_13_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1229_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1231_run box27686_13_gram1231_left_eq box27686_13_gram1231_right_eq box27686_13_gram1232_checked box27686_13_gram1233_checked

def box27686_13_gram1229 : Tree 12 := .split 0 0x0 1 7 (-53435403529511) box27686_13_gram1230 box27686_13_gram1231
theorem box27686_13_gram1229_checked : box27686_13_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram1228_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram1229_run box27686_13_gram1229_left_eq box27686_13_gram1229_right_eq box27686_13_gram1230_checked box27686_13_gram1231_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

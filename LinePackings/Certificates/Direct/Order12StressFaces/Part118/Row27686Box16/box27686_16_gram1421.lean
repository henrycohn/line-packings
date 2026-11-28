module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram1421_run : box27686_16_gram1420_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram1420_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram1420_left

private def box27686_16_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1420_left 0 0 1 7 (-53635186766376) false).map Grid.toRows)
private def box27686_16_gram1421_left : Option (Grid 12) := box27686_16_gram1421_leftRows.map Grid.ofRows
private theorem box27686_16_gram1421_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1420_left 0 0 1 7 (-53635186766376) false = box27686_16_gram1421_left := by decide +kernel

private def box27686_16_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1420_left 0 0 1 7 (-53635186766376) true).map Grid.toRows)
private def box27686_16_gram1421_right : Option (Grid 12) := box27686_16_gram1421_rightRows.map Grid.ofRows
private theorem box27686_16_gram1421_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1420_left 0 0 1 7 (-53635186766376) true = box27686_16_gram1421_right := by decide +kernel

private def box27686_16_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1421_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_16_gram1422_run0 : Option (Grid 12) := box27686_16_gram1422_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1422_run0_eq : (box27686_16_gram1421_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_16_gram1422_run0 := by decide +kernel

private theorem box27686_16_gram1422_run : box27686_16_gram1421_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_16_gram1422_run0 :=
  box27686_16_gram1422_run0_eq

def box27686_16_gram1422 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_16_gram1422_checked : box27686_16_gram1422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1421_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1422_run (by decide +kernel)

private def box27686_16_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1421_right.bind (run row27686Orientation.signs 3 0xa387718387a1))).map Grid.toRows)
private def box27686_16_gram1423_run0 : Option (Grid 12) := box27686_16_gram1423_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1423_run0_eq : (box27686_16_gram1421_right.bind (run row27686Orientation.signs 3 0xa387718387a1)) = box27686_16_gram1423_run0 := by decide +kernel

private theorem box27686_16_gram1423_run : box27686_16_gram1421_right.bind (run row27686Orientation.signs 3 0xa387718387a1) = box27686_16_gram1423_run0 :=
  box27686_16_gram1423_run0_eq

private def box27686_16_gram1423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1423_run0 0 0 3 7 (134769010132656) false).map Grid.toRows)
private def box27686_16_gram1423_left : Option (Grid 12) := box27686_16_gram1423_leftRows.map Grid.ofRows
private theorem box27686_16_gram1423_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1423_run0 0 0 3 7 (134769010132656) false = box27686_16_gram1423_left := by decide +kernel

private def box27686_16_gram1423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1423_run0 0 0 3 7 (134769010132656) true).map Grid.toRows)
private def box27686_16_gram1423_right : Option (Grid 12) := box27686_16_gram1423_rightRows.map Grid.ofRows
private theorem box27686_16_gram1423_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1423_run0 0 0 3 7 (134769010132656) true = box27686_16_gram1423_right := by decide +kernel

private def box27686_16_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1423_left.bind (run row27686Orientation.signs 26 0xb183b3989283b0839831803191838173217387a132709830b3a8a387a287b783708382738173a0738073914387a1437187317031))).map Grid.toRows)
private def box27686_16_gram1424_run0 : Option (Grid 12) := box27686_16_gram1424_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1424_run0_eq : (box27686_16_gram1423_left.bind (run row27686Orientation.signs 26 0xb183b3989283b0839831803191838173217387a132709830b3a8a387a287b783708382738173a0738073914387a1437187317031)) = box27686_16_gram1424_run0 := by decide +kernel

private theorem box27686_16_gram1424_run : box27686_16_gram1423_left.bind (run row27686Orientation.signs 26 0xb183b3989283b0839831803191838173217387a132709830b3a8a387a287b783708382738173a0738073914387a1437187317031) = box27686_16_gram1424_run0 :=
  box27686_16_gram1424_run0_eq

private def box27686_16_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1424_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram1424_left : Option (Grid 12) := box27686_16_gram1424_leftRows.map Grid.ofRows
private theorem box27686_16_gram1424_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1424_run0 0 0 1 10 (45318166141760) false = box27686_16_gram1424_left := by decide +kernel

private def box27686_16_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1424_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram1424_right : Option (Grid 12) := box27686_16_gram1424_rightRows.map Grid.ofRows
private theorem box27686_16_gram1424_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1424_run0 0 0 1 10 (45318166141760) true = box27686_16_gram1424_right := by decide +kernel

private def box27686_16_gram1425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1424_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a271983121a0b180b0a9b098b197a08791837183817387a1a981b7817381a0817081a27198319731873190318031b193a983978391837183817387a1))).map Grid.toRows)
private def box27686_16_gram1425_run0 : Option (Grid 12) := box27686_16_gram1425_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1425_run0_eq : (box27686_16_gram1424_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a271983121a0b180b0a9b098b197a08791837183817387a1a981b7817381a0817081a27198319731873190318031b193a983978391837183817387a1)) = box27686_16_gram1425_run0 := by decide +kernel

private def box27686_16_gram1425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1425_run0.bind (run row27686Orientation.signs 5 0x90b8b072b2a1ba81b781))).map Grid.toRows)
private def box27686_16_gram1425_run32 : Option (Grid 12) := box27686_16_gram1425_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1425_run32_eq : (box27686_16_gram1425_run0.bind (run row27686Orientation.signs 5 0x90b8b072b2a1ba81b781)) = box27686_16_gram1425_run32 := by decide +kernel

private theorem box27686_16_gram1425_run : box27686_16_gram1424_left.bind (run row27686Orientation.signs 37 0x90b8b072b2a1ba81b7817081ba71a271983121a0b180b0a9b098b197a08791837183817387a1a981b7817381a0817081a27198319731873190318031b193a983978391837183817387a1) = box27686_16_gram1425_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x90b8b072b2a1ba81b7817081ba71a271983121a0b180b0a9b098b197a08791837183817387a1a981b7817381a0817081a27198319731873190318031b193a983978391837183817387a1 box27686_16_gram1425_run0_eq (box27686_16_gram1425_run32_eq)

def box27686_16_gram1425 : Tree 12 := .close 37 0x90b8b072b2a1ba81b7817081ba71a271983121a0b180b0a9b098b197a08791837183817387a1a981b7817381a0817081a27198319731873190318031b193a983978391837183817387a1
private theorem box27686_16_gram1425_checked : box27686_16_gram1425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1424_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1425_run (by decide +kernel)

private def box27686_16_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1424_right.bind (run row27686Orientation.signs 11 0x40818490b183b39898319031918371838473817387a1))).map Grid.toRows)
private def box27686_16_gram1426_run0 : Option (Grid 12) := box27686_16_gram1426_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1426_run0_eq : (box27686_16_gram1424_right.bind (run row27686Orientation.signs 11 0x40818490b183b39898319031918371838473817387a1)) = box27686_16_gram1426_run0 := by decide +kernel

private theorem box27686_16_gram1426_run : box27686_16_gram1424_right.bind (run row27686Orientation.signs 11 0x40818490b183b39898319031918371838473817387a1) = box27686_16_gram1426_run0 :=
  box27686_16_gram1426_run0_eq

private def box27686_16_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1426_run0 0 0 1 7 (-34219382877357) false).map Grid.toRows)
private def box27686_16_gram1426_left : Option (Grid 12) := box27686_16_gram1426_leftRows.map Grid.ofRows
private theorem box27686_16_gram1426_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1426_run0 0 0 1 7 (-34219382877357) false = box27686_16_gram1426_left := by decide +kernel

private def box27686_16_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1426_run0 0 0 1 7 (-34219382877357) true).map Grid.toRows)
private def box27686_16_gram1426_right : Option (Grid 12) := box27686_16_gram1426_rightRows.map Grid.ofRows
private theorem box27686_16_gram1426_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1426_run0 0 0 1 7 (-34219382877357) true = box27686_16_gram1426_right := by decide +kernel

private def box27686_16_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1426_left.bind (run row27686Orientation.signs 11 0x8410409884a7a487807387a184a1a471873170318490))).map Grid.toRows)
private def box27686_16_gram1427_run0 : Option (Grid 12) := box27686_16_gram1427_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1427_run0_eq : (box27686_16_gram1426_left.bind (run row27686Orientation.signs 11 0x8410409884a7a487807387a184a1a471873170318490)) = box27686_16_gram1427_run0 := by decide +kernel

private theorem box27686_16_gram1427_run : box27686_16_gram1426_left.bind (run row27686Orientation.signs 11 0x8410409884a7a487807387a184a1a471873170318490) = box27686_16_gram1427_run0 :=
  box27686_16_gram1427_run0_eq

def box27686_16_gram1427 : Tree 12 := .close 11 0x8410409884a7a487807387a184a1a471873170318490
private theorem box27686_16_gram1427_checked : box27686_16_gram1427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1426_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1427_run (by decide +kernel)

private def box27686_16_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1426_right.bind (run row27686Orientation.signs 22 0xb781a081a27164514390b1972173b781408154713270b19797838473607275a1b78170819731873170314390))).map Grid.toRows)
private def box27686_16_gram1428_run0 : Option (Grid 12) := box27686_16_gram1428_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1428_run0_eq : (box27686_16_gram1426_right.bind (run row27686Orientation.signs 22 0xb781a081a27164514390b1972173b781408154713270b19797838473607275a1b78170819731873170314390)) = box27686_16_gram1428_run0 := by decide +kernel

private theorem box27686_16_gram1428_run : box27686_16_gram1426_right.bind (run row27686Orientation.signs 22 0xb781a081a27164514390b1972173b781408154713270b19797838473607275a1b78170819731873170314390) = box27686_16_gram1428_run0 :=
  box27686_16_gram1428_run0_eq

private def box27686_16_gram1428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1428_run0 0 0 3 7 (123098696633462) false).map Grid.toRows)
private def box27686_16_gram1428_left : Option (Grid 12) := box27686_16_gram1428_leftRows.map Grid.ofRows
private theorem box27686_16_gram1428_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1428_run0 0 0 3 7 (123098696633462) false = box27686_16_gram1428_left := by decide +kernel

private def box27686_16_gram1428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1428_run0 0 0 3 7 (123098696633462) true).map Grid.toRows)
private def box27686_16_gram1428_right : Option (Grid 12) := box27686_16_gram1428_rightRows.map Grid.ofRows
private theorem box27686_16_gram1428_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1428_run0 0 0 3 7 (123098696633462) true = box27686_16_gram1428_right := by decide +kernel

private def box27686_16_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1428_left.bind (run row27686Orientation.signs 32 0x98b08073b072b781b28170819831b19782b69783918382738173217387a1b78198319731b18032708640b098b297b1979783918384738173807364726072b06287a1b78170814081983197319231903192a08490b197a983978391838473427381732173a0738073a37170313270))).map Grid.toRows)
private def box27686_16_gram1429_run0 : Option (Grid 12) := box27686_16_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1429_run0_eq : (box27686_16_gram1428_left.bind (run row27686Orientation.signs 32 0x98b08073b072b781b28170819831b19782b69783918382738173217387a1b78198319731b18032708640b098b297b1979783918384738173807364726072b06287a1b78170814081983197319231903192a08490b197a983978391838473427381732173a0738073a37170313270)) = box27686_16_gram1429_run0 := by decide +kernel

private def box27686_16_gram1429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1429_run0.bind (run row27686Orientation.signs 23 0x98b08073b072b781b28170819831b19782b69783918382738173217387a1b78198319731b18032708640b098b297))).map Grid.toRows)
private def box27686_16_gram1429_run32 : Option (Grid 12) := box27686_16_gram1429_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1429_run32_eq : (box27686_16_gram1429_run0.bind (run row27686Orientation.signs 23 0x98b08073b072b781b28170819831b19782b69783918382738173217387a1b78198319731b18032708640b098b297)) = box27686_16_gram1429_run32 := by decide +kernel

private theorem box27686_16_gram1429_run : box27686_16_gram1428_left.bind (run row27686Orientation.signs 55 0x98b08073b072b781b28170819831b19782b69783918382738173217387a1b78198319731b18032708640b098b297b1979783918384738173807364726072b06287a1b78170814081983197319231903192a08490b197a983978391838473427381732173a0738073a37170313270) = box27686_16_gram1429_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x98b08073b072b781b28170819831b19782b69783918382738173217387a1b78198319731b18032708640b098b297b1979783918384738173807364726072b06287a1b78170814081983197319231903192a08490b197a983978391838473427381732173a0738073a37170313270 box27686_16_gram1429_run0_eq (box27686_16_gram1429_run32_eq)

def box27686_16_gram1429 : Tree 12 := .close 55 0x98b08073b072b781b28170819831b19782b69783918382738173217387a1b78198319731b18032708640b098b297b1979783918384738173807364726072b06287a1b78170814081983197319231903192a08490b197a983978391838473427381732173a0738073a37170313270
private theorem box27686_16_gram1429_checked : box27686_16_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1428_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1429_run (by decide +kernel)

private def box27686_16_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1428_right.bind (run row27686Orientation.signs 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031))).map Grid.toRows)
private def box27686_16_gram1430_run0 : Option (Grid 12) := box27686_16_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1430_run0_eq : (box27686_16_gram1428_right.bind (run row27686Orientation.signs 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031)) = box27686_16_gram1430_run0 := by decide +kernel

private theorem box27686_16_gram1430_run : box27686_16_gram1428_right.bind (run row27686Orientation.signs 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031) = box27686_16_gram1430_run0 :=
  box27686_16_gram1430_run0_eq

def box27686_16_gram1430 : Tree 12 := .close 28 0x70b2b792b072b781b281b0817081803192a021a0a980b09882a7b197a0879783918371838273817380739043b78198714371973187317031
private theorem box27686_16_gram1430_checked : box27686_16_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1428_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1430_run (by decide +kernel)

def box27686_16_gram1428 : Tree 12 := .split 22 0xb781a081a27164514390b1972173b781408154713270b19797838473607275a1b78170819731873170314390 3 7 (123098696633462) box27686_16_gram1429 box27686_16_gram1430
private theorem box27686_16_gram1428_checked : box27686_16_gram1428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1426_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1428_run box27686_16_gram1428_left_eq box27686_16_gram1428_right_eq box27686_16_gram1429_checked box27686_16_gram1430_checked

def box27686_16_gram1426 : Tree 12 := .split 11 0x40818490b183b39898319031918371838473817387a1 1 7 (-34219382877357) box27686_16_gram1427 box27686_16_gram1428
private theorem box27686_16_gram1426_checked : box27686_16_gram1426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1424_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1426_run box27686_16_gram1426_left_eq box27686_16_gram1426_right_eq box27686_16_gram1427_checked box27686_16_gram1428_checked

def box27686_16_gram1424 : Tree 12 := .split 26 0xb183b3989283b0839831803191838173217387a132709830b3a8a387a287b783708382738173a0738073914387a1437187317031 1 10 (45318166141760) box27686_16_gram1425 box27686_16_gram1426
private theorem box27686_16_gram1424_checked : box27686_16_gram1424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1423_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1424_run box27686_16_gram1424_left_eq box27686_16_gram1424_right_eq box27686_16_gram1425_checked box27686_16_gram1426_checked

private def box27686_16_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1423_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_16_gram1431_run0 : Option (Grid 12) := box27686_16_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1431_run0_eq : (box27686_16_gram1423_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_16_gram1431_run0 := by decide +kernel

private theorem box27686_16_gram1431_run : box27686_16_gram1423_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_16_gram1431_run0 :=
  box27686_16_gram1431_run0_eq

def box27686_16_gram1431 : Tree 12 := .close 1 0x8731
private theorem box27686_16_gram1431_checked : box27686_16_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1423_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1431_run (by decide +kernel)

def box27686_16_gram1423 : Tree 12 := .split 3 0xa387718387a1 3 7 (134769010132656) box27686_16_gram1424 box27686_16_gram1431
private theorem box27686_16_gram1423_checked : box27686_16_gram1423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1421_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1423_run box27686_16_gram1423_left_eq box27686_16_gram1423_right_eq box27686_16_gram1424_checked box27686_16_gram1431_checked

def box27686_16_gram1421 : Tree 12 := .split 0 0x0 1 7 (-53635186766376) box27686_16_gram1422 box27686_16_gram1423
theorem box27686_16_gram1421_checked : box27686_16_gram1421.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1420_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1421_run box27686_16_gram1421_left_eq box27686_16_gram1421_right_eq box27686_16_gram1422_checked box27686_16_gram1423_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

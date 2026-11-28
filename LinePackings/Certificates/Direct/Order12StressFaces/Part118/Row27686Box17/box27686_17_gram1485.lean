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
private theorem box27686_17_gram1485_run : box27686_17_gram1484_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram1484_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram1484_left

private def box27686_17_gram1485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1484_left 0 0 1 7 (-53697133223456) false).map Grid.toRows)
private def box27686_17_gram1485_left : Option (Grid 12) := box27686_17_gram1485_leftRows.map Grid.ofRows
private theorem box27686_17_gram1485_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1484_left 0 0 1 7 (-53697133223456) false = box27686_17_gram1485_left := by decide +kernel

private def box27686_17_gram1485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1484_left 0 0 1 7 (-53697133223456) true).map Grid.toRows)
private def box27686_17_gram1485_right : Option (Grid 12) := box27686_17_gram1485_rightRows.map Grid.ofRows
private theorem box27686_17_gram1485_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1484_left 0 0 1 7 (-53697133223456) true = box27686_17_gram1485_right := by decide +kernel

private def box27686_17_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1485_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_17_gram1486_run0 : Option (Grid 12) := box27686_17_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1486_run0_eq : (box27686_17_gram1485_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_17_gram1486_run0 := by decide +kernel

private theorem box27686_17_gram1486_run : box27686_17_gram1485_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_17_gram1486_run0 :=
  box27686_17_gram1486_run0_eq

def box27686_17_gram1486 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_17_gram1486_checked : box27686_17_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1485_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1486_run (by decide +kernel)

private def box27686_17_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1485_right.bind (run row27686Orientation.signs 3 0xa387718387a1))).map Grid.toRows)
private def box27686_17_gram1487_run0 : Option (Grid 12) := box27686_17_gram1487_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1487_run0_eq : (box27686_17_gram1485_right.bind (run row27686Orientation.signs 3 0xa387718387a1)) = box27686_17_gram1487_run0 := by decide +kernel

private theorem box27686_17_gram1487_run : box27686_17_gram1485_right.bind (run row27686Orientation.signs 3 0xa387718387a1) = box27686_17_gram1487_run0 :=
  box27686_17_gram1487_run0_eq

private def box27686_17_gram1487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1487_run0 0 0 3 7 (135147099708542) false).map Grid.toRows)
private def box27686_17_gram1487_left : Option (Grid 12) := box27686_17_gram1487_leftRows.map Grid.ofRows
private theorem box27686_17_gram1487_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1487_run0 0 0 3 7 (135147099708542) false = box27686_17_gram1487_left := by decide +kernel

private def box27686_17_gram1487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1487_run0 0 0 3 7 (135147099708542) true).map Grid.toRows)
private def box27686_17_gram1487_right : Option (Grid 12) := box27686_17_gram1487_rightRows.map Grid.ofRows
private theorem box27686_17_gram1487_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1487_run0 0 0 3 7 (135147099708542) true = box27686_17_gram1487_right := by decide +kernel

private def box27686_17_gram1488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1487_left.bind (run row27686Orientation.signs 24 0xb183b398b7839283b083983180319183817387a198302130b3a8a387a28782738173a0738073914387a1437187317031))).map Grid.toRows)
private def box27686_17_gram1488_run0 : Option (Grid 12) := box27686_17_gram1488_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1488_run0_eq : (box27686_17_gram1487_left.bind (run row27686Orientation.signs 24 0xb183b398b7839283b083983180319183817387a198302130b3a8a387a28782738173a0738073914387a1437187317031)) = box27686_17_gram1488_run0 := by decide +kernel

private theorem box27686_17_gram1488_run : box27686_17_gram1487_left.bind (run row27686Orientation.signs 24 0xb183b398b7839283b083983180319183817387a198302130b3a8a387a28782738173a0738073914387a1437187317031) = box27686_17_gram1488_run0 :=
  box27686_17_gram1488_run0_eq

private def box27686_17_gram1488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1488_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram1488_left : Option (Grid 12) := box27686_17_gram1488_leftRows.map Grid.ofRows
private theorem box27686_17_gram1488_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1488_run0 0 0 1 10 (45816331701842) false = box27686_17_gram1488_left := by decide +kernel

private def box27686_17_gram1488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1488_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram1488_right : Option (Grid 12) := box27686_17_gram1488_rightRows.map Grid.ofRows
private theorem box27686_17_gram1488_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1488_run0 0 0 1 10 (45816331701842) true = box27686_17_gram1488_right := by decide +kernel

private def box27686_17_gram1489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1488_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b180b098b197a08791837183817387a1b7817381a0817081a2719831973187318031b197978391837183817387a1))).map Grid.toRows)
private def box27686_17_gram1489_run0 : Option (Grid 12) := box27686_17_gram1489_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1489_run0_eq : (box27686_17_gram1488_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b180b098b197a08791837183817387a1b7817381a0817081a2719831973187318031b197978391837183817387a1)) = box27686_17_gram1489_run0 := by decide +kernel

private def box27686_17_gram1489_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1489_run0.bind (run row27686Orientation.signs 2 0x90b8b072))).map Grid.toRows)
private def box27686_17_gram1489_run32 : Option (Grid 12) := box27686_17_gram1489_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1489_run32_eq : (box27686_17_gram1489_run0.bind (run row27686Orientation.signs 2 0x90b8b072)) = box27686_17_gram1489_run32 := by decide +kernel

private theorem box27686_17_gram1489_run : box27686_17_gram1488_left.bind (run row27686Orientation.signs 34 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b180b098b197a08791837183817387a1b7817381a0817081a2719831973187318031b197978391837183817387a1) = box27686_17_gram1489_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b180b098b197a08791837183817387a1b7817381a0817081a2719831973187318031b197978391837183817387a1 box27686_17_gram1489_run0_eq (box27686_17_gram1489_run32_eq)

def box27686_17_gram1489 : Tree 12 := .close 34 0x90b8b072b2a1ba81b7817081ba71a2719831803121a0b180b098b197a08791837183817387a1b7817381a0817081a2719831973187318031b197978391837183817387a1
private theorem box27686_17_gram1489_checked : box27686_17_gram1489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1488_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1489_run (by decide +kernel)

private def box27686_17_gram1490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1488_right.bind (run row27686Orientation.signs 15 0x40818473439040818490b183b39887a198319031803191838473817387a1))).map Grid.toRows)
private def box27686_17_gram1490_run0 : Option (Grid 12) := box27686_17_gram1490_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1490_run0_eq : (box27686_17_gram1488_right.bind (run row27686Orientation.signs 15 0x40818473439040818490b183b39887a198319031803191838473817387a1)) = box27686_17_gram1490_run0 := by decide +kernel

private theorem box27686_17_gram1490_run : box27686_17_gram1488_right.bind (run row27686Orientation.signs 15 0x40818473439040818490b183b39887a198319031803191838473817387a1) = box27686_17_gram1490_run0 :=
  box27686_17_gram1490_run0_eq

private def box27686_17_gram1490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1490_run0 0 0 1 7 (-34577102685765) false).map Grid.toRows)
private def box27686_17_gram1490_left : Option (Grid 12) := box27686_17_gram1490_leftRows.map Grid.ofRows
private theorem box27686_17_gram1490_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1490_run0 0 0 1 7 (-34577102685765) false = box27686_17_gram1490_left := by decide +kernel

private def box27686_17_gram1490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1490_run0 0 0 1 7 (-34577102685765) true).map Grid.toRows)
private def box27686_17_gram1490_right : Option (Grid 12) := box27686_17_gram1490_rightRows.map Grid.ofRows
private theorem box27686_17_gram1490_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1490_run0 0 0 1 7 (-34577102685765) true = box27686_17_gram1490_right := by decide +kernel

private def box27686_17_gram1491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1490_left.bind (run row27686Orientation.signs 9 0x87a1873181747183817387a184a1a4718490))).map Grid.toRows)
private def box27686_17_gram1491_run0 : Option (Grid 12) := box27686_17_gram1491_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1491_run0_eq : (box27686_17_gram1490_left.bind (run row27686Orientation.signs 9 0x87a1873181747183817387a184a1a4718490)) = box27686_17_gram1491_run0 := by decide +kernel

private theorem box27686_17_gram1491_run : box27686_17_gram1490_left.bind (run row27686Orientation.signs 9 0x87a1873181747183817387a184a1a4718490) = box27686_17_gram1491_run0 :=
  box27686_17_gram1491_run0_eq

def box27686_17_gram1491 : Tree 12 := .close 9 0x87a1873181747183817387a184a1a4718490
private theorem box27686_17_gram1491_checked : box27686_17_gram1491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1490_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1491_run (by decide +kernel)

private def box27686_17_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1490_right.bind (run row27686Orientation.signs 17 0xb781a081a2716451b1972173b781547197803270b19775a1b7817081973187317031))).map Grid.toRows)
private def box27686_17_gram1492_run0 : Option (Grid 12) := box27686_17_gram1492_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1492_run0_eq : (box27686_17_gram1490_right.bind (run row27686Orientation.signs 17 0xb781a081a2716451b1972173b781547197803270b19775a1b7817081973187317031)) = box27686_17_gram1492_run0 := by decide +kernel

private theorem box27686_17_gram1492_run : box27686_17_gram1490_right.bind (run row27686Orientation.signs 17 0xb781a081a2716451b1972173b781547197803270b19775a1b7817081973187317031) = box27686_17_gram1492_run0 :=
  box27686_17_gram1492_run0_eq

private def box27686_17_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1492_run0 0 0 3 7 (123437175832160) false).map Grid.toRows)
private def box27686_17_gram1492_left : Option (Grid 12) := box27686_17_gram1492_leftRows.map Grid.ofRows
private theorem box27686_17_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1492_run0 0 0 3 7 (123437175832160) false = box27686_17_gram1492_left := by decide +kernel

private def box27686_17_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1492_run0 0 0 3 7 (123437175832160) true).map Grid.toRows)
private def box27686_17_gram1492_right : Option (Grid 12) := box27686_17_gram1492_rightRows.map Grid.ofRows
private theorem box27686_17_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1492_run0 0 0 3 7 (123437175832160) true = box27686_17_gram1492_right := by decide +kernel

private def box27686_17_gram1493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1492_left.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b281827198312180b19782b6b781b281b1808640b098b297b19797839183847382738173217380736472607287a1b781708140818271983197319231903192a03270b197a983978391838473427381732173a073a37170313270))).map Grid.toRows)
private def box27686_17_gram1493_run0 : Option (Grid 12) := box27686_17_gram1493_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1493_run0_eq : (box27686_17_gram1492_left.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b281827198312180b19782b6b781b281b1808640b098b297b19797839183847382738173217380736472607287a1b781708140818271983197319231903192a03270b197a983978391838473427381732173a073a37170313270)) = box27686_17_gram1493_run0 := by decide +kernel

private def box27686_17_gram1493_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1493_run0.bind (run row27686Orientation.signs 17 0x80b990b8b072b781b281827198312180b19782b6b781b281b1808640b098b297b197))).map Grid.toRows)
private def box27686_17_gram1493_run32 : Option (Grid 12) := box27686_17_gram1493_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1493_run32_eq : (box27686_17_gram1493_run0.bind (run row27686Orientation.signs 17 0x80b990b8b072b781b281827198312180b19782b6b781b281b1808640b098b297b197)) = box27686_17_gram1493_run32 := by decide +kernel

private theorem box27686_17_gram1493_run : box27686_17_gram1492_left.bind (run row27686Orientation.signs 49 0x80b990b8b072b781b281827198312180b19782b6b781b281b1808640b098b297b19797839183847382738173217380736472607287a1b781708140818271983197319231903192a03270b197a983978391838473427381732173a073a37170313270) = box27686_17_gram1493_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x80b990b8b072b781b281827198312180b19782b6b781b281b1808640b098b297b19797839183847382738173217380736472607287a1b781708140818271983197319231903192a03270b197a983978391838473427381732173a073a37170313270 box27686_17_gram1493_run0_eq (box27686_17_gram1493_run32_eq)

def box27686_17_gram1493 : Tree 12 := .close 49 0x80b990b8b072b781b281827198312180b19782b6b781b281b1808640b098b297b19797839183847382738173217380736472607287a1b781708140818271983197319231903192a03270b197a983978391838473427381732173a073a37170313270
private theorem box27686_17_gram1493_checked : box27686_17_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1492_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1493_run (by decide +kernel)

private def box27686_17_gram1494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1492_right.bind (run row27686Orientation.signs 27 0xb072b781b281b0817081827187318031703121808270b09882a7b1979783918371837083817380739043b78198714371973187317031))).map Grid.toRows)
private def box27686_17_gram1494_run0 : Option (Grid 12) := box27686_17_gram1494_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1494_run0_eq : (box27686_17_gram1492_right.bind (run row27686Orientation.signs 27 0xb072b781b281b0817081827187318031703121808270b09882a7b1979783918371837083817380739043b78198714371973187317031)) = box27686_17_gram1494_run0 := by decide +kernel

private theorem box27686_17_gram1494_run : box27686_17_gram1492_right.bind (run row27686Orientation.signs 27 0xb072b781b281b0817081827187318031703121808270b09882a7b1979783918371837083817380739043b78198714371973187317031) = box27686_17_gram1494_run0 :=
  box27686_17_gram1494_run0_eq

def box27686_17_gram1494 : Tree 12 := .close 27 0xb072b781b281b0817081827187318031703121808270b09882a7b1979783918371837083817380739043b78198714371973187317031
private theorem box27686_17_gram1494_checked : box27686_17_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1492_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1494_run (by decide +kernel)

def box27686_17_gram1492 : Tree 12 := .split 17 0xb781a081a2716451b1972173b781547197803270b19775a1b7817081973187317031 3 7 (123437175832160) box27686_17_gram1493 box27686_17_gram1494
private theorem box27686_17_gram1492_checked : box27686_17_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1490_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1492_run box27686_17_gram1492_left_eq box27686_17_gram1492_right_eq box27686_17_gram1493_checked box27686_17_gram1494_checked

def box27686_17_gram1490 : Tree 12 := .split 15 0x40818473439040818490b183b39887a198319031803191838473817387a1 1 7 (-34577102685765) box27686_17_gram1491 box27686_17_gram1492
private theorem box27686_17_gram1490_checked : box27686_17_gram1490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1488_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1490_run box27686_17_gram1490_left_eq box27686_17_gram1490_right_eq box27686_17_gram1491_checked box27686_17_gram1492_checked

def box27686_17_gram1488 : Tree 12 := .split 24 0xb183b398b7839283b083983180319183817387a198302130b3a8a387a28782738173a0738073914387a1437187317031 1 10 (45816331701842) box27686_17_gram1489 box27686_17_gram1490
private theorem box27686_17_gram1488_checked : box27686_17_gram1488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1487_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1488_run box27686_17_gram1488_left_eq box27686_17_gram1488_right_eq box27686_17_gram1489_checked box27686_17_gram1490_checked

private def box27686_17_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1487_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_17_gram1495_run0 : Option (Grid 12) := box27686_17_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1495_run0_eq : (box27686_17_gram1487_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_17_gram1495_run0 := by decide +kernel

private theorem box27686_17_gram1495_run : box27686_17_gram1487_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_17_gram1495_run0 :=
  box27686_17_gram1495_run0_eq

def box27686_17_gram1495 : Tree 12 := .close 1 0x8731
private theorem box27686_17_gram1495_checked : box27686_17_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1487_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1495_run (by decide +kernel)

def box27686_17_gram1487 : Tree 12 := .split 3 0xa387718387a1 3 7 (135147099708542) box27686_17_gram1488 box27686_17_gram1495
private theorem box27686_17_gram1487_checked : box27686_17_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1485_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1487_run box27686_17_gram1487_left_eq box27686_17_gram1487_right_eq box27686_17_gram1488_checked box27686_17_gram1495_checked

def box27686_17_gram1485 : Tree 12 := .split 0 0x0 1 7 (-53697133223456) box27686_17_gram1486 box27686_17_gram1487
theorem box27686_17_gram1485_checked : box27686_17_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1484_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1485_run box27686_17_gram1485_left_eq box27686_17_gram1485_right_eq box27686_17_gram1486_checked box27686_17_gram1487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

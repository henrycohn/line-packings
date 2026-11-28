module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box15.Bounds

/-! # Gram checks for row 27758 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27758_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram13_left.bind (run row27758Orientation.signs 5 0x53414381819343919541))).map Grid.toRows)
private def box27758_15_gram14_run0 : Option (Grid 12) := box27758_15_gram14_run0Rows.map Grid.ofRows
private theorem box27758_15_gram14_run0_eq : (box27758_15_gram13_left.bind (run row27758Orientation.signs 5 0x53414381819343919541)) = box27758_15_gram14_run0 := by decide +kernel

private theorem box27758_15_gram14_run : box27758_15_gram13_left.bind (run row27758Orientation.signs 5 0x53414381819343919541) = box27758_15_gram14_run0 :=
  box27758_15_gram14_run0_eq

private def box27758_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram14_run0 0 0 4 6 (-143719492372235) false).map Grid.toRows)
private def box27758_15_gram14_left : Option (Grid 12) := box27758_15_gram14_leftRows.map Grid.ofRows
private theorem box27758_15_gram14_left_eq : splitChild? row27758Orientation.signs box27758_15_gram14_run0 0 0 4 6 (-143719492372235) false = box27758_15_gram14_left := by decide +kernel

private def box27758_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram14_run0 0 0 4 6 (-143719492372235) true).map Grid.toRows)
private def box27758_15_gram14_right : Option (Grid 12) := box27758_15_gram14_rightRows.map Grid.ofRows
private theorem box27758_15_gram14_right_eq : splitChild? row27758Orientation.signs box27758_15_gram14_run0 0 0 4 6 (-143719492372235) true = box27758_15_gram14_right := by decide +kernel

private def box27758_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram14_left.bind (run row27758Orientation.signs 10 0xb1a5b563b671b1a5a164a1547641a46565946194))).map Grid.toRows)
private def box27758_15_gram15_run0 : Option (Grid 12) := box27758_15_gram15_run0Rows.map Grid.ofRows
private theorem box27758_15_gram15_run0_eq : (box27758_15_gram14_left.bind (run row27758Orientation.signs 10 0xb1a5b563b671b1a5a164a1547641a46565946194)) = box27758_15_gram15_run0 := by decide +kernel

private theorem box27758_15_gram15_run : box27758_15_gram14_left.bind (run row27758Orientation.signs 10 0xb1a5b563b671b1a5a164a1547641a46565946194) = box27758_15_gram15_run0 :=
  box27758_15_gram15_run0_eq

private def box27758_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram15_run0 0 0 1 9 (152808028857206) false).map Grid.toRows)
private def box27758_15_gram15_left : Option (Grid 12) := box27758_15_gram15_leftRows.map Grid.ofRows
private theorem box27758_15_gram15_left_eq : splitChild? row27758Orientation.signs box27758_15_gram15_run0 0 0 1 9 (152808028857206) false = box27758_15_gram15_left := by decide +kernel

private def box27758_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram15_run0 0 0 1 9 (152808028857206) true).map Grid.toRows)
private def box27758_15_gram15_right : Option (Grid 12) := box27758_15_gram15_rightRows.map Grid.ofRows
private theorem box27758_15_gram15_right_eq : splitChild? row27758Orientation.signs box27758_15_gram15_run0 0 0 1 9 (152808028857206) true = box27758_15_gram15_right := by decide +kernel

private def box27758_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram15_left.bind (run row27758Orientation.signs 12 0x85ba8593b563b671a8417641534163956594619443919541))).map Grid.toRows)
private def box27758_15_gram16_run0 : Option (Grid 12) := box27758_15_gram16_run0Rows.map Grid.ofRows
private theorem box27758_15_gram16_run0_eq : (box27758_15_gram15_left.bind (run row27758Orientation.signs 12 0x85ba8593b563b671a8417641534163956594619443919541)) = box27758_15_gram16_run0 := by decide +kernel

private theorem box27758_15_gram16_run : box27758_15_gram15_left.bind (run row27758Orientation.signs 12 0x85ba8593b563b671a8417641534163956594619443919541) = box27758_15_gram16_run0 :=
  box27758_15_gram16_run0_eq

def box27758_15_gram16 : Tree 12 := .close 12 0x85ba8593b563b671a8417641534163956594619443919541
private theorem box27758_15_gram16_checked : box27758_15_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram16_run (by decide +kernel)

private def box27758_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram15_right.bind (run row27758Orientation.signs 24 0x8541849085bab5634081b671a841764153418031b1a56395a465a1656594619484938193b56380434391b67195419031))).map Grid.toRows)
private def box27758_15_gram17_run0 : Option (Grid 12) := box27758_15_gram17_run0Rows.map Grid.ofRows
private theorem box27758_15_gram17_run0_eq : (box27758_15_gram15_right.bind (run row27758Orientation.signs 24 0x8541849085bab5634081b671a841764153418031b1a56395a465a1656594619484938193b56380434391b67195419031)) = box27758_15_gram17_run0 := by decide +kernel

private theorem box27758_15_gram17_run : box27758_15_gram15_right.bind (run row27758Orientation.signs 24 0x8541849085bab5634081b671a841764153418031b1a56395a465a1656594619484938193b56380434391b67195419031) = box27758_15_gram17_run0 :=
  box27758_15_gram17_run0_eq

def box27758_15_gram17 : Tree 12 := .close 24 0x8541849085bab5634081b671a841764153418031b1a56395a465a1656594619484938193b56380434391b67195419031
private theorem box27758_15_gram17_checked : box27758_15_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram17_run (by decide +kernel)

def box27758_15_gram15 : Tree 12 := .split 10 0xb1a5b563b671b1a5a164a1547641a46565946194 1 9 (152808028857206) box27758_15_gram16 box27758_15_gram17
private theorem box27758_15_gram15_checked : box27758_15_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram15_run box27758_15_gram15_left_eq box27758_15_gram15_right_eq box27758_15_gram16_checked box27758_15_gram17_checked

private theorem box27758_15_gram18_run : box27758_15_gram14_right.bind (run row27758Orientation.signs 0 0x0) = box27758_15_gram14_right :=
  run_from_zero row27758Orientation.signs 0 box27758_15_gram14_right

private def box27758_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram14_right 0 0 1 9 (152808028857206) false).map Grid.toRows)
private def box27758_15_gram18_left : Option (Grid 12) := box27758_15_gram18_leftRows.map Grid.ofRows
private theorem box27758_15_gram18_left_eq : splitChild? row27758Orientation.signs box27758_15_gram14_right 0 0 1 9 (152808028857206) false = box27758_15_gram18_left := by decide +kernel

private def box27758_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram14_right 0 0 1 9 (152808028857206) true).map Grid.toRows)
private def box27758_15_gram18_right : Option (Grid 12) := box27758_15_gram18_rightRows.map Grid.ofRows
private theorem box27758_15_gram18_right_eq : splitChild? row27758Orientation.signs box27758_15_gram14_right 0 0 1 9 (152808028857206) true = box27758_15_gram18_right := by decide +kernel

private def box27758_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram18_left.bind (run row27758Orientation.signs 26 0x705470627594b5849764859353414031762060947062849143817081874176418031403161946094819380434391509195419031))).map Grid.toRows)
private def box27758_15_gram19_run0 : Option (Grid 12) := box27758_15_gram19_run0Rows.map Grid.ofRows
private theorem box27758_15_gram19_run0_eq : (box27758_15_gram18_left.bind (run row27758Orientation.signs 26 0x705470627594b5849764859353414031762060947062849143817081874176418031403161946094819380434391509195419031)) = box27758_15_gram19_run0 := by decide +kernel

private theorem box27758_15_gram19_run : box27758_15_gram18_left.bind (run row27758Orientation.signs 26 0x705470627594b5849764859353414031762060947062849143817081874176418031403161946094819380434391509195419031) = box27758_15_gram19_run0 :=
  box27758_15_gram19_run0_eq

private def box27758_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram19_run0 0 0 4 6 (-132722931492701) false).map Grid.toRows)
private def box27758_15_gram19_left : Option (Grid 12) := box27758_15_gram19_leftRows.map Grid.ofRows
private theorem box27758_15_gram19_left_eq : splitChild? row27758Orientation.signs box27758_15_gram19_run0 0 0 4 6 (-132722931492701) false = box27758_15_gram19_left := by decide +kernel

private def box27758_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram19_run0 0 0 4 6 (-132722931492701) true).map Grid.toRows)
private def box27758_15_gram19_right : Option (Grid 12) := box27758_15_gram19_rightRows.map Grid.ofRows
private theorem box27758_15_gram19_right_eq : splitChild? row27758Orientation.signs box27758_15_gram19_run0 0 0 4 6 (-132722931492701) true = box27758_15_gram19_right := by decide +kernel

private def box27758_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram19_left.bind (run row27758Orientation.signs 12 0x706270818071874176417190971087106194609470627641))).map Grid.toRows)
private def box27758_15_gram20_run0 : Option (Grid 12) := box27758_15_gram20_run0Rows.map Grid.ofRows
private theorem box27758_15_gram20_run0_eq : (box27758_15_gram19_left.bind (run row27758Orientation.signs 12 0x706270818071874176417190971087106194609470627641)) = box27758_15_gram20_run0 := by decide +kernel

private theorem box27758_15_gram20_run : box27758_15_gram19_left.bind (run row27758Orientation.signs 12 0x706270818071874176417190971087106194609470627641) = box27758_15_gram20_run0 :=
  box27758_15_gram20_run0_eq

def box27758_15_gram20 : Tree 12 := .close 12 0x706270818071874176417190971087106194609470627641
private theorem box27758_15_gram20_checked : box27758_15_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram20_run (by decide +kernel)

private def box27758_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram19_right.bind (run row27758Orientation.signs 32 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154b073b563b671a45197418741b9708710b1a5719497647364a154b073a45197418790762073107194507497647364a1646072706276417620a165659461946094))).map Grid.toRows)
private def box27758_15_gram21_run0 : Option (Grid 12) := box27758_15_gram21_run0Rows.map Grid.ofRows
private theorem box27758_15_gram21_run0_eq : (box27758_15_gram19_right.bind (run row27758Orientation.signs 32 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154b073b563b671a45197418741b9708710b1a5719497647364a154b073a45197418790762073107194507497647364a1646072706276417620a165659461946094)) = box27758_15_gram21_run0 := by decide +kernel

private def box27758_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram21_run0.bind (run row27758Orientation.signs 32 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154))).map Grid.toRows)
private def box27758_15_gram21_run32 : Option (Grid 12) := box27758_15_gram21_run32Rows.map Grid.ofRows
private theorem box27758_15_gram21_run32_eq : (box27758_15_gram21_run0.bind (run row27758Orientation.signs 32 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154)) = box27758_15_gram21_run32 := by decide +kernel

private def box27758_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram21_run32.bind (run row27758Orientation.signs 16 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671))).map Grid.toRows)
private def box27758_15_gram21_run64 : Option (Grid 12) := box27758_15_gram21_run64Rows.map Grid.ofRows
private theorem box27758_15_gram21_run64_eq : (box27758_15_gram21_run32.bind (run row27758Orientation.signs 16 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671)) = box27758_15_gram21_run64 := by decide +kernel

private theorem box27758_15_gram21_run : box27758_15_gram19_right.bind (run row27758Orientation.signs 80 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154b073b563b671a45197418741b9708710b1a5719497647364a154b073a45197418790762073107194507497647364a1646072706276417620a165659461946094) = box27758_15_gram21_run64 :=
  run_from_eq row27758Orientation.signs 32 48 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154b073b563b671a45197418741b9708710b1a5719497647364a154b073a45197418790762073107194507497647364a1646072706276417620a165659461946094 box27758_15_gram21_run0_eq (run_from_eq row27758Orientation.signs 32 16 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154 box27758_15_gram21_run32_eq (box27758_15_gram21_run64_eq))

def box27758_15_gram21 : Tree 12 := .close 80 0x91848451849085bab5a7a785a7548031754085baa7b87054b56380535081b671a84185bab398b1a5a154b5638053b671a451a841b97085bab398b1a5a154b073b563b671a451a841b970b398b1a5a154b073b563b671a451b970b398b1a5a154b073b563b671a45197418741b9708710b1a5719497647364a154b073a45197418790762073107194507497647364a1646072706276417620a165659461946094
private theorem box27758_15_gram21_checked : box27758_15_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram21_run (by decide +kernel)

def box27758_15_gram19 : Tree 12 := .split 26 0x705470627594b5849764859353414031762060947062849143817081874176418031403161946094819380434391509195419031 4 6 (-132722931492701) box27758_15_gram20 box27758_15_gram21
private theorem box27758_15_gram19_checked : box27758_15_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram19_run box27758_15_gram19_left_eq box27758_15_gram19_right_eq box27758_15_gram20_checked box27758_15_gram21_checked

private def box27758_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram18_right.bind (run row27758Orientation.signs 13 0x8541534184904381408180316194849381934391809195419031))).map Grid.toRows)
private def box27758_15_gram22_run0 : Option (Grid 12) := box27758_15_gram22_run0Rows.map Grid.ofRows
private theorem box27758_15_gram22_run0_eq : (box27758_15_gram18_right.bind (run row27758Orientation.signs 13 0x8541534184904381408180316194849381934391809195419031)) = box27758_15_gram22_run0 := by decide +kernel

private theorem box27758_15_gram22_run : box27758_15_gram18_right.bind (run row27758Orientation.signs 13 0x8541534184904381408180316194849381934391809195419031) = box27758_15_gram22_run0 :=
  box27758_15_gram22_run0_eq

private def box27758_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram22_run0 0 0 4 6 (-132722931492701) false).map Grid.toRows)
private def box27758_15_gram22_left : Option (Grid 12) := box27758_15_gram22_leftRows.map Grid.ofRows
private theorem box27758_15_gram22_left_eq : splitChild? row27758Orientation.signs box27758_15_gram22_run0 0 0 4 6 (-132722931492701) false = box27758_15_gram22_left := by decide +kernel

private def box27758_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram22_run0 0 0 4 6 (-132722931492701) true).map Grid.toRows)
private def box27758_15_gram22_right : Option (Grid 12) := box27758_15_gram22_rightRows.map Grid.ofRows
private theorem box27758_15_gram22_right_eq : splitChild? row27758Orientation.signs box27758_15_gram22_run0 0 0 4 6 (-132722931492701) true = box27758_15_gram22_right := by decide +kernel

private def box27758_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram22_left.bind (run row27758Orientation.signs 14 0x85bab563b671a8417641b398b1a5a465a16565946194b984b584a164))).map Grid.toRows)
private def box27758_15_gram23_run0 : Option (Grid 12) := box27758_15_gram23_run0Rows.map Grid.ofRows
private theorem box27758_15_gram23_run0_eq : (box27758_15_gram22_left.bind (run row27758Orientation.signs 14 0x85bab563b671a8417641b398b1a5a465a16565946194b984b584a164)) = box27758_15_gram23_run0 := by decide +kernel

private theorem box27758_15_gram23_run : box27758_15_gram22_left.bind (run row27758Orientation.signs 14 0x85bab563b671a8417641b398b1a5a465a16565946194b984b584a164) = box27758_15_gram23_run0 :=
  box27758_15_gram23_run0_eq

def box27758_15_gram23 : Tree 12 := .close 14 0x85bab563b671a8417641b398b1a5a465a16565946194b984b584a164
private theorem box27758_15_gram23_checked : box27758_15_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram23_run (by decide +kernel)

private def box27758_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram22_right.bind (run row27758Orientation.signs 32 0xb398b1a5b984b083b563b671b480b398b1a5b984b083b563b671b480b398b1a5a165b98465747164b083b072708187417621b480b3987594b98497647164b083b0727081874176212180b398b485716482617621218082612180826121808261b984b584a1648271864176416541216061946094))).map Grid.toRows)
private def box27758_15_gram24_run0 : Option (Grid 12) := box27758_15_gram24_run0Rows.map Grid.ofRows
private theorem box27758_15_gram24_run0_eq : (box27758_15_gram22_right.bind (run row27758Orientation.signs 32 0xb398b1a5b984b083b563b671b480b398b1a5b984b083b563b671b480b398b1a5a165b98465747164b083b072708187417621b480b3987594b98497647164b083b0727081874176212180b398b485716482617621218082612180826121808261b984b584a1648271864176416541216061946094)) = box27758_15_gram24_run0 := by decide +kernel

private def box27758_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram24_run0.bind (run row27758Orientation.signs 26 0xb398b1a5b984b083b563b671b480b398b1a5b984b083b563b671b480b398b1a5a165b98465747164b083b072708187417621b480))).map Grid.toRows)
private def box27758_15_gram24_run32 : Option (Grid 12) := box27758_15_gram24_run32Rows.map Grid.ofRows
private theorem box27758_15_gram24_run32_eq : (box27758_15_gram24_run0.bind (run row27758Orientation.signs 26 0xb398b1a5b984b083b563b671b480b398b1a5b984b083b563b671b480b398b1a5a165b98465747164b083b072708187417621b480)) = box27758_15_gram24_run32 := by decide +kernel

private theorem box27758_15_gram24_run : box27758_15_gram22_right.bind (run row27758Orientation.signs 58 0xb398b1a5b984b083b563b671b480b398b1a5b984b083b563b671b480b398b1a5a165b98465747164b083b072708187417621b480b3987594b98497647164b083b0727081874176212180b398b485716482617621218082612180826121808261b984b584a1648271864176416541216061946094) = box27758_15_gram24_run32 :=
  run_from_eq row27758Orientation.signs 32 26 0xb398b1a5b984b083b563b671b480b398b1a5b984b083b563b671b480b398b1a5a165b98465747164b083b072708187417621b480b3987594b98497647164b083b0727081874176212180b398b485716482617621218082612180826121808261b984b584a1648271864176416541216061946094 box27758_15_gram24_run0_eq (box27758_15_gram24_run32_eq)

private def box27758_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram24_run32 0 0 1 9 (162289833655911) false).map Grid.toRows)
private def box27758_15_gram24_left : Option (Grid 12) := box27758_15_gram24_leftRows.map Grid.ofRows
private theorem box27758_15_gram24_left_eq : splitChild? row27758Orientation.signs box27758_15_gram24_run32 0 0 1 9 (162289833655911) false = box27758_15_gram24_left := by decide +kernel

private def box27758_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_15_gram24_run32 0 0 1 9 (162289833655911) true).map Grid.toRows)
private def box27758_15_gram24_right : Option (Grid 12) := box27758_15_gram24_rightRows.map Grid.ofRows
private theorem box27758_15_gram24_right_eq : splitChild? row27758Orientation.signs box27758_15_gram24_run32 0 0 1 9 (162289833655911) true = box27758_15_gram24_right := by decide +kernel

private def box27758_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram24_left.bind (run row27758Orientation.signs 13 0x85bab563b671a841764185415341a46565946194819343919541))).map Grid.toRows)
private def box27758_15_gram25_run0 : Option (Grid 12) := box27758_15_gram25_run0Rows.map Grid.ofRows
private theorem box27758_15_gram25_run0_eq : (box27758_15_gram24_left.bind (run row27758Orientation.signs 13 0x85bab563b671a841764185415341a46565946194819343919541)) = box27758_15_gram25_run0 := by decide +kernel

private theorem box27758_15_gram25_run : box27758_15_gram24_left.bind (run row27758Orientation.signs 13 0x85bab563b671a841764185415341a46565946194819343919541) = box27758_15_gram25_run0 :=
  box27758_15_gram25_run0_eq

def box27758_15_gram25 : Tree 12 := .close 13 0x85bab563b671a841764185415341a46565946194819343919541
private theorem box27758_15_gram25_checked : box27758_15_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27758_15_gram25_run (by decide +kernel)

private def box27758_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_15_gram24_right.bind (run row27758Orientation.signs 23 0x85bab563b671a8417641854153418490b398b1a5a465a16565946194b98481938093b5634391b67195419031b480))).map Grid.toRows)
private def box27758_15_gram26_run0 : Option (Grid 12) := box27758_15_gram26_run0Rows.map Grid.ofRows
private theorem box27758_15_gram26_run0_eq : (box27758_15_gram24_right.bind (run row27758Orientation.signs 23 0x85bab563b671a8417641854153418490b398b1a5a465a16565946194b98481938093b5634391b67195419031b480)) = box27758_15_gram26_run0 := by decide +kernel

private theorem box27758_15_gram26_run : box27758_15_gram24_right.bind (run row27758Orientation.signs 23 0x85bab563b671a8417641854153418490b398b1a5a465a16565946194b98481938093b5634391b67195419031b480) = box27758_15_gram26_run0 :=
  box27758_15_gram26_run0_eq

def box27758_15_gram26 : Tree 12 := .close 23 0x85bab563b671a8417641854153418490b398b1a5a465a16565946194b98481938093b5634391b67195419031b480
private theorem box27758_15_gram26_checked : box27758_15_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box27758_15_gram26_run (by decide +kernel)

def box27758_15_gram24 : Tree 12 := .split 58 0xb398b1a5b984b083b563b671b480b398b1a5b984b083b563b671b480b398b1a5a165b98465747164b083b072708187417621b480b3987594b98497647164b083b0727081874176212180b398b485716482617621218082612180826121808261b984b584a1648271864176416541216061946094 1 9 (162289833655911) box27758_15_gram25 box27758_15_gram26
private theorem box27758_15_gram24_checked : box27758_15_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram24_run box27758_15_gram24_left_eq box27758_15_gram24_right_eq box27758_15_gram25_checked box27758_15_gram26_checked

def box27758_15_gram22 : Tree 12 := .split 13 0x8541534184904381408180316194849381934391809195419031 4 6 (-132722931492701) box27758_15_gram23 box27758_15_gram24
private theorem box27758_15_gram22_checked : box27758_15_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram22_run box27758_15_gram22_left_eq box27758_15_gram22_right_eq box27758_15_gram23_checked box27758_15_gram24_checked

def box27758_15_gram18 : Tree 12 := .split 0 0x0 1 9 (152808028857206) box27758_15_gram19 box27758_15_gram22
private theorem box27758_15_gram18_checked : box27758_15_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box27758_15_gram18_run box27758_15_gram18_left_eq box27758_15_gram18_right_eq box27758_15_gram19_checked box27758_15_gram22_checked

def box27758_15_gram14 : Tree 12 := .split 5 0x53414381819343919541 4 6 (-143719492372235) box27758_15_gram15 box27758_15_gram18
theorem box27758_15_gram14_checked : box27758_15_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box27758_15_gram14_run box27758_15_gram14_left_eq box27758_15_gram14_right_eq box27758_15_gram15_checked box27758_15_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

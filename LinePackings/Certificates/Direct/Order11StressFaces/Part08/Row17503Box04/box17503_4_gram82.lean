module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram82_run : box17503_4_gram81_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram81_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram81_left

private def box17503_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram81_left 0 0 1 10 (68207780939866) false).map Grid.toRows)
private def box17503_4_gram82_left : Option (Grid 11) := box17503_4_gram82_leftRows.map Grid.ofRows
private theorem box17503_4_gram82_left_eq : splitChild? row17503Orientation.signs box17503_4_gram81_left 0 0 1 10 (68207780939866) false = box17503_4_gram82_left := by decide +kernel

private def box17503_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram81_left 0 0 1 10 (68207780939866) true).map Grid.toRows)
private def box17503_4_gram82_right : Option (Grid 11) := box17503_4_gram82_rightRows.map Grid.ofRows
private theorem box17503_4_gram82_right_eq : splitChild? row17503Orientation.signs box17503_4_gram81_left 0 0 1 10 (68207780939866) true = box17503_4_gram82_right := by decide +kernel

private theorem box17503_4_gram83_run : box17503_4_gram82_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram82_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram82_left

private def box17503_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram82_left 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram83_left : Option (Grid 11) := box17503_4_gram83_leftRows.map Grid.ofRows
private theorem box17503_4_gram83_left_eq : splitChild? row17503Orientation.signs box17503_4_gram82_left 0 0 8 10 (-170735203596236) false = box17503_4_gram83_left := by decide +kernel

private def box17503_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram82_left 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram83_right : Option (Grid 11) := box17503_4_gram83_rightRows.map Grid.ofRows
private theorem box17503_4_gram83_right_eq : splitChild? row17503Orientation.signs box17503_4_gram82_left 0 0 8 10 (-170735203596236) true = box17503_4_gram83_right := by decide +kernel

private theorem box17503_4_gram84_run : box17503_4_gram83_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram83_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram83_left

private def box17503_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram83_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram84_left : Option (Grid 11) := box17503_4_gram84_leftRows.map Grid.ofRows
private theorem box17503_4_gram84_left_eq : splitChild? row17503Orientation.signs box17503_4_gram83_left 0 0 1 8 (121934801418028) false = box17503_4_gram84_left := by decide +kernel

private def box17503_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram83_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram84_right : Option (Grid 11) := box17503_4_gram84_rightRows.map Grid.ofRows
private theorem box17503_4_gram84_right_eq : splitChild? row17503Orientation.signs box17503_4_gram83_left 0 0 1 8 (121934801418028) true = box17503_4_gram84_right := by decide +kernel

private def box17503_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram84_left.bind (run row17503Orientation.signs 8 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031))).map Grid.toRows)
private def box17503_4_gram85_run0 : Option (Grid 11) := box17503_4_gram85_run0Rows.map Grid.ofRows
private theorem box17503_4_gram85_run0_eq : (box17503_4_gram84_left.bind (run row17503Orientation.signs 8 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031)) = box17503_4_gram85_run0 := by decide +kernel

private def box17503_4_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram85_run0.bind (run row17503Orientation.signs 6 0xa052a27150a8729697a192a1))).map Grid.toRows)
private def box17503_4_gram85_run8 : Option (Grid 11) := box17503_4_gram85_run8Rows.map Grid.ofRows
private theorem box17503_4_gram85_run8_eq : (box17503_4_gram85_run0.bind (run row17503Orientation.signs 6 0xa052a27150a8729697a192a1)) = box17503_4_gram85_run8 := by decide +kernel

private theorem box17503_4_gram85_run : box17503_4_gram84_left.bind (run row17503Orientation.signs 14 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031) = box17503_4_gram85_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031 box17503_4_gram85_run0_eq (box17503_4_gram85_run8_eq)

def box17503_4_gram85 : Tree 11 := .close 14 0xa052a27150a8729697a192a1a081a0412180918484a1a98140818031
private theorem box17503_4_gram85_checked : box17503_4_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram84_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram85_run (by decide +kernel)

private def box17503_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram84_right.bind (run row17503Orientation.signs 8 0xa98090a1a98090a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031))).map Grid.toRows)
private def box17503_4_gram86_run0 : Option (Grid 11) := box17503_4_gram86_run0Rows.map Grid.ofRows
private theorem box17503_4_gram86_run0_eq : (box17503_4_gram84_right.bind (run row17503Orientation.signs 8 0xa98090a1a98090a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031)) = box17503_4_gram86_run0 := by decide +kernel

private def box17503_4_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram86_run0.bind (run row17503Orientation.signs 8 0xa98090a1a98090a1a98090a1a98090a1a980a041))).map Grid.toRows)
private def box17503_4_gram86_run8 : Option (Grid 11) := box17503_4_gram86_run8Rows.map Grid.ofRows
private theorem box17503_4_gram86_run8_eq : (box17503_4_gram86_run0.bind (run row17503Orientation.signs 8 0xa98090a1a98090a1a98090a1a98090a1a980a041)) = box17503_4_gram86_run8 := by decide +kernel

private def box17503_4_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram86_run8.bind (run row17503Orientation.signs 2 0xa98090a1))).map Grid.toRows)
private def box17503_4_gram86_run16 : Option (Grid 11) := box17503_4_gram86_run16Rows.map Grid.ofRows
private theorem box17503_4_gram86_run16_eq : (box17503_4_gram86_run8.bind (run row17503Orientation.signs 2 0xa98090a1)) = box17503_4_gram86_run16 := by decide +kernel

private theorem box17503_4_gram86_run : box17503_4_gram84_right.bind (run row17503Orientation.signs 18 0xa98090a1a98090a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031) = box17503_4_gram86_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa98090a1a98090a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031 box17503_4_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa98090a1a98090a1a98090a1a98090a1a980a041 box17503_4_gram86_run8_eq (box17503_4_gram86_run16_eq))

private def box17503_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram86_run16 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram86_left : Option (Grid 11) := box17503_4_gram86_leftRows.map Grid.ofRows
private theorem box17503_4_gram86_left_eq : splitChild? row17503Orientation.signs box17503_4_gram86_run16 0 0 1 10 (55391853107820) false = box17503_4_gram86_left := by decide +kernel

private def box17503_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram86_run16 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram86_right : Option (Grid 11) := box17503_4_gram86_rightRows.map Grid.ofRows
private theorem box17503_4_gram86_right_eq : splitChild? row17503Orientation.signs box17503_4_gram86_run16 0 0 1 10 (55391853107820) true = box17503_4_gram86_right := by decide +kernel

private def box17503_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram86_left.bind (run row17503Orientation.signs 8 0xa852a2718231218082302130321021a97296927697a192a172a1))).map Grid.toRows)
private def box17503_4_gram87_run0 : Option (Grid 11) := box17503_4_gram87_run0Rows.map Grid.ofRows
private theorem box17503_4_gram87_run0_eq : (box17503_4_gram86_left.bind (run row17503Orientation.signs 8 0xa852a2718231218082302130321021a97296927697a192a172a1)) = box17503_4_gram87_run0 := by decide +kernel

private def box17503_4_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram87_run0.bind (run row17503Orientation.signs 5 0xa852a271823121808230))).map Grid.toRows)
private def box17503_4_gram87_run8 : Option (Grid 11) := box17503_4_gram87_run8Rows.map Grid.ofRows
private theorem box17503_4_gram87_run8_eq : (box17503_4_gram87_run0.bind (run row17503Orientation.signs 5 0xa852a271823121808230)) = box17503_4_gram87_run8 := by decide +kernel

private theorem box17503_4_gram87_run : box17503_4_gram86_left.bind (run row17503Orientation.signs 13 0xa852a2718231218082302130321021a97296927697a192a172a1) = box17503_4_gram87_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa852a2718231218082302130321021a97296927697a192a172a1 box17503_4_gram87_run0_eq (box17503_4_gram87_run8_eq)

def box17503_4_gram87 : Tree 11 := .close 13 0xa852a2718231218082302130321021a97296927697a192a172a1
private theorem box17503_4_gram87_checked : box17503_4_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram86_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram87_run (by decide +kernel)

private def box17503_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram86_right.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a192a190a1a9809081918484a190a1a081))).map Grid.toRows)
private def box17503_4_gram88_run0 : Option (Grid 11) := box17503_4_gram88_run0Rows.map Grid.ofRows
private theorem box17503_4_gram88_run0_eq : (box17503_4_gram86_right.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a192a190a1a9809081918484a190a1a081)) = box17503_4_gram88_run0 := by decide +kernel

private def box17503_4_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram88_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a1))).map Grid.toRows)
private def box17503_4_gram88_run8 : Option (Grid 11) := box17503_4_gram88_run8Rows.map Grid.ofRows
private theorem box17503_4_gram88_run8_eq : (box17503_4_gram88_run0.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a1)) = box17503_4_gram88_run8 := by decide +kernel

private def box17503_4_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram88_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1))).map Grid.toRows)
private def box17503_4_gram88_run16 : Option (Grid 11) := box17503_4_gram88_run16Rows.map Grid.ofRows
private theorem box17503_4_gram88_run16_eq : (box17503_4_gram88_run8.bind (run row17503Orientation.signs 8 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1)) = box17503_4_gram88_run16 := by decide +kernel

private def box17503_4_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram88_run16.bind (run row17503Orientation.signs 7 0xa29772969276a285976292a172a1))).map Grid.toRows)
private def box17503_4_gram88_run24 : Option (Grid 11) := box17503_4_gram88_run24Rows.map Grid.ofRows
private theorem box17503_4_gram88_run24_eq : (box17503_4_gram88_run16.bind (run row17503Orientation.signs 7 0xa29772969276a285976292a172a1)) = box17503_4_gram88_run24 := by decide +kernel

private theorem box17503_4_gram88_run : box17503_4_gram86_right.bind (run row17503Orientation.signs 31 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a192a190a1a9809081918484a190a1a081) = box17503_4_gram88_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a192a190a1a9809081918484a190a1a081 box17503_4_gram88_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a1 box17503_4_gram88_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1 box17503_4_gram88_run16_eq (box17503_4_gram88_run24_eq)))

def box17503_4_gram88 : Tree 11 := .close 31 0xa29772969276a285976292a172a182312180321021a9927682a5a28572a1a271729682a592a1a271a980729697a192a190a1a9809081918484a190a1a081
private theorem box17503_4_gram88_checked : box17503_4_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram88_run (by decide +kernel)

def box17503_4_gram86 : Tree 11 := .split 18 0xa98090a1a98090a1a98090a1a98090a1a980a0414031908393814381918484a1a0818031 1 10 (55391853107820) box17503_4_gram87 box17503_4_gram88
private theorem box17503_4_gram86_checked : box17503_4_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram84_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram86_run box17503_4_gram86_left_eq box17503_4_gram86_right_eq box17503_4_gram87_checked box17503_4_gram88_checked

def box17503_4_gram84 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram85 box17503_4_gram86
private theorem box17503_4_gram84_checked : box17503_4_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram83_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram84_run box17503_4_gram84_left_eq box17503_4_gram84_right_eq box17503_4_gram85_checked box17503_4_gram86_checked

private def box17503_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram83_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_4_gram89_run0 : Option (Grid 11) := box17503_4_gram89_run0Rows.map Grid.ofRows
private theorem box17503_4_gram89_run0_eq : (box17503_4_gram83_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_4_gram89_run0 := by decide +kernel

private theorem box17503_4_gram89_run : box17503_4_gram83_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_4_gram89_run0 :=
  box17503_4_gram89_run0_eq

private def box17503_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram89_run0 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram89_left : Option (Grid 11) := box17503_4_gram89_leftRows.map Grid.ofRows
private theorem box17503_4_gram89_left_eq : splitChild? row17503Orientation.signs box17503_4_gram89_run0 0 0 1 8 (121934801418028) false = box17503_4_gram89_left := by decide +kernel

private def box17503_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram89_run0 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram89_right : Option (Grid 11) := box17503_4_gram89_rightRows.map Grid.ofRows
private theorem box17503_4_gram89_right_eq : splitChild? row17503Orientation.signs box17503_4_gram89_run0 0 0 1 8 (121934801418028) true = box17503_4_gram89_right := by decide +kernel

private def box17503_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram89_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a28182712180918487a184a1a9818031))).map Grid.toRows)
private def box17503_4_gram90_run0 : Option (Grid 11) := box17503_4_gram90_run0Rows.map Grid.ofRows
private theorem box17503_4_gram90_run0_eq : (box17503_4_gram89_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a28182712180918487a184a1a9818031)) = box17503_4_gram90_run0 := by decide +kernel

private def box17503_4_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram90_run0.bind (run row17503Orientation.signs 5 0x9276976292a172a19781))).map Grid.toRows)
private def box17503_4_gram90_run8 : Option (Grid 11) := box17503_4_gram90_run8Rows.map Grid.ofRows
private theorem box17503_4_gram90_run8_eq : (box17503_4_gram90_run0.bind (run row17503Orientation.signs 5 0x9276976292a172a19781)) = box17503_4_gram90_run8 := by decide +kernel

private theorem box17503_4_gram90_run : box17503_4_gram89_left.bind (run row17503Orientation.signs 13 0x9276976292a172a19781a28182712180918487a184a1a9818031) = box17503_4_gram90_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976292a172a19781a28182712180918487a184a1a9818031 box17503_4_gram90_run0_eq (box17503_4_gram90_run8_eq)

def box17503_4_gram90 : Tree 11 := .close 13 0x9276976292a172a19781a28182712180918487a184a1a9818031
private theorem box17503_4_gram90_checked : box17503_4_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram89_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram90_run (by decide +kernel)

private def box17503_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram89_right.bind (run row17503Orientation.signs 7 0x518353a8a381a341438184a18031))).map Grid.toRows)
private def box17503_4_gram91_run0 : Option (Grid 11) := box17503_4_gram91_run0Rows.map Grid.ofRows
private theorem box17503_4_gram91_run0_eq : (box17503_4_gram89_right.bind (run row17503Orientation.signs 7 0x518353a8a381a341438184a18031)) = box17503_4_gram91_run0 := by decide +kernel

private theorem box17503_4_gram91_run : box17503_4_gram89_right.bind (run row17503Orientation.signs 7 0x518353a8a381a341438184a18031) = box17503_4_gram91_run0 :=
  box17503_4_gram91_run0_eq

private def box17503_4_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram91_run0 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram91_left : Option (Grid 11) := box17503_4_gram91_leftRows.map Grid.ofRows
private theorem box17503_4_gram91_left_eq : splitChild? row17503Orientation.signs box17503_4_gram91_run0 0 0 1 10 (55391853107820) false = box17503_4_gram91_left := by decide +kernel

private def box17503_4_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram91_run0 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram91_right : Option (Grid 11) := box17503_4_gram91_rightRows.map Grid.ofRows
private theorem box17503_4_gram91_right_eq : splitChild? row17503Orientation.signs box17503_4_gram91_run0 0 0 1 10 (55391853107820) true = box17503_4_gram91_right := by decide +kernel

private def box17503_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram91_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a174a1748151a8918487a384a1a981a381))).map Grid.toRows)
private def box17503_4_gram92_run0 : Option (Grid 11) := box17503_4_gram92_run0Rows.map Grid.ofRows
private theorem box17503_4_gram92_run0_eq : (box17503_4_gram91_left.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a174a1748151a8918487a384a1a981a381)) = box17503_4_gram92_run0 := by decide +kernel

private def box17503_4_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram92_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a1))).map Grid.toRows)
private def box17503_4_gram92_run8 : Option (Grid 11) := box17503_4_gram92_run8Rows.map Grid.ofRows
private theorem box17503_4_gram92_run8_eq : (box17503_4_gram92_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a1)) = box17503_4_gram92_run8 := by decide +kernel

private def box17503_4_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram92_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97497a1))).map Grid.toRows)
private def box17503_4_gram92_run16 : Option (Grid 11) := box17503_4_gram92_run16Rows.map Grid.ofRows
private theorem box17503_4_gram92_run16_eq : (box17503_4_gram92_run8.bind (run row17503Orientation.signs 8 0x218021308210321021a99276a285a97497a1)) = box17503_4_gram92_run16 := by decide +kernel

private def box17503_4_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram92_run16.bind (run row17503Orientation.signs 1 0x2180))).map Grid.toRows)
private def box17503_4_gram92_run24 : Option (Grid 11) := box17503_4_gram92_run24Rows.map Grid.ofRows
private theorem box17503_4_gram92_run24_eq : (box17503_4_gram92_run16.bind (run row17503Orientation.signs 1 0x2180)) = box17503_4_gram92_run24 := by decide +kernel

private theorem box17503_4_gram92_run : box17503_4_gram91_left.bind (run row17503Orientation.signs 25 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a174a1748151a8918487a384a1a981a381) = box17503_4_gram92_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a174a1748151a8918487a384a1a981a381 box17503_4_gram92_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a1 box17503_4_gram92_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x218021308210321021a99276a285a97497a1 box17503_4_gram92_run16_eq (box17503_4_gram92_run24_eq)))

def box17503_4_gram92 : Tree 11 := .close 25 0x218021308210321021a99276a285a97497a182a172a19781a251518771a487a175a174a1748151a8918487a384a1a981a381
private theorem box17503_4_gram92_checked : box17503_4_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram91_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram92_run (by decide +kernel)

private def box17503_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram91_right.bind (run row17503Orientation.signs 8 0xa980908375a19381512050a8918484a172a1a081a031))).map Grid.toRows)
private def box17503_4_gram93_run0 : Option (Grid 11) := box17503_4_gram93_run0Rows.map Grid.ofRows
private theorem box17503_4_gram93_run0_eq : (box17503_4_gram91_right.bind (run row17503Orientation.signs 8 0xa980908375a19381512050a8918484a172a1a081a031)) = box17503_4_gram93_run0 := by decide +kernel

private def box17503_4_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram93_run0.bind (run row17503Orientation.signs 3 0xa980908375a1))).map Grid.toRows)
private def box17503_4_gram93_run8 : Option (Grid 11) := box17503_4_gram93_run8Rows.map Grid.ofRows
private theorem box17503_4_gram93_run8_eq : (box17503_4_gram93_run0.bind (run row17503Orientation.signs 3 0xa980908375a1)) = box17503_4_gram93_run8 := by decide +kernel

private theorem box17503_4_gram93_run : box17503_4_gram91_right.bind (run row17503Orientation.signs 11 0xa980908375a19381512050a8918484a172a1a081a031) = box17503_4_gram93_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa980908375a19381512050a8918484a172a1a081a031 box17503_4_gram93_run0_eq (box17503_4_gram93_run8_eq)

private def box17503_4_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram93_run8 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram93_left : Option (Grid 11) := box17503_4_gram93_leftRows.map Grid.ofRows
private theorem box17503_4_gram93_left_eq : splitChild? row17503Orientation.signs box17503_4_gram93_run8 0 0 8 10 (-157919275764190) false = box17503_4_gram93_left := by decide +kernel

private def box17503_4_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram93_run8 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram93_right : Option (Grid 11) := box17503_4_gram93_rightRows.map Grid.ofRows
private theorem box17503_4_gram93_right_eq : splitChild? row17503Orientation.signs box17503_4_gram93_run8 0 0 8 10 (-157919275764190) true = box17503_4_gram93_right := by decide +kernel

private def box17503_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram93_left.bind (run row17503Orientation.signs 8 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251a98051a850a89276918497a184a1a081))).map Grid.toRows)
private def box17503_4_gram94_run0 : Option (Grid 11) := box17503_4_gram94_run0Rows.map Grid.ofRows
private theorem box17503_4_gram94_run0_eq : (box17503_4_gram93_left.bind (run row17503Orientation.signs 8 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251a98051a850a89276918497a184a1a081)) = box17503_4_gram94_run0 := by decide +kernel

private def box17503_4_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram94_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251))).map Grid.toRows)
private def box17503_4_gram94_run8 : Option (Grid 11) := box17503_4_gram94_run8Rows.map Grid.ofRows
private theorem box17503_4_gram94_run8_eq : (box17503_4_gram94_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251)) = box17503_4_gram94_run8 := by decide +kernel

private def box17503_4_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram94_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a9802180823021305120321021a9))).map Grid.toRows)
private def box17503_4_gram94_run16 : Option (Grid 11) := box17503_4_gram94_run16Rows.map Grid.ofRows
private theorem box17503_4_gram94_run16_eq : (box17503_4_gram94_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a9802180823021305120321021a9)) = box17503_4_gram94_run16 := by decide +kernel

private def box17503_4_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram94_run16.bind (run row17503Orientation.signs 2 0xa291a251))).map Grid.toRows)
private def box17503_4_gram94_run24 : Option (Grid 11) := box17503_4_gram94_run24Rows.map Grid.ofRows
private theorem box17503_4_gram94_run24_eq : (box17503_4_gram94_run16.bind (run row17503Orientation.signs 2 0xa291a251)) = box17503_4_gram94_run24 := by decide +kernel

private theorem box17503_4_gram94_run : box17503_4_gram93_left.bind (run row17503Orientation.signs 26 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251a98051a850a89276918497a184a1a081) = box17503_4_gram94_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251a98051a850a89276918497a184a1a081 box17503_4_gram94_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251 box17503_4_gram94_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a251a921a9802180823021305120321021a9 box17503_4_gram94_run16_eq (box17503_4_gram94_run24_eq)))

def box17503_4_gram94 : Tree 11 := .close 26 0xa291a251a921a9802180823021305120321021a9927682a59062605297a172a190a1a251a98051a850a89276918497a184a1a081
private theorem box17503_4_gram94_checked : box17503_4_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram93_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram94_run (by decide +kernel)

private def box17503_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram93_right.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a0215051a850a85187918487a184a140a1a081))).map Grid.toRows)
private def box17503_4_gram95_run0 : Option (Grid 11) := box17503_4_gram95_run0Rows.map Grid.ofRows
private theorem box17503_4_gram95_run0_eq : (box17503_4_gram93_right.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a0215051a850a85187918487a184a140a1a081)) = box17503_4_gram95_run0 := by decide +kernel

private def box17503_4_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram95_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a02150))).map Grid.toRows)
private def box17503_4_gram95_run8 : Option (Grid 11) := box17503_4_gram95_run8Rows.map Grid.ofRows
private theorem box17503_4_gram95_run8_eq : (box17503_4_gram95_run0.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a02150)) = box17503_4_gram95_run8 := by decide +kernel

private def box17503_4_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram95_run8.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927682a5a285))).map Grid.toRows)
private def box17503_4_gram95_run16 : Option (Grid 11) := box17503_4_gram95_run16Rows.map Grid.ofRows
private theorem box17503_4_gram95_run16_eq : (box17503_4_gram95_run8.bind (run row17503Orientation.signs 8 0x802182a021a0a2808230321021a9927682a5a285)) = box17503_4_gram95_run16 := by decide +kernel

private def box17503_4_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram95_run16.bind (run row17503Orientation.signs 2 0x802182a0))).map Grid.toRows)
private def box17503_4_gram95_run24 : Option (Grid 11) := box17503_4_gram95_run24Rows.map Grid.ofRows
private theorem box17503_4_gram95_run24_eq : (box17503_4_gram95_run16.bind (run row17503Orientation.signs 2 0x802182a0)) = box17503_4_gram95_run24 := by decide +kernel

private theorem box17503_4_gram95_run : box17503_4_gram93_right.bind (run row17503Orientation.signs 26 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a0215051a850a85187918487a184a140a1a081) = box17503_4_gram95_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a0215051a850a85187918487a184a140a1a081 box17503_4_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a02150 box17503_4_gram95_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x802182a021a0a2808230321021a9927682a5a285 box17503_4_gram95_run16_eq (box17503_4_gram95_run24_eq)))

def box17503_4_gram95 : Tree 11 := .close 26 0x802182a021a0a2808230321021a9927682a5a2859184a05297a182a172a1a25184a0215051a850a85187918487a184a140a1a081
private theorem box17503_4_gram95_checked : box17503_4_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram93_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram95_run (by decide +kernel)

def box17503_4_gram93 : Tree 11 := .split 11 0xa980908375a19381512050a8918484a172a1a081a031 8 10 (-157919275764190) box17503_4_gram94 box17503_4_gram95
private theorem box17503_4_gram93_checked : box17503_4_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram91_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram93_run box17503_4_gram93_left_eq box17503_4_gram93_right_eq box17503_4_gram94_checked box17503_4_gram95_checked

def box17503_4_gram91 : Tree 11 := .split 7 0x518353a8a381a341438184a18031 1 10 (55391853107820) box17503_4_gram92 box17503_4_gram93
private theorem box17503_4_gram91_checked : box17503_4_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram89_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram91_run box17503_4_gram91_left_eq box17503_4_gram91_right_eq box17503_4_gram92_checked box17503_4_gram93_checked

def box17503_4_gram89 : Tree 11 := .split 1 0x75a8 1 8 (121934801418028) box17503_4_gram90 box17503_4_gram91
private theorem box17503_4_gram89_checked : box17503_4_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram89_run box17503_4_gram89_left_eq box17503_4_gram89_right_eq box17503_4_gram90_checked box17503_4_gram91_checked

def box17503_4_gram83 : Tree 11 := .split 0 0x0 8 10 (-170735203596236) box17503_4_gram84 box17503_4_gram89
private theorem box17503_4_gram83_checked : box17503_4_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram82_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram83_run box17503_4_gram83_left_eq box17503_4_gram83_right_eq box17503_4_gram84_checked box17503_4_gram89_checked

private def box17503_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram82_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_4_gram96_run0 : Option (Grid 11) := box17503_4_gram96_run0Rows.map Grid.ofRows
private theorem box17503_4_gram96_run0_eq : (box17503_4_gram82_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_4_gram96_run0 := by decide +kernel

private theorem box17503_4_gram96_run : box17503_4_gram82_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_4_gram96_run0 :=
  box17503_4_gram96_run0_eq

private def box17503_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram96_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram96_left : Option (Grid 11) := box17503_4_gram96_leftRows.map Grid.ofRows
private theorem box17503_4_gram96_left_eq : splitChild? row17503Orientation.signs box17503_4_gram96_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram96_left := by decide +kernel

private def box17503_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram96_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram96_right : Option (Grid 11) := box17503_4_gram96_rightRows.map Grid.ofRows
private theorem box17503_4_gram96_right_eq : splitChild? row17503Orientation.signs box17503_4_gram96_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram96_right := by decide +kernel

private theorem box17503_4_gram97_run : box17503_4_gram96_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram96_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram96_left

private def box17503_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram96_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram97_left : Option (Grid 11) := box17503_4_gram97_leftRows.map Grid.ofRows
private theorem box17503_4_gram97_left_eq : splitChild? row17503Orientation.signs box17503_4_gram96_left 0 0 1 8 (121934801418028) false = box17503_4_gram97_left := by decide +kernel

private def box17503_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram96_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram97_right : Option (Grid 11) := box17503_4_gram97_rightRows.map Grid.ofRows
private theorem box17503_4_gram97_right_eq : splitChild? row17503Orientation.signs box17503_4_gram96_left 0 0 1 8 (121934801418028) true = box17503_4_gram97_right := by decide +kernel

private def box17503_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram97_left.bind (run row17503Orientation.signs 8 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a04190412180918484a1a981a08140818031))).map Grid.toRows)
private def box17503_4_gram98_run0 : Option (Grid 11) := box17503_4_gram98_run0Rows.map Grid.ofRows
private theorem box17503_4_gram98_run0_eq : (box17503_4_gram97_left.bind (run row17503Orientation.signs 8 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a04190412180918484a1a981a08140818031)) = box17503_4_gram98_run0 := by decide +kernel

private def box17503_4_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram98_run0.bind (run row17503Orientation.signs 8 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a041))).map Grid.toRows)
private def box17503_4_gram98_run8 : Option (Grid 11) := box17503_4_gram98_run8Rows.map Grid.ofRows
private theorem box17503_4_gram98_run8_eq : (box17503_4_gram98_run0.bind (run row17503Orientation.signs 8 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a041)) = box17503_4_gram98_run8 := by decide +kernel

private def box17503_4_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram98_run8.bind (run row17503Orientation.signs 8 0x82a5a285a852a27182312180729682a5))).map Grid.toRows)
private def box17503_4_gram98_run16 : Option (Grid 11) := box17503_4_gram98_run16Rows.map Grid.ofRows
private theorem box17503_4_gram98_run16_eq : (box17503_4_gram98_run8.bind (run row17503Orientation.signs 8 0x82a5a285a852a27182312180729682a5)) = box17503_4_gram98_run16 := by decide +kernel

private theorem box17503_4_gram98_run : box17503_4_gram97_left.bind (run row17503Orientation.signs 24 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a04190412180918484a1a981a08140818031) = box17503_4_gram98_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a04190412180918484a1a981a08140818031 box17503_4_gram98_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a041 box17503_4_gram98_run8_eq (box17503_4_gram98_run16_eq))

def box17503_4_gram98 : Tree 11 := .close 24 0x82a5a285a852a27182312180729682a5a28597a192818231a980321092a1a04190412180918484a1a981a08140818031
private theorem box17503_4_gram98_checked : box17503_4_gram98.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram97_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram98_run (by decide +kernel)

private def box17503_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram97_right.bind (run row17503Orientation.signs 8 0xa04140317483908393814381918487a184a1a0818031))).map Grid.toRows)
private def box17503_4_gram99_run0 : Option (Grid 11) := box17503_4_gram99_run0Rows.map Grid.ofRows
private theorem box17503_4_gram99_run0_eq : (box17503_4_gram97_right.bind (run row17503Orientation.signs 8 0xa04140317483908393814381918487a184a1a0818031)) = box17503_4_gram99_run0 := by decide +kernel

private def box17503_4_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram99_run0.bind (run row17503Orientation.signs 3 0xa04140317483))).map Grid.toRows)
private def box17503_4_gram99_run8 : Option (Grid 11) := box17503_4_gram99_run8Rows.map Grid.ofRows
private theorem box17503_4_gram99_run8_eq : (box17503_4_gram99_run0.bind (run row17503Orientation.signs 3 0xa04140317483)) = box17503_4_gram99_run8 := by decide +kernel

private theorem box17503_4_gram99_run : box17503_4_gram97_right.bind (run row17503Orientation.signs 11 0xa04140317483908393814381918487a184a1a0818031) = box17503_4_gram99_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa04140317483908393814381918487a184a1a0818031 box17503_4_gram99_run0_eq (box17503_4_gram99_run8_eq)

private def box17503_4_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram99_run8 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram99_left : Option (Grid 11) := box17503_4_gram99_leftRows.map Grid.ofRows
private theorem box17503_4_gram99_left_eq : splitChild? row17503Orientation.signs box17503_4_gram99_run8 0 0 1 10 (81023708771912) false = box17503_4_gram99_left := by decide +kernel

private def box17503_4_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram99_run8 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram99_right : Option (Grid 11) := box17503_4_gram99_rightRows.map Grid.ofRows
private theorem box17503_4_gram99_right_eq : splitChild? row17503Orientation.signs box17503_4_gram99_run8 0 0 1 10 (81023708771912) true = box17503_4_gram99_right := by decide +kernel

private def box17503_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram99_left.bind (run row17503Orientation.signs 8 0x321064a7927697a174a172a190a1a0414031a980718387a190a1438121a071a484a174a1a941a041))).map Grid.toRows)
private def box17503_4_gram100_run0 : Option (Grid 11) := box17503_4_gram100_run0Rows.map Grid.ofRows
private theorem box17503_4_gram100_run0_eq : (box17503_4_gram99_left.bind (run row17503Orientation.signs 8 0x321064a7927697a174a172a190a1a0414031a980718387a190a1438121a071a484a174a1a941a041)) = box17503_4_gram100_run0 := by decide +kernel

private def box17503_4_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram100_run0.bind (run row17503Orientation.signs 8 0x321064a7927697a174a172a190a1a0414031a980718387a1))).map Grid.toRows)
private def box17503_4_gram100_run8 : Option (Grid 11) := box17503_4_gram100_run8Rows.map Grid.ofRows
private theorem box17503_4_gram100_run8_eq : (box17503_4_gram100_run0.bind (run row17503Orientation.signs 8 0x321064a7927697a174a172a190a1a0414031a980718387a1)) = box17503_4_gram100_run8 := by decide +kernel

private def box17503_4_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram100_run8.bind (run row17503Orientation.signs 4 0x321064a7927697a1))).map Grid.toRows)
private def box17503_4_gram100_run16 : Option (Grid 11) := box17503_4_gram100_run16Rows.map Grid.ofRows
private theorem box17503_4_gram100_run16_eq : (box17503_4_gram100_run8.bind (run row17503Orientation.signs 4 0x321064a7927697a1)) = box17503_4_gram100_run16 := by decide +kernel

private theorem box17503_4_gram100_run : box17503_4_gram99_left.bind (run row17503Orientation.signs 20 0x321064a7927697a174a172a190a1a0414031a980718387a190a1438121a071a484a174a1a941a041) = box17503_4_gram100_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321064a7927697a174a172a190a1a0414031a980718387a190a1438121a071a484a174a1a941a041 box17503_4_gram100_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321064a7927697a174a172a190a1a0414031a980718387a1 box17503_4_gram100_run8_eq (box17503_4_gram100_run16_eq))

private def box17503_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram100_run16 0 0 8 10 (-183551131428282) false).map Grid.toRows)
private def box17503_4_gram100_left : Option (Grid 11) := box17503_4_gram100_leftRows.map Grid.ofRows
private theorem box17503_4_gram100_left_eq : splitChild? row17503Orientation.signs box17503_4_gram100_run16 0 0 8 10 (-183551131428282) false = box17503_4_gram100_left := by decide +kernel

private def box17503_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram100_run16 0 0 8 10 (-183551131428282) true).map Grid.toRows)
private def box17503_4_gram100_right : Option (Grid 11) := box17503_4_gram100_rightRows.map Grid.ofRows
private theorem box17503_4_gram100_right_eq : splitChild? row17503Orientation.signs box17503_4_gram100_run16 0 0 8 10 (-183551131428282) true = box17503_4_gram100_right := by decide +kernel

private def box17503_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram100_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a98091a84296718387a184a192a190a140a1a081a980))).map Grid.toRows)
private def box17503_4_gram101_run0 : Option (Grid 11) := box17503_4_gram101_run0Rows.map Grid.ofRows
private theorem box17503_4_gram101_run0_eq : (box17503_4_gram100_left.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a98091a84296718387a184a192a190a140a1a081a980)) = box17503_4_gram101_run0 := by decide +kernel

private def box17503_4_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram101_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a98091a84296))).map Grid.toRows)
private def box17503_4_gram101_run8 : Option (Grid 11) := box17503_4_gram101_run8Rows.map Grid.ofRows
private theorem box17503_4_gram101_run8_eq : (box17503_4_gram101_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a0a98091a84296)) = box17503_4_gram101_run8 := by decide +kernel

private def box17503_4_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram101_run8.bind (run row17503Orientation.signs 4 0x21a77296a2858243))).map Grid.toRows)
private def box17503_4_gram101_run16 : Option (Grid 11) := box17503_4_gram101_run16Rows.map Grid.ofRows
private theorem box17503_4_gram101_run16_eq : (box17503_4_gram101_run8.bind (run row17503Orientation.signs 4 0x21a77296a2858243)) = box17503_4_gram101_run16 := by decide +kernel

private theorem box17503_4_gram101_run : box17503_4_gram100_left.bind (run row17503Orientation.signs 20 0x21a77296a285824397a192a1438142a021a0a98091a84296718387a184a192a190a140a1a081a980) = box17503_4_gram101_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a77296a285824397a192a1438142a021a0a98091a84296718387a184a192a190a140a1a081a980 box17503_4_gram101_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a77296a285824397a192a1438142a021a0a98091a84296 box17503_4_gram101_run8_eq (box17503_4_gram101_run16_eq))

def box17503_4_gram101 : Tree 11 := .close 20 0x21a77296a285824397a192a1438142a021a0a98091a84296718387a184a192a190a140a1a081a980
private theorem box17503_4_gram101_checked : box17503_4_gram101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram100_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram101_run (by decide +kernel)

private def box17503_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram100_right.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_4_gram102_run0 : Option (Grid 11) := box17503_4_gram102_run0Rows.map Grid.ofRows
private theorem box17503_4_gram102_run0_eq : (box17503_4_gram100_right.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_4_gram102_run0 := by decide +kernel

private theorem box17503_4_gram102_run : box17503_4_gram100_right.bind (run row17503Orientation.signs 2 0x53a8a385) = box17503_4_gram102_run0 :=
  box17503_4_gram102_run0_eq

private def box17503_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram102_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram102_left : Option (Grid 11) := box17503_4_gram102_leftRows.map Grid.ofRows
private theorem box17503_4_gram102_left_eq : splitChild? row17503Orientation.signs box17503_4_gram102_run0 0 0 1 8 (134340177725078) false = box17503_4_gram102_left := by decide +kernel

private def box17503_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram102_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram102_right : Option (Grid 11) := box17503_4_gram102_rightRows.map Grid.ofRows
private theorem box17503_4_gram102_right_eq : splitChild? row17503Orientation.signs box17503_4_gram102_run0 0 0 1 8 (134340177725078) true = box17503_4_gram102_right := by decide +kernel

private def box17503_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram102_left.bind (run row17503Orientation.signs 8 0x927692a1a2517251a9802180215075a851a850a8518387a1a081))).map Grid.toRows)
private def box17503_4_gram103_run0 : Option (Grid 11) := box17503_4_gram103_run0Rows.map Grid.ofRows
private theorem box17503_4_gram103_run0_eq : (box17503_4_gram102_left.bind (run row17503Orientation.signs 8 0x927692a1a2517251a9802180215075a851a850a8518387a1a081)) = box17503_4_gram103_run0 := by decide +kernel

private def box17503_4_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram103_run0.bind (run row17503Orientation.signs 5 0x927692a1a2517251a980))).map Grid.toRows)
private def box17503_4_gram103_run8 : Option (Grid 11) := box17503_4_gram103_run8Rows.map Grid.ofRows
private theorem box17503_4_gram103_run8_eq : (box17503_4_gram103_run0.bind (run row17503Orientation.signs 5 0x927692a1a2517251a980)) = box17503_4_gram103_run8 := by decide +kernel

private theorem box17503_4_gram103_run : box17503_4_gram102_left.bind (run row17503Orientation.signs 13 0x927692a1a2517251a9802180215075a851a850a8518387a1a081) = box17503_4_gram103_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927692a1a2517251a9802180215075a851a850a8518387a1a081 box17503_4_gram103_run0_eq (box17503_4_gram103_run8_eq)

def box17503_4_gram103 : Tree 11 := .close 13 0x927692a1a2517251a9802180215075a851a850a8518387a1a081
private theorem box17503_4_gram103_checked : box17503_4_gram103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram103_run (by decide +kernel)

private def box17503_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram102_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a04296718387a184a192a140a1a981a0818031))).map Grid.toRows)
private def box17503_4_gram104_run0 : Option (Grid 11) := box17503_4_gram104_run0Rows.map Grid.ofRows
private theorem box17503_4_gram104_run0_eq : (box17503_4_gram102_right.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a04296718387a184a192a140a1a981a0818031)) = box17503_4_gram104_run0 := by decide +kernel

private def box17503_4_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram104_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a04296))).map Grid.toRows)
private def box17503_4_gram104_run8 : Option (Grid 11) := box17503_4_gram104_run8Rows.map Grid.ofRows
private theorem box17503_4_gram104_run8_eq : (box17503_4_gram104_run0.bind (run row17503Orientation.signs 8 0x21a77296a285824397a192a1438142a021a04296)) = box17503_4_gram104_run8 := by decide +kernel

private def box17503_4_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram104_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_4_gram104_run16 : Option (Grid 11) := box17503_4_gram104_run16Rows.map Grid.ofRows
private theorem box17503_4_gram104_run16_eq : (box17503_4_gram104_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_4_gram104_run16 := by decide +kernel

private theorem box17503_4_gram104_run : box17503_4_gram102_right.bind (run row17503Orientation.signs 18 0x21a77296a285824397a192a1438142a021a04296718387a184a192a140a1a981a0818031) = box17503_4_gram104_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a285824397a192a1438142a021a04296718387a184a192a140a1a981a0818031 box17503_4_gram104_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285824397a192a1438142a021a04296 box17503_4_gram104_run8_eq (box17503_4_gram104_run16_eq))

def box17503_4_gram104 : Tree 11 := .close 18 0x21a77296a285824397a192a1438142a021a04296718387a184a192a140a1a981a0818031
private theorem box17503_4_gram104_checked : box17503_4_gram104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram102_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram104_run (by decide +kernel)

def box17503_4_gram102 : Tree 11 := .split 2 0x53a8a385 1 8 (134340177725078) box17503_4_gram103 box17503_4_gram104
private theorem box17503_4_gram102_checked : box17503_4_gram102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram100_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram102_run box17503_4_gram102_left_eq box17503_4_gram102_right_eq box17503_4_gram103_checked box17503_4_gram104_checked

def box17503_4_gram100 : Tree 11 := .split 20 0x321064a7927697a174a172a190a1a0414031a980718387a190a1438121a071a484a174a1a941a041 8 10 (-183551131428282) box17503_4_gram101 box17503_4_gram102
private theorem box17503_4_gram100_checked : box17503_4_gram100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram99_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram100_run box17503_4_gram100_left_eq box17503_4_gram100_right_eq box17503_4_gram101_checked box17503_4_gram102_checked

private def box17503_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram99_right.bind (run row17503Orientation.signs 8 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a94121a091a891a471a4718387a174a1a081))).map Grid.toRows)
private def box17503_4_gram105_run0 : Option (Grid 11) := box17503_4_gram105_run0Rows.map Grid.ofRows
private theorem box17503_4_gram105_run0_eq : (box17503_4_gram99_right.bind (run row17503Orientation.signs 8 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a94121a091a891a471a4718387a174a1a081)) = box17503_4_gram105_run0 := by decide +kernel

private def box17503_4_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram105_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a941))).map Grid.toRows)
private def box17503_4_gram105_run8 : Option (Grid 11) := box17503_4_gram105_run8Rows.map Grid.ofRows
private theorem box17503_4_gram105_run8_eq : (box17503_4_gram105_run0.bind (run row17503Orientation.signs 8 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a941)) = box17503_4_gram105_run8 := by decide +kernel

private def box17503_4_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram105_run8.bind (run row17503Orientation.signs 8 0x21a77296a285718392a1a27182312180))).map Grid.toRows)
private def box17503_4_gram105_run16 : Option (Grid 11) := box17503_4_gram105_run16Rows.map Grid.ofRows
private theorem box17503_4_gram105_run16_eq : (box17503_4_gram105_run8.bind (run row17503Orientation.signs 8 0x21a77296a285718392a1a27182312180)) = box17503_4_gram105_run16 := by decide +kernel

private theorem box17503_4_gram105_run : box17503_4_gram99_right.bind (run row17503Orientation.signs 24 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a94121a091a891a471a4718387a174a1a081) = box17503_4_gram105_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a94121a091a891a471a4718387a174a1a081 box17503_4_gram105_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a941 box17503_4_gram105_run8_eq (box17503_4_gram105_run16_eq))

def box17503_4_gram105 : Tree 11 := .close 24 0x21a77296a285718392a1a2718231218082a5a2713210729697a187a192a1a94121a091a891a471a4718387a174a1a081
private theorem box17503_4_gram105_checked : box17503_4_gram105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram99_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram105_run (by decide +kernel)

def box17503_4_gram99 : Tree 11 := .split 11 0xa04140317483908393814381918487a184a1a0818031 1 10 (81023708771912) box17503_4_gram100 box17503_4_gram105
private theorem box17503_4_gram99_checked : box17503_4_gram99.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram97_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram99_run box17503_4_gram99_left_eq box17503_4_gram99_right_eq box17503_4_gram100_checked box17503_4_gram105_checked

def box17503_4_gram97 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram98 box17503_4_gram99
private theorem box17503_4_gram97_checked : box17503_4_gram97.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram97_run box17503_4_gram97_left_eq box17503_4_gram97_right_eq box17503_4_gram98_checked box17503_4_gram99_checked

private theorem box17503_4_gram106_run : box17503_4_gram96_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram96_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram96_right

private def box17503_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram96_right 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram106_left : Option (Grid 11) := box17503_4_gram106_leftRows.map Grid.ofRows
private theorem box17503_4_gram106_left_eq : splitChild? row17503Orientation.signs box17503_4_gram96_right 0 0 1 8 (121934801418028) false = box17503_4_gram106_left := by decide +kernel

private def box17503_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram96_right 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram106_right : Option (Grid 11) := box17503_4_gram106_rightRows.map Grid.ofRows
private theorem box17503_4_gram106_right_eq : splitChild? row17503Orientation.signs box17503_4_gram96_right 0 0 1 8 (121934801418028) true = box17503_4_gram106_right := by decide +kernel

private def box17503_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram106_left.bind (run row17503Orientation.signs 8 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231a9803210a081a0419041218040818031))).map Grid.toRows)
private def box17503_4_gram107_run0 : Option (Grid 11) := box17503_4_gram107_run0Rows.map Grid.ofRows
private theorem box17503_4_gram107_run0_eq : (box17503_4_gram106_left.bind (run row17503Orientation.signs 8 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231a9803210a081a0419041218040818031)) = box17503_4_gram107_run0 := by decide +kernel

private def box17503_4_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram107_run0.bind (run row17503Orientation.signs 8 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231))).map Grid.toRows)
private def box17503_4_gram107_run8 : Option (Grid 11) := box17503_4_gram107_run8Rows.map Grid.ofRows
private theorem box17503_4_gram107_run8_eq : (box17503_4_gram107_run0.bind (run row17503Orientation.signs 8 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231)) = box17503_4_gram107_run8 := by decide +kernel

private def box17503_4_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram107_run8.bind (run row17503Orientation.signs 8 0xa2102198927682a5a285a082976292a1))).map Grid.toRows)
private def box17503_4_gram107_run16 : Option (Grid 11) := box17503_4_gram107_run16Rows.map Grid.ofRows
private theorem box17503_4_gram107_run16_eq : (box17503_4_gram107_run8.bind (run row17503Orientation.signs 8 0xa2102198927682a5a285a082976292a1)) = box17503_4_gram107_run16 := by decide +kernel

private theorem box17503_4_gram107_run : box17503_4_gram106_left.bind (run row17503Orientation.signs 24 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231a9803210a081a0419041218040818031) = box17503_4_gram107_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231a9803210a081a0419041218040818031 box17503_4_gram107_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231 box17503_4_gram107_run8_eq (box17503_4_gram107_run16_eq))

def box17503_4_gram107 : Tree 11 := .close 24 0xa2102198927682a5a285a082976292a172a182a0a280218082a5a28582a18231a9803210a081a0419041218040818031
private theorem box17503_4_gram107_checked : box17503_4_gram107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram106_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram107_run (by decide +kernel)

private def box17503_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram106_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram108_run0 : Option (Grid 11) := box17503_4_gram108_run0Rows.map Grid.ofRows
private theorem box17503_4_gram108_run0_eq : (box17503_4_gram106_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram108_run0 := by decide +kernel

private theorem box17503_4_gram108_run : box17503_4_gram106_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram108_run0 :=
  box17503_4_gram108_run0_eq

private def box17503_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram108_run0 0 0 1 10 (81023708771912) false).map Grid.toRows)
private def box17503_4_gram108_left : Option (Grid 11) := box17503_4_gram108_leftRows.map Grid.ofRows
private theorem box17503_4_gram108_left_eq : splitChild? row17503Orientation.signs box17503_4_gram108_run0 0 0 1 10 (81023708771912) false = box17503_4_gram108_left := by decide +kernel

private def box17503_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram108_run0 0 0 1 10 (81023708771912) true).map Grid.toRows)
private def box17503_4_gram108_right : Option (Grid 11) := box17503_4_gram108_rightRows.map Grid.ofRows
private theorem box17503_4_gram108_right_eq : splitChild? row17503Orientation.signs box17503_4_gram108_run0 0 0 1 10 (81023708771912) true = box17503_4_gram108_right := by decide +kernel

private def box17503_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram108_left.bind (run row17503Orientation.signs 8 0x518353a8a381a341a0414381408184a1a371))).map Grid.toRows)
private def box17503_4_gram109_run0 : Option (Grid 11) := box17503_4_gram109_run0Rows.map Grid.ofRows
private theorem box17503_4_gram109_run0_eq : (box17503_4_gram108_left.bind (run row17503Orientation.signs 8 0x518353a8a381a341a0414381408184a1a371)) = box17503_4_gram109_run0 := by decide +kernel

private def box17503_4_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram109_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_4_gram109_run8 : Option (Grid 11) := box17503_4_gram109_run8Rows.map Grid.ofRows
private theorem box17503_4_gram109_run8_eq : (box17503_4_gram109_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_4_gram109_run8 := by decide +kernel

private theorem box17503_4_gram109_run : box17503_4_gram108_left.bind (run row17503Orientation.signs 9 0x518353a8a381a341a0414381408184a1a371) = box17503_4_gram109_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x518353a8a381a341a0414381408184a1a371 box17503_4_gram109_run0_eq (box17503_4_gram109_run8_eq)

private def box17503_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram109_run8 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram109_left : Option (Grid 11) := box17503_4_gram109_leftRows.map Grid.ofRows
private theorem box17503_4_gram109_left_eq : splitChild? row17503Orientation.signs box17503_4_gram109_run8 0 0 8 10 (-157919275764190) false = box17503_4_gram109_left := by decide +kernel

private def box17503_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram109_run8 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram109_right : Option (Grid 11) := box17503_4_gram109_rightRows.map Grid.ofRows
private theorem box17503_4_gram109_right_eq : splitChild? row17503Orientation.signs box17503_4_gram109_run8 0 0 8 10 (-157919275764190) true = box17503_4_gram109_right := by decide +kernel

private def box17503_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram109_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a174a1748153a89184748387a184a1a981))).map Grid.toRows)
private def box17503_4_gram110_run0 : Option (Grid 11) := box17503_4_gram110_run0Rows.map Grid.ofRows
private theorem box17503_4_gram110_run0_eq : (box17503_4_gram109_left.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a174a1748153a89184748387a184a1a981)) = box17503_4_gram110_run0 := by decide +kernel

private def box17503_4_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram110_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a1))).map Grid.toRows)
private def box17503_4_gram110_run8 : Option (Grid 11) := box17503_4_gram110_run8Rows.map Grid.ofRows
private theorem box17503_4_gram110_run8_eq : (box17503_4_gram110_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a1)) = box17503_4_gram110_run8 := by decide +kernel

private def box17503_4_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram110_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a2858243725142512130321021a9429692767251))).map Grid.toRows)
private def box17503_4_gram110_run16 : Option (Grid 11) := box17503_4_gram110_run16Rows.map Grid.ofRows
private theorem box17503_4_gram110_run16_eq : (box17503_4_gram110_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a5a2858243725142512130321021a9429692767251)) = box17503_4_gram110_run16 := by decide +kernel

private def box17503_4_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram110_run16.bind (run row17503Orientation.signs 7 0x321021a932a8927682a5a2858243))).map Grid.toRows)
private def box17503_4_gram110_run24 : Option (Grid 11) := box17503_4_gram110_run24Rows.map Grid.ofRows
private theorem box17503_4_gram110_run24_eq : (box17503_4_gram110_run16.bind (run row17503Orientation.signs 7 0x321021a932a8927682a5a2858243)) = box17503_4_gram110_run24 := by decide +kernel

private theorem box17503_4_gram110_run : box17503_4_gram109_left.bind (run row17503Orientation.signs 31 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a174a1748153a89184748387a184a1a981) = box17503_4_gram110_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a174a1748153a89184748387a184a1a981 box17503_4_gram110_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a1 box17503_4_gram110_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a8927682a5a2858243725142512130321021a9429692767251 box17503_4_gram110_run16_eq (box17503_4_gram110_run24_eq)))

def box17503_4_gram110 : Tree 11 := .close 31 0x321021a932a8927682a5a2858243725142512130321021a942969276725175a154a1a371a25151a871a4518397a174a1748153a89184748387a184a1a981
private theorem box17503_4_gram110_checked : box17503_4_gram110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram109_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram110_run (by decide +kernel)

private def box17503_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram109_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a021a0a980a251904151a8918440a1a081))).map Grid.toRows)
private def box17503_4_gram111_run0 : Option (Grid 11) := box17503_4_gram111_run0Rows.map Grid.ofRows
private theorem box17503_4_gram111_run0_eq : (box17503_4_gram109_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a021a0a980a251904151a8918440a1a081)) = box17503_4_gram111_run0 := by decide +kernel

private def box17503_4_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram111_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a0))).map Grid.toRows)
private def box17503_4_gram111_run8 : Option (Grid 11) := box17503_4_gram111_run8Rows.map Grid.ofRows
private theorem box17503_4_gram111_run8_eq : (box17503_4_gram111_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a5a28597a175a182a0)) = box17503_4_gram111_run8 := by decide +kernel

private def box17503_4_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram111_run8.bind (run row17503Orientation.signs 2 0x321021a9))).map Grid.toRows)
private def box17503_4_gram111_run16 : Option (Grid 11) := box17503_4_gram111_run16Rows.map Grid.ofRows
private theorem box17503_4_gram111_run16_eq : (box17503_4_gram111_run8.bind (run row17503Orientation.signs 2 0x321021a9)) = box17503_4_gram111_run16 := by decide +kernel

private theorem box17503_4_gram111_run : box17503_4_gram109_right.bind (run row17503Orientation.signs 18 0x321021a932a8927682a572a5a28597a175a182a021a0a980a251904151a8918440a1a081) = box17503_4_gram111_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321021a932a8927682a572a5a28597a175a182a021a0a980a251904151a8918440a1a081 box17503_4_gram111_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321021a932a8927682a572a5a28597a175a182a0 box17503_4_gram111_run8_eq (box17503_4_gram111_run16_eq))

def box17503_4_gram111 : Tree 11 := .close 18 0x321021a932a8927682a572a5a28597a175a182a021a0a980a251904151a8918440a1a081
private theorem box17503_4_gram111_checked : box17503_4_gram111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram109_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram111_run (by decide +kernel)

def box17503_4_gram109 : Tree 11 := .split 9 0x518353a8a381a341a0414381408184a1a371 8 10 (-157919275764190) box17503_4_gram110 box17503_4_gram111
private theorem box17503_4_gram109_checked : box17503_4_gram109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram108_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram109_run box17503_4_gram109_left_eq box17503_4_gram109_right_eq box17503_4_gram110_checked box17503_4_gram111_checked

private def box17503_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram108_right.bind (run row17503Orientation.signs 4 0xa385a98175a891a4))).map Grid.toRows)
private def box17503_4_gram112_run0 : Option (Grid 11) := box17503_4_gram112_run0Rows.map Grid.ofRows
private theorem box17503_4_gram112_run0_eq : (box17503_4_gram108_right.bind (run row17503Orientation.signs 4 0xa385a98175a891a4)) = box17503_4_gram112_run0 := by decide +kernel

private theorem box17503_4_gram112_run : box17503_4_gram108_right.bind (run row17503Orientation.signs 4 0xa385a98175a891a4) = box17503_4_gram112_run0 :=
  box17503_4_gram112_run0_eq

private def box17503_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram112_run0 0 0 8 10 (-157919275764190) false).map Grid.toRows)
private def box17503_4_gram112_left : Option (Grid 11) := box17503_4_gram112_leftRows.map Grid.ofRows
private theorem box17503_4_gram112_left_eq : splitChild? row17503Orientation.signs box17503_4_gram112_run0 0 0 8 10 (-157919275764190) false = box17503_4_gram112_left := by decide +kernel

private def box17503_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram112_run0 0 0 8 10 (-157919275764190) true).map Grid.toRows)
private def box17503_4_gram112_right : Option (Grid 11) := box17503_4_gram112_rightRows.map Grid.ofRows
private theorem box17503_4_gram112_right_eq : splitChild? row17503Orientation.signs box17503_4_gram112_run0 0 0 8 10 (-157919275764190) true = box17503_4_gram112_right := by decide +kernel

private def box17503_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram112_left.bind (run row17503Orientation.signs 8 0xa041403153a8a38590839381438191a884a1))).map Grid.toRows)
private def box17503_4_gram113_run0 : Option (Grid 11) := box17503_4_gram113_run0Rows.map Grid.ofRows
private theorem box17503_4_gram113_run0_eq : (box17503_4_gram112_left.bind (run row17503Orientation.signs 8 0xa041403153a8a38590839381438191a884a1)) = box17503_4_gram113_run0 := by decide +kernel

private def box17503_4_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram113_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_4_gram113_run8 : Option (Grid 11) := box17503_4_gram113_run8Rows.map Grid.ofRows
private theorem box17503_4_gram113_run8_eq : (box17503_4_gram113_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_4_gram113_run8 := by decide +kernel

private theorem box17503_4_gram113_run : box17503_4_gram112_left.bind (run row17503Orientation.signs 9 0xa041403153a8a38590839381438191a884a1) = box17503_4_gram113_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa041403153a8a38590839381438191a884a1 box17503_4_gram113_run0_eq (box17503_4_gram113_run8_eq)

private def box17503_4_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram113_run8 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram113_left : Option (Grid 11) := box17503_4_gram113_leftRows.map Grid.ofRows
private theorem box17503_4_gram113_left_eq : splitChild? row17503Orientation.signs box17503_4_gram113_run8 0 0 1 8 (134340177725078) false = box17503_4_gram113_left := by decide +kernel

private def box17503_4_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram113_run8 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram113_right : Option (Grid 11) := box17503_4_gram113_rightRows.map Grid.ofRows
private theorem box17503_4_gram113_right_eq : splitChild? row17503Orientation.signs box17503_4_gram113_run8 0 0 1 8 (134340177725078) true = box17503_4_gram113_right := by decide +kernel

private def box17503_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram113_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980218051a8518390a1a981a0818031))).map Grid.toRows)
private def box17503_4_gram114_run0 : Option (Grid 11) := box17503_4_gram114_run0Rows.map Grid.ofRows
private theorem box17503_4_gram114_run0_eq : (box17503_4_gram113_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a980218051a8518390a1a981a0818031)) = box17503_4_gram114_run0 := by decide +kernel

private def box17503_4_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram114_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251))).map Grid.toRows)
private def box17503_4_gram114_run8 : Option (Grid 11) := box17503_4_gram114_run8Rows.map Grid.ofRows
private theorem box17503_4_gram114_run8_eq : (box17503_4_gram114_run0.bind (run row17503Orientation.signs 5 0x927697a192a172a1a251)) = box17503_4_gram114_run8 := by decide +kernel

private theorem box17503_4_gram114_run : box17503_4_gram113_left.bind (run row17503Orientation.signs 13 0x927697a192a172a1a251a980218051a8518390a1a981a0818031) = box17503_4_gram114_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x927697a192a172a1a251a980218051a8518390a1a981a0818031 box17503_4_gram114_run0_eq (box17503_4_gram114_run8_eq)

def box17503_4_gram114 : Tree 11 := .close 13 0x927697a192a172a1a251a980218051a8518390a1a981a0818031
private theorem box17503_4_gram114_checked : box17503_4_gram114.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram113_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram114_run (by decide +kernel)

private def box17503_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram113_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321097a1a94121a091a8718387a1a0818031))).map Grid.toRows)
private def box17503_4_gram115_run0 : Option (Grid 11) := box17503_4_gram115_run0Rows.map Grid.ofRows
private theorem box17503_4_gram115_run0_eq : (box17503_4_gram113_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a182312180321097a1a94121a091a8718387a1a0818031)) = box17503_4_gram115_run0 := by decide +kernel

private def box17503_4_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram115_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121803210))).map Grid.toRows)
private def box17503_4_gram115_run8 : Option (Grid 11) := box17503_4_gram115_run8Rows.map Grid.ofRows
private theorem box17503_4_gram115_run8_eq : (box17503_4_gram115_run0.bind (run row17503Orientation.signs 7 0x21a77296a28592a1823121803210)) = box17503_4_gram115_run8 := by decide +kernel

private theorem box17503_4_gram115_run : box17503_4_gram113_right.bind (run row17503Orientation.signs 15 0x21a77296a28592a182312180321097a1a94121a091a8718387a1a0818031) = box17503_4_gram115_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x21a77296a28592a182312180321097a1a94121a091a8718387a1a0818031 box17503_4_gram115_run0_eq (box17503_4_gram115_run8_eq)

def box17503_4_gram115 : Tree 11 := .close 15 0x21a77296a28592a182312180321097a1a94121a091a8718387a1a0818031
private theorem box17503_4_gram115_checked : box17503_4_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram113_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram115_run (by decide +kernel)

def box17503_4_gram113 : Tree 11 := .split 9 0xa041403153a8a38590839381438191a884a1 1 8 (134340177725078) box17503_4_gram114 box17503_4_gram115
private theorem box17503_4_gram113_checked : box17503_4_gram113.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram112_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram113_run box17503_4_gram113_left_eq box17503_4_gram113_right_eq box17503_4_gram114_checked box17503_4_gram115_checked

private def box17503_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram112_right.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a14381a081a03153a851a8918484a1a381))).map Grid.toRows)
private def box17503_4_gram116_run0 : Option (Grid 11) := box17503_4_gram116_run0Rows.map Grid.ofRows
private theorem box17503_4_gram116_run0_eq : (box17503_4_gram112_right.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a14381a081a03153a851a8918484a1a381)) = box17503_4_gram116_run0 := by decide +kernel

private def box17503_4_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram116_run0.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a1))).map Grid.toRows)
private def box17503_4_gram116_run8 : Option (Grid 11) := box17503_4_gram116_run8Rows.map Grid.ofRows
private theorem box17503_4_gram116_run8_eq : (box17503_4_gram116_run0.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a1)) = box17503_4_gram116_run8 := by decide +kernel

private def box17503_4_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram116_run8.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1))).map Grid.toRows)
private def box17503_4_gram116_run16 : Option (Grid 11) := box17503_4_gram116_run16Rows.map Grid.ofRows
private theorem box17503_4_gram116_run16_eq : (box17503_4_gram116_run8.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1)) = box17503_4_gram116_run16 := by decide +kernel

private def box17503_4_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram116_run16.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a4))).map Grid.toRows)
private def box17503_4_gram116_run24 : Option (Grid 11) := box17503_4_gram116_run24Rows.map Grid.ofRows
private theorem box17503_4_gram116_run24_eq : (box17503_4_gram116_run16.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a4)) = box17503_4_gram116_run24 := by decide +kernel

private def box17503_4_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram116_run24.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a0428042969276))).map Grid.toRows)
private def box17503_4_gram116_run32 : Option (Grid 11) := box17503_4_gram116_run32Rows.map Grid.ofRows
private theorem box17503_4_gram116_run32_eq : (box17503_4_gram116_run24.bind (run row17503Orientation.signs 8 0xa210a28521949183a0829342a25182a021a0428042969276)) = box17503_4_gram116_run32 := by decide +kernel

private def box17503_4_gram116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram116_run32.bind (run row17503Orientation.signs 4 0xa210a28521949183))).map Grid.toRows)
private def box17503_4_gram116_run40 : Option (Grid 11) := box17503_4_gram116_run40Rows.map Grid.ofRows
private theorem box17503_4_gram116_run40_eq : (box17503_4_gram116_run32.bind (run row17503Orientation.signs 4 0xa210a28521949183)) = box17503_4_gram116_run40 := by decide +kernel

private theorem box17503_4_gram116_run : box17503_4_gram112_right.bind (run row17503Orientation.signs 44 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a14381a081a03153a851a8918484a1a381) = box17503_4_gram116_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a14381a081a03153a851a8918484a1a381 box17503_4_gram116_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a1 box17503_4_gram116_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1 box17503_4_gram116_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a4 box17503_4_gram116_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa210a28521949183a0829342a25182a021a0428042969276 box17503_4_gram116_run32_eq (box17503_4_gram116_run40_eq)))))

def box17503_4_gram116 : Tree 11 := .close 44 0xa210a28521949183a0829342a25182a021a042804296927692a142a1a2517251425121a082a597a475a174a1a25121a064a771a474a154a1a25151a8745375a154a1512050a840a14381a081a03153a851a8918484a1a381
private theorem box17503_4_gram116_checked : box17503_4_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram112_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram116_run (by decide +kernel)

def box17503_4_gram112 : Tree 11 := .split 4 0xa385a98175a891a4 8 10 (-157919275764190) box17503_4_gram113 box17503_4_gram116
private theorem box17503_4_gram112_checked : box17503_4_gram112.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram108_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram112_run box17503_4_gram112_left_eq box17503_4_gram112_right_eq box17503_4_gram113_checked box17503_4_gram116_checked

def box17503_4_gram108 : Tree 11 := .split 1 0x8031 1 10 (81023708771912) box17503_4_gram109 box17503_4_gram112
private theorem box17503_4_gram108_checked : box17503_4_gram108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram106_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram108_run box17503_4_gram108_left_eq box17503_4_gram108_right_eq box17503_4_gram109_checked box17503_4_gram112_checked

def box17503_4_gram106 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram107 box17503_4_gram108
private theorem box17503_4_gram106_checked : box17503_4_gram106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram106_run box17503_4_gram106_left_eq box17503_4_gram106_right_eq box17503_4_gram107_checked box17503_4_gram108_checked

def box17503_4_gram96 : Tree 11 := .split 1 0x84a1 8 10 (-170735203596236) box17503_4_gram97 box17503_4_gram106
private theorem box17503_4_gram96_checked : box17503_4_gram96.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram82_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram96_run box17503_4_gram96_left_eq box17503_4_gram96_right_eq box17503_4_gram97_checked box17503_4_gram106_checked

def box17503_4_gram82 : Tree 11 := .split 0 0x0 1 10 (68207780939866) box17503_4_gram83 box17503_4_gram96
theorem box17503_4_gram82_checked : box17503_4_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram81_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram82_run box17503_4_gram82_left_eq box17503_4_gram82_right_eq box17503_4_gram83_checked box17503_4_gram96_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

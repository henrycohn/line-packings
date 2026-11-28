module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.Bounds

/-! # Gram checks for row 27758 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_8_gram1_run : box27758_8_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram0_left

private def box27758_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram0_left 0 0 1 9 (129366020148848) false).map Grid.toRows)
private def box27758_8_gram1_left : Option (Grid 12) := box27758_8_gram1_leftRows.map Grid.ofRows
private theorem box27758_8_gram1_left_eq : splitChild? row27758Orientation.signs box27758_8_gram0_left 0 0 1 9 (129366020148848) false = box27758_8_gram1_left := by decide +kernel

private def box27758_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram0_left 0 0 1 9 (129366020148848) true).map Grid.toRows)
private def box27758_8_gram1_right : Option (Grid 12) := box27758_8_gram1_rightRows.map Grid.ofRows
private theorem box27758_8_gram1_right_eq : splitChild? row27758Orientation.signs box27758_8_gram0_left 0 0 1 9 (129366020148848) true = box27758_8_gram1_right := by decide +kernel

private def box27758_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram1_left.bind (run row27758Orientation.signs 9 0x905395409053954076949053439150919741))).map Grid.toRows)
private def box27758_8_gram2_run0 : Option (Grid 12) := box27758_8_gram2_run0Rows.map Grid.ofRows
private theorem box27758_8_gram2_run0_eq : (box27758_8_gram1_left.bind (run row27758Orientation.signs 9 0x905395409053954076949053439150919741)) = box27758_8_gram2_run0 := by decide +kernel

private theorem box27758_8_gram2_run : box27758_8_gram1_left.bind (run row27758Orientation.signs 9 0x905395409053954076949053439150919741) = box27758_8_gram2_run0 :=
  box27758_8_gram2_run0_eq

private def box27758_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram2_run0 0 0 4 6 (-161973164625162) false).map Grid.toRows)
private def box27758_8_gram2_left : Option (Grid 12) := box27758_8_gram2_leftRows.map Grid.ofRows
private theorem box27758_8_gram2_left_eq : splitChild? row27758Orientation.signs box27758_8_gram2_run0 0 0 4 6 (-161973164625162) false = box27758_8_gram2_left := by decide +kernel

private def box27758_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram2_run0 0 0 4 6 (-161973164625162) true).map Grid.toRows)
private def box27758_8_gram2_right : Option (Grid 12) := box27758_8_gram2_rightRows.map Grid.ofRows
private theorem box27758_8_gram2_right_eq : splitChild? row27758Orientation.signs box27758_8_gram2_run0 0 0 4 6 (-161973164625162) true = box27758_8_gram2_right := by decide +kernel

private def box27758_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram2_left.bind (run row27758Orientation.signs 10 0x5074706275914031609543657694659460949764))).map Grid.toRows)
private def box27758_8_gram3_run0 : Option (Grid 12) := box27758_8_gram3_run0Rows.map Grid.ofRows
private theorem box27758_8_gram3_run0_eq : (box27758_8_gram2_left.bind (run row27758Orientation.signs 10 0x5074706275914031609543657694659460949764)) = box27758_8_gram3_run0 := by decide +kernel

private theorem box27758_8_gram3_run : box27758_8_gram2_left.bind (run row27758Orientation.signs 10 0x5074706275914031609543657694659460949764) = box27758_8_gram3_run0 :=
  box27758_8_gram3_run0_eq

def box27758_8_gram3 : Tree 12 := .close 10 0x5074706275914031609543657694659460949764
private theorem box27758_8_gram3_checked : box27758_8_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram3_run (by decide +kernel)

private def box27758_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram2_right.bind (run row27758Orientation.signs 32 0x76947194619491746174976490537062509197417620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694719460949174976470549053607270625091974195407620769491749764705460729741759076207194917497647054607275907620976470546072759076209764705460727590762097647054706275917620976460727620705470627591769460949764))).map Grid.toRows)
private def box27758_8_gram4_run0 : Option (Grid 12) := box27758_8_gram4_run0Rows.map Grid.ofRows
private theorem box27758_8_gram4_run0_eq : (box27758_8_gram2_right.bind (run row27758Orientation.signs 32 0x76947194619491746174976490537062509197417620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694719460949174976470549053607270625091974195407620769491749764705460729741759076207194917497647054607275907620976470546072759076209764705460727590762097647054706275917620976460727620705470627591769460949764)) = box27758_8_gram4_run0 := by decide +kernel

private def box27758_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram4_run0.bind (run row27758Orientation.signs 32 0x769471946194917461749764905370625091974176207694719460949174976470549053607270625091974195407620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694917497647054607297417590))).map Grid.toRows)
private def box27758_8_gram4_run32 : Option (Grid 12) := box27758_8_gram4_run32Rows.map Grid.ofRows
private theorem box27758_8_gram4_run32_eq : (box27758_8_gram4_run0.bind (run row27758Orientation.signs 32 0x769471946194917461749764905370625091974176207694719460949174976470549053607270625091974195407620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694917497647054607297417590)) = box27758_8_gram4_run32 := by decide +kernel

private def box27758_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram4_run32.bind (run row27758Orientation.signs 25 0x7694719461949174617497649053706250919741762076947194609491749764705490536072706250919741954076207694))).map Grid.toRows)
private def box27758_8_gram4_run64 : Option (Grid 12) := box27758_8_gram4_run64Rows.map Grid.ofRows
private theorem box27758_8_gram4_run64_eq : (box27758_8_gram4_run32.bind (run row27758Orientation.signs 25 0x7694719461949174617497649053706250919741762076947194609491749764705490536072706250919741954076207694)) = box27758_8_gram4_run64 := by decide +kernel

private theorem box27758_8_gram4_run : box27758_8_gram2_right.bind (run row27758Orientation.signs 89 0x76947194619491746174976490537062509197417620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694719460949174976470549053607270625091974195407620769491749764705460729741759076207194917497647054607275907620976470546072759076209764705460727590762097647054706275917620976460727620705470627591769460949764) = box27758_8_gram4_run64 :=
  run_from_eq row27758Orientation.signs 32 57 0x76947194619491746174976490537062509197417620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694719460949174976470549053607270625091974195407620769491749764705460729741759076207194917497647054607275907620976470546072759076209764705460727590762097647054706275917620976460727620705470627591769460949764 box27758_8_gram4_run0_eq (run_from_eq row27758Orientation.signs 32 25 0x769471946194917461749764905370625091974176207694719460949174976470549053607270625091974195407620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694917497647054607297417590 box27758_8_gram4_run32_eq (box27758_8_gram4_run64_eq))

private def box27758_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram4_run64 0 0 1 9 (103357539834054) false).map Grid.toRows)
private def box27758_8_gram4_left : Option (Grid 12) := box27758_8_gram4_leftRows.map Grid.ofRows
private theorem box27758_8_gram4_left_eq : splitChild? row27758Orientation.signs box27758_8_gram4_run64 0 0 1 9 (103357539834054) false = box27758_8_gram4_left := by decide +kernel

private def box27758_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram4_run64 0 0 1 9 (103357539834054) true).map Grid.toRows)
private def box27758_8_gram4_right : Option (Grid 12) := box27758_8_gram4_rightRows.map Grid.ofRows
private theorem box27758_8_gram4_right_eq : splitChild? row27758Orientation.signs box27758_8_gram4_run64 0 0 1 9 (103357539834054) true = box27758_8_gram4_right := by decide +kernel

private def box27758_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram4_left.bind (run row27758Orientation.signs 5 0x70627691709171909710))).map Grid.toRows)
private def box27758_8_gram5_run0 : Option (Grid 12) := box27758_8_gram5_run0Rows.map Grid.ofRows
private theorem box27758_8_gram5_run0_eq : (box27758_8_gram4_left.bind (run row27758Orientation.signs 5 0x70627691709171909710)) = box27758_8_gram5_run0 := by decide +kernel

private theorem box27758_8_gram5_run : box27758_8_gram4_left.bind (run row27758Orientation.signs 5 0x70627691709171909710) = box27758_8_gram5_run0 :=
  box27758_8_gram5_run0_eq

def box27758_8_gram5 : Tree 12 := .close 5 0x70627691709171909710
private theorem box27758_8_gram5_checked : box27758_8_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram5_run (by decide +kernel)

private def box27758_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram4_right.bind (run row27758Orientation.signs 4 0x4096607270919031))).map Grid.toRows)
private def box27758_8_gram6_run0 : Option (Grid 12) := box27758_8_gram6_run0Rows.map Grid.ofRows
private theorem box27758_8_gram6_run0_eq : (box27758_8_gram4_right.bind (run row27758Orientation.signs 4 0x4096607270919031)) = box27758_8_gram6_run0 := by decide +kernel

private theorem box27758_8_gram6_run : box27758_8_gram4_right.bind (run row27758Orientation.signs 4 0x4096607270919031) = box27758_8_gram6_run0 :=
  box27758_8_gram6_run0_eq

def box27758_8_gram6 : Tree 12 := .close 4 0x4096607270919031
private theorem box27758_8_gram6_checked : box27758_8_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram6_run (by decide +kernel)

def box27758_8_gram4 : Tree 12 := .split 89 0x76947194619491746174976490537062509197417620769471946094917497647054905360727062509197419540762076947194609491749764705490536072706250919741954076207694719460949174976470549053607270625091974195407620769491749764705460729741759076207194917497647054607275907620976470546072759076209764705460727590762097647054706275917620976460727620705470627591769460949764 1 9 (103357539834054) box27758_8_gram5 box27758_8_gram6
private theorem box27758_8_gram4_checked : box27758_8_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram4_run box27758_8_gram4_left_eq box27758_8_gram4_right_eq box27758_8_gram5_checked box27758_8_gram6_checked

def box27758_8_gram2 : Tree 12 := .split 9 0x905395409053954076949053439150919741 4 6 (-161973164625162) box27758_8_gram3 box27758_8_gram4
private theorem box27758_8_gram2_checked : box27758_8_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram2_run box27758_8_gram2_left_eq box27758_8_gram2_right_eq box27758_8_gram3_checked box27758_8_gram4_checked

private theorem box27758_8_gram7_run : box27758_8_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram1_right

private def box27758_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram1_right 0 0 4 6 (-161973164625162) false).map Grid.toRows)
private def box27758_8_gram7_left : Option (Grid 12) := box27758_8_gram7_leftRows.map Grid.ofRows
private theorem box27758_8_gram7_left_eq : splitChild? row27758Orientation.signs box27758_8_gram1_right 0 0 4 6 (-161973164625162) false = box27758_8_gram7_left := by decide +kernel

private def box27758_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram1_right 0 0 4 6 (-161973164625162) true).map Grid.toRows)
private def box27758_8_gram7_right : Option (Grid 12) := box27758_8_gram7_rightRows.map Grid.ofRows
private theorem box27758_8_gram7_right_eq : splitChild? row27758Orientation.signs box27758_8_gram1_right 0 0 4 6 (-161973164625162) true = box27758_8_gram7_right := by decide +kernel

private def box27758_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594))).map Grid.toRows)
private def box27758_8_gram8_run0 : Option (Grid 12) := box27758_8_gram8_run0Rows.map Grid.ofRows
private theorem box27758_8_gram8_run0_eq : (box27758_8_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594)) = box27758_8_gram8_run0 := by decide +kernel

private theorem box27758_8_gram8_run : box27758_8_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594) = box27758_8_gram8_run0 :=
  box27758_8_gram8_run0_eq

private def box27758_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram8_run0 0 0 1 9 (168239413224878) false).map Grid.toRows)
private def box27758_8_gram8_left : Option (Grid 12) := box27758_8_gram8_leftRows.map Grid.ofRows
private theorem box27758_8_gram8_left_eq : splitChild? row27758Orientation.signs box27758_8_gram8_run0 0 0 1 9 (168239413224878) false = box27758_8_gram8_left := by decide +kernel

private def box27758_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram8_run0 0 0 1 9 (168239413224878) true).map Grid.toRows)
private def box27758_8_gram8_right : Option (Grid 12) := box27758_8_gram8_rightRows.map Grid.ofRows
private theorem box27758_8_gram8_right_eq : splitChild? row27758Orientation.signs box27758_8_gram8_run0 0 0 1 9 (168239413224878) true = box27758_8_gram8_right := by decide +kernel

private def box27758_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541))).map Grid.toRows)
private def box27758_8_gram9_run0 : Option (Grid 12) := box27758_8_gram9_run0Rows.map Grid.ofRows
private theorem box27758_8_gram9_run0_eq : (box27758_8_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541)) = box27758_8_gram9_run0 := by decide +kernel

private theorem box27758_8_gram9_run : box27758_8_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541) = box27758_8_gram9_run0 :=
  box27758_8_gram9_run0_eq

def box27758_8_gram9 : Tree 12 := .close 14 0x85bab563b6715361a841854163956195b1a465946194a18481939541
private theorem box27758_8_gram9_checked : box27758_8_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram9_run (by decide +kernel)

private def box27758_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram8_right.bind (run row27758Orientation.signs 27 0x85bab5747540b4a875845074706287406094758470624081a84185415041849070814081874180318490609481938093804343919031))).map Grid.toRows)
private def box27758_8_gram10_run0 : Option (Grid 12) := box27758_8_gram10_run0Rows.map Grid.ofRows
private theorem box27758_8_gram10_run0_eq : (box27758_8_gram8_right.bind (run row27758Orientation.signs 27 0x85bab5747540b4a875845074706287406094758470624081a84185415041849070814081874180318490609481938093804343919031)) = box27758_8_gram10_run0 := by decide +kernel

private theorem box27758_8_gram10_run : box27758_8_gram8_right.bind (run row27758Orientation.signs 27 0x85bab5747540b4a875845074706287406094758470624081a84185415041849070814081874180318490609481938093804343919031) = box27758_8_gram10_run0 :=
  box27758_8_gram10_run0_eq

def box27758_8_gram10 : Tree 12 := .close 27 0x85bab5747540b4a875845074706287406094758470624081a84185415041849070814081874180318490609481938093804343919031
private theorem box27758_8_gram10_checked : box27758_8_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram10_run (by decide +kernel)

def box27758_8_gram8 : Tree 12 := .split 4 0xa154a46576946594 1 9 (168239413224878) box27758_8_gram9 box27758_8_gram10
private theorem box27758_8_gram8_checked : box27758_8_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram8_run box27758_8_gram8_left_eq box27758_8_gram8_right_eq box27758_8_gram9_checked box27758_8_gram10_checked

private theorem box27758_8_gram11_run : box27758_8_gram7_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram7_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram7_right

private def box27758_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram7_right 0 0 1 9 (168239413224878) false).map Grid.toRows)
private def box27758_8_gram11_left : Option (Grid 12) := box27758_8_gram11_leftRows.map Grid.ofRows
private theorem box27758_8_gram11_left_eq : splitChild? row27758Orientation.signs box27758_8_gram7_right 0 0 1 9 (168239413224878) false = box27758_8_gram11_left := by decide +kernel

private def box27758_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram7_right 0 0 1 9 (168239413224878) true).map Grid.toRows)
private def box27758_8_gram11_right : Option (Grid 12) := box27758_8_gram11_rightRows.map Grid.ofRows
private theorem box27758_8_gram11_right_eq : splitChild? row27758Orientation.signs box27758_8_gram7_right 0 0 1 9 (168239413224878) true = box27758_8_gram11_right := by decide +kernel

private def box27758_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram11_left.bind (run row27758Orientation.signs 9 0x403143817081874181938043439180919031))).map Grid.toRows)
private def box27758_8_gram12_run0 : Option (Grid 12) := box27758_8_gram12_run0Rows.map Grid.ofRows
private theorem box27758_8_gram12_run0_eq : (box27758_8_gram11_left.bind (run row27758Orientation.signs 9 0x403143817081874181938043439180919031)) = box27758_8_gram12_run0 := by decide +kernel

private theorem box27758_8_gram12_run : box27758_8_gram11_left.bind (run row27758Orientation.signs 9 0x403143817081874181938043439180919031) = box27758_8_gram12_run0 :=
  box27758_8_gram12_run0_eq

private def box27758_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram12_run0 0 0 4 6 (-139403343787289) false).map Grid.toRows)
private def box27758_8_gram12_left : Option (Grid 12) := box27758_8_gram12_leftRows.map Grid.ofRows
private theorem box27758_8_gram12_left_eq : splitChild? row27758Orientation.signs box27758_8_gram12_run0 0 0 4 6 (-139403343787289) false = box27758_8_gram12_left := by decide +kernel

private def box27758_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram12_run0 0 0 4 6 (-139403343787289) true).map Grid.toRows)
private def box27758_8_gram12_right : Option (Grid 12) := box27758_8_gram12_rightRows.map Grid.ofRows
private theorem box27758_8_gram12_right_eq : splitChild? row27758Orientation.signs box27758_8_gram12_run0 0 0 4 6 (-139403343787289) true = box27758_8_gram12_right := by decide +kernel

private def box27758_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram12_left.bind (run row27758Orientation.signs 8 0x70629740607270627641619460949764))).map Grid.toRows)
private def box27758_8_gram13_run0 : Option (Grid 12) := box27758_8_gram13_run0Rows.map Grid.ofRows
private theorem box27758_8_gram13_run0_eq : (box27758_8_gram12_left.bind (run row27758Orientation.signs 8 0x70629740607270627641619460949764)) = box27758_8_gram13_run0 := by decide +kernel

private theorem box27758_8_gram13_run : box27758_8_gram12_left.bind (run row27758Orientation.signs 8 0x70629740607270627641619460949764) = box27758_8_gram13_run0 :=
  box27758_8_gram13_run0_eq

private def box27758_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram13_run0 0 0 1 9 (148802716686863) false).map Grid.toRows)
private def box27758_8_gram13_left : Option (Grid 12) := box27758_8_gram13_leftRows.map Grid.ofRows
private theorem box27758_8_gram13_left_eq : splitChild? row27758Orientation.signs box27758_8_gram13_run0 0 0 1 9 (148802716686863) false = box27758_8_gram13_left := by decide +kernel

private def box27758_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram13_run0 0 0 1 9 (148802716686863) true).map Grid.toRows)
private def box27758_8_gram13_right : Option (Grid 12) := box27758_8_gram13_rightRows.map Grid.ofRows
private theorem box27758_8_gram13_right_eq : splitChild? row27758Orientation.signs box27758_8_gram13_run0 0 0 1 9 (148802716686863) true = box27758_8_gram13_right := by decide +kernel

private def box27758_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram13_left.bind (run row27758Orientation.signs 8 0x40966094607270919741903171909710))).map Grid.toRows)
private def box27758_8_gram14_run0 : Option (Grid 12) := box27758_8_gram14_run0Rows.map Grid.ofRows
private theorem box27758_8_gram14_run0_eq : (box27758_8_gram13_left.bind (run row27758Orientation.signs 8 0x40966094607270919741903171909710)) = box27758_8_gram14_run0 := by decide +kernel

private theorem box27758_8_gram14_run : box27758_8_gram13_left.bind (run row27758Orientation.signs 8 0x40966094607270919741903171909710) = box27758_8_gram14_run0 :=
  box27758_8_gram14_run0_eq

def box27758_8_gram14 : Tree 12 := .close 8 0x40966094607270919741903171909710
private theorem box27758_8_gram14_checked : box27758_8_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram14_run (by decide +kernel)

private def box27758_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram13_right.bind (run row27758Orientation.signs 17 0x60949064607270814081874176418031849071808710619481938043439170919031))).map Grid.toRows)
private def box27758_8_gram15_run0 : Option (Grid 12) := box27758_8_gram15_run0Rows.map Grid.ofRows
private theorem box27758_8_gram15_run0_eq : (box27758_8_gram13_right.bind (run row27758Orientation.signs 17 0x60949064607270814081874176418031849071808710619481938043439170919031)) = box27758_8_gram15_run0 := by decide +kernel

private theorem box27758_8_gram15_run : box27758_8_gram13_right.bind (run row27758Orientation.signs 17 0x60949064607270814081874176418031849071808710619481938043439170919031) = box27758_8_gram15_run0 :=
  box27758_8_gram15_run0_eq

def box27758_8_gram15 : Tree 12 := .close 17 0x60949064607270814081874176418031849071808710619481938043439170919031
private theorem box27758_8_gram15_checked : box27758_8_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram15_run (by decide +kernel)

def box27758_8_gram13 : Tree 12 := .split 8 0x70629740607270627641619460949764 1 9 (148802716686863) box27758_8_gram14 box27758_8_gram15
private theorem box27758_8_gram13_checked : box27758_8_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram13_run box27758_8_gram13_left_eq box27758_8_gram13_right_eq box27758_8_gram14_checked box27758_8_gram15_checked

private theorem box27758_8_gram16_run : box27758_8_gram12_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram12_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram12_right

private def box27758_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram12_right 0 0 1 9 (148802716686863) false).map Grid.toRows)
private def box27758_8_gram16_left : Option (Grid 12) := box27758_8_gram16_leftRows.map Grid.ofRows
private theorem box27758_8_gram16_left_eq : splitChild? row27758Orientation.signs box27758_8_gram12_right 0 0 1 9 (148802716686863) false = box27758_8_gram16_left := by decide +kernel

private def box27758_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram12_right 0 0 1 9 (148802716686863) true).map Grid.toRows)
private def box27758_8_gram16_right : Option (Grid 12) := box27758_8_gram16_rightRows.map Grid.ofRows
private theorem box27758_8_gram16_right_eq : splitChild? row27758Orientation.signs box27758_8_gram12_right 0 0 1 9 (148802716686863) true = box27758_8_gram16_right := by decide +kernel

private def box27758_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram16_left.bind (run row27758Orientation.signs 29 0x40966072708190718071974187417641971087107194617497647062762060946072706270818741764180314031619460948193804343919031))).map Grid.toRows)
private def box27758_8_gram17_run0 : Option (Grid 12) := box27758_8_gram17_run0Rows.map Grid.ofRows
private theorem box27758_8_gram17_run0_eq : (box27758_8_gram16_left.bind (run row27758Orientation.signs 29 0x40966072708190718071974187417641971087107194617497647062762060946072706270818741764180314031619460948193804343919031)) = box27758_8_gram17_run0 := by decide +kernel

private theorem box27758_8_gram17_run : box27758_8_gram16_left.bind (run row27758Orientation.signs 29 0x40966072708190718071974187417641971087107194617497647062762060946072706270818741764180314031619460948193804343919031) = box27758_8_gram17_run0 :=
  box27758_8_gram17_run0_eq

def box27758_8_gram17 : Tree 12 := .close 29 0x40966072708190718071974187417641971087107194617497647062762060946072706270818741764180314031619460948193804343919031
private theorem box27758_8_gram17_checked : box27758_8_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram17_run (by decide +kernel)

private def box27758_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram16_right.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984b184b08382618490b48021608230b3986094b9844081326153418490b48021606094b0838643b072438170814081803184906594619481938043439195419031))).map Grid.toRows)
private def box27758_8_gram18_run0 : Option (Grid 12) := box27758_8_gram18_run0Rows.map Grid.ofRows
private theorem box27758_8_gram18_run0_eq : (box27758_8_gram16_right.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984b184b08382618490b48021608230b3986094b9844081326153418490b48021606094b0838643b072438170814081803184906594619481938043439195419031)) = box27758_8_gram18_run0 := by decide +kernel

private def box27758_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram18_run0.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984))).map Grid.toRows)
private def box27758_8_gram18_run32 : Option (Grid 12) := box27758_8_gram18_run32Rows.map Grid.ofRows
private theorem box27758_8_gram18_run32_eq : (box27758_8_gram18_run0.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984)) = box27758_8_gram18_run32 := by decide +kernel

private def box27758_8_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram18_run32.bind (run row27758Orientation.signs 15 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761))).map Grid.toRows)
private def box27758_8_gram18_run64 : Option (Grid 12) := box27758_8_gram18_run64Rows.map Grid.ofRows
private theorem box27758_8_gram18_run64_eq : (box27758_8_gram18_run32.bind (run row27758Orientation.signs 15 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761)) = box27758_8_gram18_run64 := by decide +kernel

private theorem box27758_8_gram18_run : box27758_8_gram16_right.bind (run row27758Orientation.signs 79 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984b184b08382618490b48021608230b3986094b9844081326153418490b48021606094b0838643b072438170814081803184906594619481938043439195419031) = box27758_8_gram18_run64 :=
  run_from_eq row27758Orientation.signs 32 47 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984b184b08382618490b48021608230b3986094b9844081326153418490b48021606094b0838643b072438170814081803184906594619481938043439195419031 box27758_8_gram18_run0_eq (run_from_eq row27758Orientation.signs 32 15 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984 box27758_8_gram18_run32_eq (box27758_8_gram18_run64_eq))

def box27758_8_gram18 : Tree 12 := .close 79 0xb18787b5b1a5a1657594617497647164b593b983a182b352b27182718761a26182615261326187418541762121803210b3986597b287a16575945274617497647164b154b593b193428182718761756182617621b980b4802180b398b984b184b08382618490b48021608230b3986094b9844081326153418490b48021606094b0838643b072438170814081803184906594619481938043439195419031
private theorem box27758_8_gram18_checked : box27758_8_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram18_run (by decide +kernel)

def box27758_8_gram16 : Tree 12 := .split 0 0x0 1 9 (148802716686863) box27758_8_gram17 box27758_8_gram18
private theorem box27758_8_gram16_checked : box27758_8_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram16_run box27758_8_gram16_left_eq box27758_8_gram16_right_eq box27758_8_gram17_checked box27758_8_gram18_checked

def box27758_8_gram12 : Tree 12 := .split 9 0x403143817081874181938043439180919031 4 6 (-139403343787289) box27758_8_gram13 box27758_8_gram16
private theorem box27758_8_gram12_checked : box27758_8_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram12_run box27758_8_gram12_left_eq box27758_8_gram12_right_eq box27758_8_gram13_checked box27758_8_gram16_checked

private def box27758_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram11_right.bind (run row27758Orientation.signs 8 0x40818490803173948193804343919031))).map Grid.toRows)
private def box27758_8_gram19_run0 : Option (Grid 12) := box27758_8_gram19_run0Rows.map Grid.ofRows
private theorem box27758_8_gram19_run0_eq : (box27758_8_gram11_right.bind (run row27758Orientation.signs 8 0x40818490803173948193804343919031)) = box27758_8_gram19_run0 := by decide +kernel

private theorem box27758_8_gram19_run : box27758_8_gram11_right.bind (run row27758Orientation.signs 8 0x40818490803173948193804343919031) = box27758_8_gram19_run0 :=
  box27758_8_gram19_run0_eq

private def box27758_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram19_run0 0 0 4 6 (-139403343787289) false).map Grid.toRows)
private def box27758_8_gram19_left : Option (Grid 12) := box27758_8_gram19_leftRows.map Grid.ofRows
private theorem box27758_8_gram19_left_eq : splitChild? row27758Orientation.signs box27758_8_gram19_run0 0 0 4 6 (-139403343787289) false = box27758_8_gram19_left := by decide +kernel

private def box27758_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram19_run0 0 0 4 6 (-139403343787289) true).map Grid.toRows)
private def box27758_8_gram19_right : Option (Grid 12) := box27758_8_gram19_rightRows.map Grid.ofRows
private theorem box27758_8_gram19_right_eq : splitChild? row27758Orientation.signs box27758_8_gram19_run0 0 0 4 6 (-139403343787289) true = box27758_8_gram19_right := by decide +kernel

private def box27758_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram19_left.bind (run row27758Orientation.signs 2 0x61206094))).map Grid.toRows)
private def box27758_8_gram20_run0 : Option (Grid 12) := box27758_8_gram20_run0Rows.map Grid.ofRows
private theorem box27758_8_gram20_run0_eq : (box27758_8_gram19_left.bind (run row27758Orientation.signs 2 0x61206094)) = box27758_8_gram20_run0 := by decide +kernel

private theorem box27758_8_gram20_run : box27758_8_gram19_left.bind (run row27758Orientation.signs 2 0x61206094) = box27758_8_gram20_run0 :=
  box27758_8_gram20_run0_eq

private def box27758_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram20_run0 0 0 1 9 (187676109762893) false).map Grid.toRows)
private def box27758_8_gram20_left : Option (Grid 12) := box27758_8_gram20_leftRows.map Grid.ofRows
private theorem box27758_8_gram20_left_eq : splitChild? row27758Orientation.signs box27758_8_gram20_run0 0 0 1 9 (187676109762893) false = box27758_8_gram20_left := by decide +kernel

private def box27758_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram20_run0 0 0 1 9 (187676109762893) true).map Grid.toRows)
private def box27758_8_gram20_right : Option (Grid 12) := box27758_8_gram20_rightRows.map Grid.ofRows
private theorem box27758_8_gram20_right_eq : splitChild? row27758Orientation.signs box27758_8_gram20_run0 0 0 1 9 (187676109762893) true = box27758_8_gram20_right := by decide +kernel

private def box27758_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram20_left.bind (run row27758Orientation.signs 22 0x85bab563b671a8417641854153416120b3986094b984438140818490a465a16565946194b184819395419031))).map Grid.toRows)
private def box27758_8_gram21_run0 : Option (Grid 12) := box27758_8_gram21_run0Rows.map Grid.ofRows
private theorem box27758_8_gram21_run0_eq : (box27758_8_gram20_left.bind (run row27758Orientation.signs 22 0x85bab563b671a8417641854153416120b3986094b984438140818490a465a16565946194b184819395419031)) = box27758_8_gram21_run0 := by decide +kernel

private theorem box27758_8_gram21_run : box27758_8_gram20_left.bind (run row27758Orientation.signs 22 0x85bab563b671a8417641854153416120b3986094b984438140818490a465a16565946194b184819395419031) = box27758_8_gram21_run0 :=
  box27758_8_gram21_run0_eq

def box27758_8_gram21 : Tree 12 := .close 22 0x85bab563b671a8417641854153416120b3986094b984438140818490a465a16565946194b184819395419031
private theorem box27758_8_gram21_checked : box27758_8_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram21_run (by decide +kernel)

private def box27758_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram20_right.bind (run row27758Orientation.signs 32 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b0728261a4515341704184908230213061203210b3986094b984a18440813261803184904390b4802160a465a16565946194609481938093b0838643439195419031))).map Grid.toRows)
private def box27758_8_gram22_run0 : Option (Grid 12) := box27758_8_gram22_run0Rows.map Grid.ofRows
private theorem box27758_8_gram22_run0_eq : (box27758_8_gram20_right.bind (run row27758Orientation.signs 32 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b0728261a4515341704184908230213061203210b3986094b984a18440813261803184904390b4802160a465a16565946194609481938093b0838643439195419031)) = box27758_8_gram22_run0 := by decide +kernel

private def box27758_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram22_run0.bind (run row27758Orientation.signs 32 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b072))).map Grid.toRows)
private def box27758_8_gram22_run32 : Option (Grid 12) := box27758_8_gram22_run32Rows.map Grid.ofRows
private theorem box27758_8_gram22_run32_eq : (box27758_8_gram22_run0.bind (run row27758Orientation.signs 32 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b072)) = box27758_8_gram22_run32 := by decide +kernel

private def box27758_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram22_run32.bind (run row27758Orientation.signs 3 0xb183b163b372))).map Grid.toRows)
private def box27758_8_gram22_run64 : Option (Grid 12) := box27758_8_gram22_run64Rows.map Grid.ofRows
private theorem box27758_8_gram22_run64_eq : (box27758_8_gram22_run32.bind (run row27758Orientation.signs 3 0xb183b163b372)) = box27758_8_gram22_run64 := by decide +kernel

private theorem box27758_8_gram22_run : box27758_8_gram20_right.bind (run row27758Orientation.signs 67 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b0728261a4515341704184908230213061203210b3986094b984a18440813261803184904390b4802160a465a16565946194609481938093b0838643439195419031) = box27758_8_gram22_run64 :=
  run_from_eq row27758Orientation.signs 32 35 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b0728261a4515341704184908230213061203210b3986094b984a18440813261803184904390b4802160a465a16565946194609481938093b0838643439195419031 box27758_8_gram22_run0_eq (run_from_eq row27758Orientation.signs 32 3 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b072 box27758_8_gram22_run32_eq (box27758_8_gram22_run64_eq))

def box27758_8_gram22 : Tree 12 := .close 67 0xb183b163b372b172b281b27173618261326182317621864021303210b398b287b1a5b1a4b984a184b574876175613261a45182317621b480218082303210a1847354b083b0728261a4515341704184908230213061203210b3986094b984a18440813261803184904390b4802160a465a16565946194609481938093b0838643439195419031
private theorem box27758_8_gram22_checked : box27758_8_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram22_run (by decide +kernel)

def box27758_8_gram20 : Tree 12 := .split 2 0x61206094 1 9 (187676109762893) box27758_8_gram21 box27758_8_gram22
private theorem box27758_8_gram20_checked : box27758_8_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram20_run box27758_8_gram20_left_eq box27758_8_gram20_right_eq box27758_8_gram21_checked box27758_8_gram22_checked

private theorem box27758_8_gram23_run : box27758_8_gram19_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram19_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram19_right

private def box27758_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram19_right 0 0 1 9 (187676109762893) false).map Grid.toRows)
private def box27758_8_gram23_left : Option (Grid 12) := box27758_8_gram23_leftRows.map Grid.ofRows
private theorem box27758_8_gram23_left_eq : splitChild? row27758Orientation.signs box27758_8_gram19_right 0 0 1 9 (187676109762893) false = box27758_8_gram23_left := by decide +kernel

private def box27758_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram19_right 0 0 1 9 (187676109762893) true).map Grid.toRows)
private def box27758_8_gram23_right : Option (Grid 12) := box27758_8_gram23_rightRows.map Grid.ofRows
private theorem box27758_8_gram23_right_eq : splitChild? row27758Orientation.signs box27758_8_gram19_right 0 0 1 9 (187676109762893) true = box27758_8_gram23_right := by decide +kernel

private def box27758_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram23_left.bind (run row27758Orientation.signs 32 0x85bab593a8212180b3988271a2618261b9802180826186408230a165b98465433261854153418490b48021606094b083b072438170814081874180316194819395419031))).map Grid.toRows)
private def box27758_8_gram24_run0 : Option (Grid 12) := box27758_8_gram24_run0Rows.map Grid.ofRows
private theorem box27758_8_gram24_run0_eq : (box27758_8_gram23_left.bind (run row27758Orientation.signs 32 0x85bab593a8212180b3988271a2618261b9802180826186408230a165b98465433261854153418490b48021606094b083b072438170814081874180316194819395419031)) = box27758_8_gram24_run0 := by decide +kernel

private def box27758_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram24_run0.bind (run row27758Orientation.signs 2 0x85bab593))).map Grid.toRows)
private def box27758_8_gram24_run32 : Option (Grid 12) := box27758_8_gram24_run32Rows.map Grid.ofRows
private theorem box27758_8_gram24_run32_eq : (box27758_8_gram24_run0.bind (run row27758Orientation.signs 2 0x85bab593)) = box27758_8_gram24_run32 := by decide +kernel

private theorem box27758_8_gram24_run : box27758_8_gram23_left.bind (run row27758Orientation.signs 34 0x85bab593a8212180b3988271a2618261b9802180826186408230a165b98465433261854153418490b48021606094b083b072438170814081874180316194819395419031) = box27758_8_gram24_run32 :=
  run_from_eq row27758Orientation.signs 32 2 0x85bab593a8212180b3988271a2618261b9802180826186408230a165b98465433261854153418490b48021606094b083b072438170814081874180316194819395419031 box27758_8_gram24_run0_eq (box27758_8_gram24_run32_eq)

def box27758_8_gram24 : Tree 12 := .close 34 0x85bab593a8212180b3988271a2618261b9802180826186408230a165b98465433261854153418490b48021606094b083b072438170814081874180316194819395419031
private theorem box27758_8_gram24_checked : box27758_8_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram24_run (by decide +kernel)

private def box27758_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram23_right.bind (run row27758Orientation.signs 32 0xb398b984b480b083b398b984b480b083b398b984b4808230b083428182613261534186402140b072438185417041849042606094408180316194819395419031))).map Grid.toRows)
private def box27758_8_gram25_run0 : Option (Grid 12) := box27758_8_gram25_run0Rows.map Grid.ofRows
private theorem box27758_8_gram25_run0_eq : (box27758_8_gram23_right.bind (run row27758Orientation.signs 32 0xb398b984b480b083b398b984b480b083b398b984b4808230b083428182613261534186402140b072438185417041849042606094408180316194819395419031)) = box27758_8_gram25_run0 := by decide +kernel

private theorem box27758_8_gram25_run : box27758_8_gram23_right.bind (run row27758Orientation.signs 32 0xb398b984b480b083b398b984b480b083b398b984b4808230b083428182613261534186402140b072438185417041849042606094408180316194819395419031) = box27758_8_gram25_run0 :=
  box27758_8_gram25_run0_eq

private def box27758_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram25_run0 0 0 4 6 (-128118433368352) false).map Grid.toRows)
private def box27758_8_gram25_left : Option (Grid 12) := box27758_8_gram25_leftRows.map Grid.ofRows
private theorem box27758_8_gram25_left_eq : splitChild? row27758Orientation.signs box27758_8_gram25_run0 0 0 4 6 (-128118433368352) false = box27758_8_gram25_left := by decide +kernel

private def box27758_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram25_run0 0 0 4 6 (-128118433368352) true).map Grid.toRows)
private def box27758_8_gram25_right : Option (Grid 12) := box27758_8_gram25_rightRows.map Grid.ofRows
private theorem box27758_8_gram25_right_eq : splitChild? row27758Orientation.signs box27758_8_gram25_run0 0 0 4 6 (-128118433368352) true = box27758_8_gram25_right := by decide +kernel

private def box27758_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram25_left.bind (run row27758Orientation.signs 32 0x80b7b097b0855084b5747054b983b483b372b072b281508187617361826185bab1a57594a1845084976471647064b563b671a451a84176212180b14082303210b1a5a18482613261a8412180a465a1656594619460948264b56365434260))).map Grid.toRows)
private def box27758_8_gram26_run0 : Option (Grid 12) := box27758_8_gram26_run0Rows.map Grid.ofRows
private theorem box27758_8_gram26_run0_eq : (box27758_8_gram25_left.bind (run row27758Orientation.signs 32 0x80b7b097b0855084b5747054b983b483b372b072b281508187617361826185bab1a57594a1845084976471647064b563b671a451a84176212180b14082303210b1a5a18482613261a8412180a465a1656594619460948264b56365434260)) = box27758_8_gram26_run0 := by decide +kernel

private def box27758_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram26_run0.bind (run row27758Orientation.signs 15 0x80b7b097b0855084b5747054b983b483b372b072b2815081876173618261))).map Grid.toRows)
private def box27758_8_gram26_run32 : Option (Grid 12) := box27758_8_gram26_run32Rows.map Grid.ofRows
private theorem box27758_8_gram26_run32_eq : (box27758_8_gram26_run0.bind (run row27758Orientation.signs 15 0x80b7b097b0855084b5747054b983b483b372b072b2815081876173618261)) = box27758_8_gram26_run32 := by decide +kernel

private theorem box27758_8_gram26_run : box27758_8_gram25_left.bind (run row27758Orientation.signs 47 0x80b7b097b0855084b5747054b983b483b372b072b281508187617361826185bab1a57594a1845084976471647064b563b671a451a84176212180b14082303210b1a5a18482613261a8412180a465a1656594619460948264b56365434260) = box27758_8_gram26_run32 :=
  run_from_eq row27758Orientation.signs 32 15 0x80b7b097b0855084b5747054b983b483b372b072b281508187617361826185bab1a57594a1845084976471647064b563b671a451a84176212180b14082303210b1a5a18482613261a8412180a465a1656594619460948264b56365434260 box27758_8_gram26_run0_eq (box27758_8_gram26_run32_eq)

def box27758_8_gram26 : Tree 12 := .close 47 0x80b7b097b0855084b5747054b983b483b372b072b281508187617361826185bab1a57594a1845084976471647064b563b671a451a84176212180b14082303210b1a5a18482613261a8412180a465a1656594619460948264b56365434260
private theorem box27758_8_gram26_checked : box27758_8_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram26_run (by decide +kernel)

private def box27758_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram25_right.bind (run row27758Orientation.signs 22 0x418585bab563b671a861a841864176212180b140b1a5a465a1656594639461948264b0834281826186414260))).map Grid.toRows)
private def box27758_8_gram27_run0 : Option (Grid 12) := box27758_8_gram27_run0Rows.map Grid.ofRows
private theorem box27758_8_gram27_run0_eq : (box27758_8_gram25_right.bind (run row27758Orientation.signs 22 0x418585bab563b671a861a841864176212180b140b1a5a465a1656594639461948264b0834281826186414260)) = box27758_8_gram27_run0 := by decide +kernel

private theorem box27758_8_gram27_run : box27758_8_gram25_right.bind (run row27758Orientation.signs 22 0x418585bab563b671a861a841864176212180b140b1a5a465a1656594639461948264b0834281826186414260) = box27758_8_gram27_run0 :=
  box27758_8_gram27_run0_eq

def box27758_8_gram27 : Tree 12 := .close 22 0x418585bab563b671a861a841864176212180b140b1a5a465a1656594639461948264b0834281826186414260
private theorem box27758_8_gram27_checked : box27758_8_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram27_run (by decide +kernel)

def box27758_8_gram25 : Tree 12 := .split 32 0xb398b984b480b083b398b984b480b083b398b984b4808230b083428182613261534186402140b072438185417041849042606094408180316194819395419031 4 6 (-128118433368352) box27758_8_gram26 box27758_8_gram27
private theorem box27758_8_gram25_checked : box27758_8_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram25_run box27758_8_gram25_left_eq box27758_8_gram25_right_eq box27758_8_gram26_checked box27758_8_gram27_checked

def box27758_8_gram23 : Tree 12 := .split 0 0x0 1 9 (187676109762893) box27758_8_gram24 box27758_8_gram25
private theorem box27758_8_gram23_checked : box27758_8_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram23_run box27758_8_gram23_left_eq box27758_8_gram23_right_eq box27758_8_gram24_checked box27758_8_gram25_checked

def box27758_8_gram19 : Tree 12 := .split 8 0x40818490803173948193804343919031 4 6 (-139403343787289) box27758_8_gram20 box27758_8_gram23
private theorem box27758_8_gram19_checked : box27758_8_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram19_run box27758_8_gram19_left_eq box27758_8_gram19_right_eq box27758_8_gram20_checked box27758_8_gram23_checked

def box27758_8_gram11 : Tree 12 := .split 0 0x0 1 9 (168239413224878) box27758_8_gram12 box27758_8_gram19
private theorem box27758_8_gram11_checked : box27758_8_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram11_run box27758_8_gram11_left_eq box27758_8_gram11_right_eq box27758_8_gram12_checked box27758_8_gram19_checked

def box27758_8_gram7 : Tree 12 := .split 0 0x0 4 6 (-161973164625162) box27758_8_gram8 box27758_8_gram11
private theorem box27758_8_gram7_checked : box27758_8_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram7_run box27758_8_gram7_left_eq box27758_8_gram7_right_eq box27758_8_gram8_checked box27758_8_gram11_checked

def box27758_8_gram1 : Tree 12 := .split 0 0x0 1 9 (129366020148848) box27758_8_gram2 box27758_8_gram7
theorem box27758_8_gram1_checked : box27758_8_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram1_run box27758_8_gram1_left_eq box27758_8_gram1_right_eq box27758_8_gram2_checked box27758_8_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

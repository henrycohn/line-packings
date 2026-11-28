module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box10.Bounds

/-! # Gram checks for row 27758 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_10_gram1_run : box27758_10_gram0_left.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram0_left :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram0_left

private def box27758_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram0_left 0 0 1 9 (130641247215582) false).map Grid.toRows)
private def box27758_10_gram1_left : Option (Grid 12) := box27758_10_gram1_leftRows.map Grid.ofRows
private theorem box27758_10_gram1_left_eq : splitChild? row27758Orientation.signs box27758_10_gram0_left 0 0 1 9 (130641247215582) false = box27758_10_gram1_left := by decide +kernel

private def box27758_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram0_left 0 0 1 9 (130641247215582) true).map Grid.toRows)
private def box27758_10_gram1_right : Option (Grid 12) := box27758_10_gram1_rightRows.map Grid.ofRows
private theorem box27758_10_gram1_right_eq : splitChild? row27758Orientation.signs box27758_10_gram0_left 0 0 1 9 (130641247215582) true = box27758_10_gram1_right := by decide +kernel

private def box27758_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram1_left.bind (run row27758Orientation.signs 5 0x95409053439150919741))).map Grid.toRows)
private def box27758_10_gram2_run0 : Option (Grid 12) := box27758_10_gram2_run0Rows.map Grid.ofRows
private theorem box27758_10_gram2_run0_eq : (box27758_10_gram1_left.bind (run row27758Orientation.signs 5 0x95409053439150919741)) = box27758_10_gram2_run0 := by decide +kernel

private theorem box27758_10_gram2_run : box27758_10_gram1_left.bind (run row27758Orientation.signs 5 0x95409053439150919741) = box27758_10_gram2_run0 :=
  box27758_10_gram2_run0_eq

private def box27758_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram2_run0 0 0 4 6 (-163038303686166) false).map Grid.toRows)
private def box27758_10_gram2_left : Option (Grid 12) := box27758_10_gram2_leftRows.map Grid.ofRows
private theorem box27758_10_gram2_left_eq : splitChild? row27758Orientation.signs box27758_10_gram2_run0 0 0 4 6 (-163038303686166) false = box27758_10_gram2_left := by decide +kernel

private def box27758_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram2_run0 0 0 4 6 (-163038303686166) true).map Grid.toRows)
private def box27758_10_gram2_right : Option (Grid 12) := box27758_10_gram2_rightRows.map Grid.ofRows
private theorem box27758_10_gram2_right_eq : splitChild? row27758Orientation.signs box27758_10_gram2_run0 0 0 4 6 (-163038303686166) true = box27758_10_gram2_right := by decide +kernel

private def box27758_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram2_left.bind (run row27758Orientation.signs 13 0x9710916561949764615491539053706253416095436576946594))).map Grid.toRows)
private def box27758_10_gram3_run0 : Option (Grid 12) := box27758_10_gram3_run0Rows.map Grid.ofRows
private theorem box27758_10_gram3_run0_eq : (box27758_10_gram2_left.bind (run row27758Orientation.signs 13 0x9710916561949764615491539053706253416095436576946594)) = box27758_10_gram3_run0 := by decide +kernel

private theorem box27758_10_gram3_run : box27758_10_gram2_left.bind (run row27758Orientation.signs 13 0x9710916561949764615491539053706253416095436576946594) = box27758_10_gram3_run0 :=
  box27758_10_gram3_run0_eq

def box27758_10_gram3 : Tree 12 := .close 13 0x9710916561949764615491539053706253416095436576946594
private theorem box27758_10_gram3_checked : box27758_10_gram3.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram3_run (by decide +kernel)

private def box27758_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram2_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_10_gram4_run0 : Option (Grid 12) := box27758_10_gram4_run0Rows.map Grid.ofRows
private theorem box27758_10_gram4_run0_eq : (box27758_10_gram2_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_10_gram4_run0 := by decide +kernel

private theorem box27758_10_gram4_run : box27758_10_gram2_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_10_gram4_run0 :=
  box27758_10_gram4_run0_eq

private def box27758_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram4_run0 0 0 1 9 (92036031765986) false).map Grid.toRows)
private def box27758_10_gram4_left : Option (Grid 12) := box27758_10_gram4_leftRows.map Grid.ofRows
private theorem box27758_10_gram4_left_eq : splitChild? row27758Orientation.signs box27758_10_gram4_run0 0 0 1 9 (92036031765986) false = box27758_10_gram4_left := by decide +kernel

private def box27758_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram4_run0 0 0 1 9 (92036031765986) true).map Grid.toRows)
private def box27758_10_gram4_right : Option (Grid 12) := box27758_10_gram4_rightRows.map Grid.ofRows
private theorem box27758_10_gram4_right_eq : splitChild? row27758Orientation.signs box27758_10_gram4_run0 0 0 1 9 (92036031765986) true = box27758_10_gram4_right := by decide +kernel

private def box27758_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741))).map Grid.toRows)
private def box27758_10_gram5_run0 : Option (Grid 12) := box27758_10_gram5_run0Rows.map Grid.ofRows
private theorem box27758_10_gram5_run0_eq : (box27758_10_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741)) = box27758_10_gram5_run0 := by decide +kernel

private theorem box27758_10_gram5_run : box27758_10_gram4_left.bind (run row27758Orientation.signs 7 0x7062769460947054759150919741) = box27758_10_gram5_run0 :=
  box27758_10_gram5_run0_eq

def box27758_10_gram5 : Tree 12 := .close 7 0x7062769460947054759150919741
private theorem box27758_10_gram5_checked : box27758_10_gram5.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram5_run (by decide +kernel)

private def box27758_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram4_right.bind (run row27758Orientation.signs 32 0x409660946072709190717694719497647062974176207694719497646072706297417620769471949764607270629741762076947194976470546072709197417590762071949764705460727062759076206094705490536072706253414031769460947054905375914391509197419541))).map Grid.toRows)
private def box27758_10_gram6_run0 : Option (Grid 12) := box27758_10_gram6_run0Rows.map Grid.ofRows
private theorem box27758_10_gram6_run0_eq : (box27758_10_gram4_right.bind (run row27758Orientation.signs 32 0x409660946072709190717694719497647062974176207694719497646072706297417620769471949764607270629741762076947194976470546072709197417590762071949764705460727062759076206094705490536072706253414031769460947054905375914391509197419541)) = box27758_10_gram6_run0 := by decide +kernel

private def box27758_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram6_run0.bind (run row27758Orientation.signs 25 0x4096609460727091907176947194976470629741762076947194976460727062974176207694719497646072706297417620))).map Grid.toRows)
private def box27758_10_gram6_run32 : Option (Grid 12) := box27758_10_gram6_run32Rows.map Grid.ofRows
private theorem box27758_10_gram6_run32_eq : (box27758_10_gram6_run0.bind (run row27758Orientation.signs 25 0x4096609460727091907176947194976470629741762076947194976460727062974176207694719497646072706297417620)) = box27758_10_gram6_run32 := by decide +kernel

private theorem box27758_10_gram6_run : box27758_10_gram4_right.bind (run row27758Orientation.signs 57 0x409660946072709190717694719497647062974176207694719497646072706297417620769471949764607270629741762076947194976470546072709197417590762071949764705460727062759076206094705490536072706253414031769460947054905375914391509197419541) = box27758_10_gram6_run32 :=
  run_from_eq row27758Orientation.signs 32 25 0x409660946072709190717694719497647062974176207694719497646072706297417620769471949764607270629741762076947194976470546072709197417590762071949764705460727062759076206094705490536072706253414031769460947054905375914391509197419541 box27758_10_gram6_run0_eq (box27758_10_gram6_run32_eq)

def box27758_10_gram6 : Tree 12 := .close 57 0x409660946072709190717694719497647062974176207694719497646072706297417620769471949764607270629741762076947194976470546072709197417590762071949764705460727062759076206094705490536072706253414031769460947054905375914391509197419541
private theorem box27758_10_gram6_checked : box27758_10_gram6.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram6_run (by decide +kernel)

def box27758_10_gram4 : Tree 12 := .split 1 0x9764 1 9 (92036031765986) box27758_10_gram5 box27758_10_gram6
private theorem box27758_10_gram4_checked : box27758_10_gram4.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram4_run box27758_10_gram4_left_eq box27758_10_gram4_right_eq box27758_10_gram5_checked box27758_10_gram6_checked

def box27758_10_gram2 : Tree 12 := .split 5 0x95409053439150919741 4 6 (-163038303686166) box27758_10_gram3 box27758_10_gram4
private theorem box27758_10_gram2_checked : box27758_10_gram2.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram2_run box27758_10_gram2_left_eq box27758_10_gram2_right_eq box27758_10_gram3_checked box27758_10_gram4_checked

private theorem box27758_10_gram7_run : box27758_10_gram1_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram1_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram1_right

private def box27758_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram1_right 0 0 4 6 (-163038303686166) false).map Grid.toRows)
private def box27758_10_gram7_left : Option (Grid 12) := box27758_10_gram7_leftRows.map Grid.ofRows
private theorem box27758_10_gram7_left_eq : splitChild? row27758Orientation.signs box27758_10_gram1_right 0 0 4 6 (-163038303686166) false = box27758_10_gram7_left := by decide +kernel

private def box27758_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram1_right 0 0 4 6 (-163038303686166) true).map Grid.toRows)
private def box27758_10_gram7_right : Option (Grid 12) := box27758_10_gram7_rightRows.map Grid.ofRows
private theorem box27758_10_gram7_right_eq : splitChild? row27758Orientation.signs box27758_10_gram1_right 0 0 4 6 (-163038303686166) true = box27758_10_gram7_right := by decide +kernel

private def box27758_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594))).map Grid.toRows)
private def box27758_10_gram8_run0 : Option (Grid 12) := box27758_10_gram8_run0Rows.map Grid.ofRows
private theorem box27758_10_gram8_run0_eq : (box27758_10_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594)) = box27758_10_gram8_run0 := by decide +kernel

private theorem box27758_10_gram8_run : box27758_10_gram7_left.bind (run row27758Orientation.signs 4 0xa154a46576946594) = box27758_10_gram8_run0 :=
  box27758_10_gram8_run0_eq

private def box27758_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram8_run0 0 0 1 9 (169246462665178) false).map Grid.toRows)
private def box27758_10_gram8_left : Option (Grid 12) := box27758_10_gram8_leftRows.map Grid.ofRows
private theorem box27758_10_gram8_left_eq : splitChild? row27758Orientation.signs box27758_10_gram8_run0 0 0 1 9 (169246462665178) false = box27758_10_gram8_left := by decide +kernel

private def box27758_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram8_run0 0 0 1 9 (169246462665178) true).map Grid.toRows)
private def box27758_10_gram8_right : Option (Grid 12) := box27758_10_gram8_rightRows.map Grid.ofRows
private theorem box27758_10_gram8_right_eq : splitChild? row27758Orientation.signs box27758_10_gram8_run0 0 0 1 9 (169246462665178) true = box27758_10_gram8_right := by decide +kernel

private def box27758_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a8418541b1a56195b1a465946194a18481939541))).map Grid.toRows)
private def box27758_10_gram9_run0 : Option (Grid 12) := box27758_10_gram9_run0Rows.map Grid.ofRows
private theorem box27758_10_gram9_run0_eq : (box27758_10_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a8418541b1a56195b1a465946194a18481939541)) = box27758_10_gram9_run0 := by decide +kernel

private theorem box27758_10_gram9_run : box27758_10_gram8_left.bind (run row27758Orientation.signs 14 0x85bab563b6715361a8418541b1a56195b1a465946194a18481939541) = box27758_10_gram9_run0 :=
  box27758_10_gram9_run0_eq

def box27758_10_gram9 : Tree 12 := .close 14 0x85bab563b6715361a8418541b1a56195b1a465946194a18481939541
private theorem box27758_10_gram9_checked : box27758_10_gram9.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram9_run (by decide +kernel)

private def box27758_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram8_right.bind (run row27758Orientation.signs 25 0x85bab5747540b4a87584874070624081a8418541504184906094a154408180318490a4656594819380938043439195419031))).map Grid.toRows)
private def box27758_10_gram10_run0 : Option (Grid 12) := box27758_10_gram10_run0Rows.map Grid.ofRows
private theorem box27758_10_gram10_run0_eq : (box27758_10_gram8_right.bind (run row27758Orientation.signs 25 0x85bab5747540b4a87584874070624081a8418541504184906094a154408180318490a4656594819380938043439195419031)) = box27758_10_gram10_run0 := by decide +kernel

private theorem box27758_10_gram10_run : box27758_10_gram8_right.bind (run row27758Orientation.signs 25 0x85bab5747540b4a87584874070624081a8418541504184906094a154408180318490a4656594819380938043439195419031) = box27758_10_gram10_run0 :=
  box27758_10_gram10_run0_eq

def box27758_10_gram10 : Tree 12 := .close 25 0x85bab5747540b4a87584874070624081a8418541504184906094a154408180318490a4656594819380938043439195419031
private theorem box27758_10_gram10_checked : box27758_10_gram10.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram10_run (by decide +kernel)

def box27758_10_gram8 : Tree 12 := .split 4 0xa154a46576946594 1 9 (169246462665178) box27758_10_gram9 box27758_10_gram10
private theorem box27758_10_gram8_checked : box27758_10_gram8.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram8_run box27758_10_gram8_left_eq box27758_10_gram8_right_eq box27758_10_gram9_checked box27758_10_gram10_checked

private theorem box27758_10_gram11_run : box27758_10_gram7_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram7_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram7_right

private def box27758_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram7_right 0 0 1 9 (169246462665178) false).map Grid.toRows)
private def box27758_10_gram11_left : Option (Grid 12) := box27758_10_gram11_leftRows.map Grid.ofRows
private theorem box27758_10_gram11_left_eq : splitChild? row27758Orientation.signs box27758_10_gram7_right 0 0 1 9 (169246462665178) false = box27758_10_gram11_left := by decide +kernel

private def box27758_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram7_right 0 0 1 9 (169246462665178) true).map Grid.toRows)
private def box27758_10_gram11_right : Option (Grid 12) := box27758_10_gram11_rightRows.map Grid.ofRows
private theorem box27758_10_gram11_right_eq : splitChild? row27758Orientation.signs box27758_10_gram7_right 0 0 1 9 (169246462665178) true = box27758_10_gram11_right := by decide +kernel

private def box27758_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram11_left.bind (run row27758Orientation.signs 9 0x708140314381874181938043439180919031))).map Grid.toRows)
private def box27758_10_gram12_run0 : Option (Grid 12) := box27758_10_gram12_run0Rows.map Grid.ofRows
private theorem box27758_10_gram12_run0_eq : (box27758_10_gram11_left.bind (run row27758Orientation.signs 9 0x708140314381874181938043439180919031)) = box27758_10_gram12_run0 := by decide +kernel

private theorem box27758_10_gram12_run : box27758_10_gram11_left.bind (run row27758Orientation.signs 9 0x708140314381874181938043439180919031) = box27758_10_gram12_run0 :=
  box27758_10_gram12_run0_eq

private def box27758_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram12_run0 0 0 4 6 (-140631616471862) false).map Grid.toRows)
private def box27758_10_gram12_left : Option (Grid 12) := box27758_10_gram12_leftRows.map Grid.ofRows
private theorem box27758_10_gram12_left_eq : splitChild? row27758Orientation.signs box27758_10_gram12_run0 0 0 4 6 (-140631616471862) false = box27758_10_gram12_left := by decide +kernel

private def box27758_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram12_run0 0 0 4 6 (-140631616471862) true).map Grid.toRows)
private def box27758_10_gram12_right : Option (Grid 12) := box27758_10_gram12_rightRows.map Grid.ofRows
private theorem box27758_10_gram12_right_eq : splitChild? row27758Orientation.signs box27758_10_gram12_run0 0 0 4 6 (-140631616471862) true = box27758_10_gram12_right := by decide +kernel

private def box27758_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram12_left.bind (run row27758Orientation.signs 6 0x976476207062764161946094))).map Grid.toRows)
private def box27758_10_gram13_run0 : Option (Grid 12) := box27758_10_gram13_run0Rows.map Grid.ofRows
private theorem box27758_10_gram13_run0_eq : (box27758_10_gram12_left.bind (run row27758Orientation.signs 6 0x976476207062764161946094)) = box27758_10_gram13_run0 := by decide +kernel

private theorem box27758_10_gram13_run : box27758_10_gram12_left.bind (run row27758Orientation.signs 6 0x976476207062764161946094) = box27758_10_gram13_run0 :=
  box27758_10_gram13_run0_eq

private def box27758_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram13_run0 0 0 1 9 (149943854940380) false).map Grid.toRows)
private def box27758_10_gram13_left : Option (Grid 12) := box27758_10_gram13_leftRows.map Grid.ofRows
private theorem box27758_10_gram13_left_eq : splitChild? row27758Orientation.signs box27758_10_gram13_run0 0 0 1 9 (149943854940380) false = box27758_10_gram13_left := by decide +kernel

private def box27758_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram13_run0 0 0 1 9 (149943854940380) true).map Grid.toRows)
private def box27758_10_gram13_right : Option (Grid 12) := box27758_10_gram13_rightRows.map Grid.ofRows
private theorem box27758_10_gram13_right_eq : splitChild? row27758Orientation.signs box27758_10_gram13_run0 0 0 1 9 (149943854940380) true = box27758_10_gram13_right := by decide +kernel

private def box27758_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram13_left.bind (run row27758Orientation.signs 19 0x6072708187618741764180317620719461946094705481938043607275914391709150919031))).map Grid.toRows)
private def box27758_10_gram14_run0 : Option (Grid 12) := box27758_10_gram14_run0Rows.map Grid.ofRows
private theorem box27758_10_gram14_run0_eq : (box27758_10_gram13_left.bind (run row27758Orientation.signs 19 0x6072708187618741764180317620719461946094705481938043607275914391709150919031)) = box27758_10_gram14_run0 := by decide +kernel

private theorem box27758_10_gram14_run : box27758_10_gram13_left.bind (run row27758Orientation.signs 19 0x6072708187618741764180317620719461946094705481938043607275914391709150919031) = box27758_10_gram14_run0 :=
  box27758_10_gram14_run0_eq

def box27758_10_gram14 : Tree 12 := .close 19 0x6072708187618741764180317620719461946094705481938043607275914391709150919031
private theorem box27758_10_gram14_checked : box27758_10_gram14.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram14_run (by decide +kernel)

private def box27758_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram13_right.bind (run row27758Orientation.signs 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031))).map Grid.toRows)
private def box27758_10_gram15_run0 : Option (Grid 12) := box27758_10_gram15_run0Rows.map Grid.ofRows
private theorem box27758_10_gram15_run0_eq : (box27758_10_gram13_right.bind (run row27758Orientation.signs 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031)) = box27758_10_gram15_run0 := by decide +kernel

private theorem box27758_10_gram15_run : box27758_10_gram13_right.bind (run row27758Orientation.signs 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031) = box27758_10_gram15_run0 :=
  box27758_10_gram15_run0_eq

def box27758_10_gram15 : Tree 12 := .close 19 0x85bab563b671a8417641854153418490b1a56395a465a1656594619481938043439195419031
private theorem box27758_10_gram15_checked : box27758_10_gram15.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram15_run (by decide +kernel)

def box27758_10_gram13 : Tree 12 := .split 6 0x976476207062764161946094 1 9 (149943854940380) box27758_10_gram14 box27758_10_gram15
private theorem box27758_10_gram13_checked : box27758_10_gram13.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram13_run box27758_10_gram13_left_eq box27758_10_gram13_right_eq box27758_10_gram14_checked box27758_10_gram15_checked

private def box27758_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram12_right.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_10_gram16_run0 : Option (Grid 12) := box27758_10_gram16_run0Rows.map Grid.ofRows
private theorem box27758_10_gram16_run0_eq : (box27758_10_gram12_right.bind (run row27758Orientation.signs 1 0x9764)) = box27758_10_gram16_run0 := by decide +kernel

private theorem box27758_10_gram16_run : box27758_10_gram12_right.bind (run row27758Orientation.signs 1 0x9764) = box27758_10_gram16_run0 :=
  box27758_10_gram16_run0_eq

private def box27758_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram16_run0 0 0 1 9 (149943854940380) false).map Grid.toRows)
private def box27758_10_gram16_left : Option (Grid 12) := box27758_10_gram16_leftRows.map Grid.ofRows
private theorem box27758_10_gram16_left_eq : splitChild? row27758Orientation.signs box27758_10_gram16_run0 0 0 1 9 (149943854940380) false = box27758_10_gram16_left := by decide +kernel

private def box27758_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram16_run0 0 0 1 9 (149943854940380) true).map Grid.toRows)
private def box27758_10_gram16_right : Option (Grid 12) := box27758_10_gram16_rightRows.map Grid.ofRows
private theorem box27758_10_gram16_right_eq : splitChild? row27758Orientation.signs box27758_10_gram16_run0 0 0 1 9 (149943854940380) true = box27758_10_gram16_right := by decide +kernel

private def box27758_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram16_left.bind (run row27758Orientation.signs 32 0x85b7b57485418490b480807187417540871071949764b073b0727062709197417641762073107194617497647364607270627641762073107194617497646072706276417620617471546072706275407620609470546072706270814031759097408740609484938043607270624381708187417641803140316194609481934391809150919031))).map Grid.toRows)
private def box27758_10_gram17_run0 : Option (Grid 12) := box27758_10_gram17_run0Rows.map Grid.ofRows
private theorem box27758_10_gram17_run0_eq : (box27758_10_gram16_left.bind (run row27758Orientation.signs 32 0x85b7b57485418490b480807187417540871071949764b073b0727062709197417641762073107194617497647364607270627641762073107194617497646072706276417620617471546072706275407620609470546072706270814031759097408740609484938043607270624381708187417641803140316194609481934391809150919031)) = box27758_10_gram17_run0 := by decide +kernel

private def box27758_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram17_run0.bind (run row27758Orientation.signs 32 0x85b7b57485418490b480807187417540871071949764b073b07270627091974176417620731071946174976473646072706276417620731071946174976460727062764176206174))).map Grid.toRows)
private def box27758_10_gram17_run32 : Option (Grid 12) := box27758_10_gram17_run32Rows.map Grid.ofRows
private theorem box27758_10_gram17_run32_eq : (box27758_10_gram17_run0.bind (run row27758Orientation.signs 32 0x85b7b57485418490b480807187417540871071949764b073b07270627091974176417620731071946174976473646072706276417620731071946174976460727062764176206174)) = box27758_10_gram17_run32 := by decide +kernel

private def box27758_10_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram17_run32.bind (run row27758Orientation.signs 4 0x85b7b57485418490))).map Grid.toRows)
private def box27758_10_gram17_run64 : Option (Grid 12) := box27758_10_gram17_run64Rows.map Grid.ofRows
private theorem box27758_10_gram17_run64_eq : (box27758_10_gram17_run32.bind (run row27758Orientation.signs 4 0x85b7b57485418490)) = box27758_10_gram17_run64 := by decide +kernel

private theorem box27758_10_gram17_run : box27758_10_gram16_left.bind (run row27758Orientation.signs 68 0x85b7b57485418490b480807187417540871071949764b073b0727062709197417641762073107194617497647364607270627641762073107194617497646072706276417620617471546072706275407620609470546072706270814031759097408740609484938043607270624381708187417641803140316194609481934391809150919031) = box27758_10_gram17_run64 :=
  run_from_eq row27758Orientation.signs 32 36 0x85b7b57485418490b480807187417540871071949764b073b0727062709197417641762073107194617497647364607270627641762073107194617497646072706276417620617471546072706275407620609470546072706270814031759097408740609484938043607270624381708187417641803140316194609481934391809150919031 box27758_10_gram17_run0_eq (run_from_eq row27758Orientation.signs 32 4 0x85b7b57485418490b480807187417540871071949764b073b07270627091974176417620731071946174976473646072706276417620731071946174976460727062764176206174 box27758_10_gram17_run32_eq (box27758_10_gram17_run64_eq))

def box27758_10_gram17 : Tree 12 := .close 68 0x85b7b57485418490b480807187417540871071949764b073b0727062709197417641762073107194617497647364607270627641762073107194617497646072706276417620617471546072706275407620609470546072706270814031759097408740609484938043607270624381708187417641803140316194609481934391809150919031
private theorem box27758_10_gram17_checked : box27758_10_gram17.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram17_run (by decide +kernel)

private def box27758_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram16_right.bind (run row27758Orientation.signs 32 0x85bab593a821b980b0838271a2612180b398b98482618253326185418490b48052602160609440815261849021606094b0838643b07270814081534180318490a16565946194819380434391509195419031))).map Grid.toRows)
private def box27758_10_gram18_run0 : Option (Grid 12) := box27758_10_gram18_run0Rows.map Grid.ofRows
private theorem box27758_10_gram18_run0_eq : (box27758_10_gram16_right.bind (run row27758Orientation.signs 32 0x85bab593a821b980b0838271a2612180b398b98482618253326185418490b48052602160609440815261849021606094b0838643b07270814081534180318490a16565946194819380434391509195419031)) = box27758_10_gram18_run0 := by decide +kernel

private def box27758_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram18_run0.bind (run row27758Orientation.signs 9 0x85bab593a821b980b0838271a2612180b398))).map Grid.toRows)
private def box27758_10_gram18_run32 : Option (Grid 12) := box27758_10_gram18_run32Rows.map Grid.ofRows
private theorem box27758_10_gram18_run32_eq : (box27758_10_gram18_run0.bind (run row27758Orientation.signs 9 0x85bab593a821b980b0838271a2612180b398)) = box27758_10_gram18_run32 := by decide +kernel

private theorem box27758_10_gram18_run : box27758_10_gram16_right.bind (run row27758Orientation.signs 41 0x85bab593a821b980b0838271a2612180b398b98482618253326185418490b48052602160609440815261849021606094b0838643b07270814081534180318490a16565946194819380434391509195419031) = box27758_10_gram18_run32 :=
  run_from_eq row27758Orientation.signs 32 9 0x85bab593a821b980b0838271a2612180b398b98482618253326185418490b48052602160609440815261849021606094b0838643b07270814081534180318490a16565946194819380434391509195419031 box27758_10_gram18_run0_eq (box27758_10_gram18_run32_eq)

def box27758_10_gram18 : Tree 12 := .close 41 0x85bab593a821b980b0838271a2612180b398b98482618253326185418490b48052602160609440815261849021606094b0838643b07270814081534180318490a16565946194819380434391509195419031
private theorem box27758_10_gram18_checked : box27758_10_gram18.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram18_run (by decide +kernel)

def box27758_10_gram16 : Tree 12 := .split 1 0x9764 1 9 (149943854940380) box27758_10_gram17 box27758_10_gram18
private theorem box27758_10_gram16_checked : box27758_10_gram16.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram16_run box27758_10_gram16_left_eq box27758_10_gram16_right_eq box27758_10_gram17_checked box27758_10_gram18_checked

def box27758_10_gram12 : Tree 12 := .split 9 0x708140314381874181938043439180919031 4 6 (-140631616471862) box27758_10_gram13 box27758_10_gram16
private theorem box27758_10_gram12_checked : box27758_10_gram12.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram12_run box27758_10_gram12_left_eq box27758_10_gram12_right_eq box27758_10_gram13_checked box27758_10_gram16_checked

private def box27758_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram11_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380434391))).map Grid.toRows)
private def box27758_10_gram19_run0 : Option (Grid 12) := box27758_10_gram19_run0Rows.map Grid.ofRows
private theorem box27758_10_gram19_run0_eq : (box27758_10_gram11_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380434391)) = box27758_10_gram19_run0 := by decide +kernel

private theorem box27758_10_gram19_run : box27758_10_gram11_right.bind (run row27758Orientation.signs 8 0x40818490738040818031819380434391) = box27758_10_gram19_run0 :=
  box27758_10_gram19_run0_eq

private def box27758_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram19_run0 0 0 4 6 (-140631616471862) false).map Grid.toRows)
private def box27758_10_gram19_left : Option (Grid 12) := box27758_10_gram19_leftRows.map Grid.ofRows
private theorem box27758_10_gram19_left_eq : splitChild? row27758Orientation.signs box27758_10_gram19_run0 0 0 4 6 (-140631616471862) false = box27758_10_gram19_left := by decide +kernel

private def box27758_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram19_run0 0 0 4 6 (-140631616471862) true).map Grid.toRows)
private def box27758_10_gram19_right : Option (Grid 12) := box27758_10_gram19_rightRows.map Grid.ofRows
private theorem box27758_10_gram19_right_eq : splitChild? row27758Orientation.signs box27758_10_gram19_run0 0 0 4 6 (-140631616471862) true = box27758_10_gram19_right := by decide +kernel

private def box27758_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram19_left.bind (run row27758Orientation.signs 2 0x61206094))).map Grid.toRows)
private def box27758_10_gram20_run0 : Option (Grid 12) := box27758_10_gram20_run0Rows.map Grid.ofRows
private theorem box27758_10_gram20_run0_eq : (box27758_10_gram19_left.bind (run row27758Orientation.signs 2 0x61206094)) = box27758_10_gram20_run0 := by decide +kernel

private theorem box27758_10_gram20_run : box27758_10_gram19_left.bind (run row27758Orientation.signs 2 0x61206094) = box27758_10_gram20_run0 :=
  box27758_10_gram20_run0_eq

private def box27758_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram20_run0 0 0 1 9 (188549070389976) false).map Grid.toRows)
private def box27758_10_gram20_left : Option (Grid 12) := box27758_10_gram20_leftRows.map Grid.ofRows
private theorem box27758_10_gram20_left_eq : splitChild? row27758Orientation.signs box27758_10_gram20_run0 0 0 1 9 (188549070389976) false = box27758_10_gram20_left := by decide +kernel

private def box27758_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram20_run0 0 0 1 9 (188549070389976) true).map Grid.toRows)
private def box27758_10_gram20_right : Option (Grid 12) := box27758_10_gram20_rightRows.map Grid.ofRows
private theorem box27758_10_gram20_right_eq : splitChild? row27758Orientation.signs box27758_10_gram20_run0 0 0 1 9 (188549070389976) true = box27758_10_gram20_right := by decide +kernel

private def box27758_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram20_left.bind (run row27758Orientation.signs 29 0x85bab563b67176418541534184906120b398b1a56094b984b584b184a18443814081a841854180318490a465a165659461948193809395419031))).map Grid.toRows)
private def box27758_10_gram21_run0 : Option (Grid 12) := box27758_10_gram21_run0Rows.map Grid.ofRows
private theorem box27758_10_gram21_run0_eq : (box27758_10_gram20_left.bind (run row27758Orientation.signs 29 0x85bab563b67176418541534184906120b398b1a56094b984b584b184a18443814081a841854180318490a465a165659461948193809395419031)) = box27758_10_gram21_run0 := by decide +kernel

private theorem box27758_10_gram21_run : box27758_10_gram20_left.bind (run row27758Orientation.signs 29 0x85bab563b67176418541534184906120b398b1a56094b984b584b184a18443814081a841854180318490a465a165659461948193809395419031) = box27758_10_gram21_run0 :=
  box27758_10_gram21_run0_eq

def box27758_10_gram21 : Tree 12 := .close 29 0x85bab563b67176418541534184906120b398b1a56094b984b584b184a18443814081a841854180318490a465a165659461948193809395419031
private theorem box27758_10_gram21_checked : box27758_10_gram21.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram21_run (by decide +kernel)

private def box27758_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram20_right.bind (run row27758Orientation.signs 32 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b6713261a451a84185415341704176218490213061203210b3986094b984b184a184438140813261803184902160b1a5a465a1656594619460948193809395419031))).map Grid.toRows)
private def box27758_10_gram22_run0 : Option (Grid 12) := box27758_10_gram22_run0Rows.map Grid.ofRows
private theorem box27758_10_gram22_run0_eq : (box27758_10_gram20_right.bind (run row27758Orientation.signs 32 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b6713261a451a84185415341704176218490213061203210b3986094b984b184a184438140813261803184902160b1a5a465a1656594619460948193809395419031)) = box27758_10_gram22_run0 := by decide +kernel

private def box27758_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram22_run0.bind (run row27758Orientation.signs 32 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b671))).map Grid.toRows)
private def box27758_10_gram22_run32 : Option (Grid 12) := box27758_10_gram22_run32Rows.map Grid.ofRows
private theorem box27758_10_gram22_run32_eq : (box27758_10_gram22_run0.bind (run row27758Orientation.signs 32 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b671)) = box27758_10_gram22_run32 := by decide +kernel

private def box27758_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram22_run32.bind (run row27758Orientation.signs 32 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261))).map Grid.toRows)
private def box27758_10_gram22_run64 : Option (Grid 12) := box27758_10_gram22_run64Rows.map Grid.ofRows
private theorem box27758_10_gram22_run64_eq : (box27758_10_gram22_run32.bind (run row27758Orientation.signs 32 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261)) = box27758_10_gram22_run64 := by decide +kernel

private def box27758_10_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram22_run64.bind (run row27758Orientation.signs 10 0x20b882b780b7b297b097b0855084b27497649264))).map Grid.toRows)
private def box27758_10_gram22_run96 : Option (Grid 12) := box27758_10_gram22_run96Rows.map Grid.ofRows
private theorem box27758_10_gram22_run96_eq : (box27758_10_gram22_run64.bind (run row27758Orientation.signs 10 0x20b882b780b7b297b097b0855084b27497649264)) = box27758_10_gram22_run96 := by decide +kernel

private theorem box27758_10_gram22_run : box27758_10_gram20_right.bind (run row27758Orientation.signs 106 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b6713261a451a84185415341704176218490213061203210b3986094b984b184a184438140813261803184902160b1a5a465a1656594619460948193809395419031) = box27758_10_gram22_run96 :=
  run_from_eq row27758Orientation.signs 32 74 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b6713261a451a84185415341704176218490213061203210b3986094b984b184a184438140813261803184902160b1a5a465a1656594619460948193809395419031 box27758_10_gram22_run0_eq (run_from_eq row27758Orientation.signs 32 42 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b671 box27758_10_gram22_run32_eq (run_from_eq row27758Orientation.signs 32 10 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261 box27758_10_gram22_run64_eq (box27758_10_gram22_run96_eq)))

def box27758_10_gram22 : Tree 12 := .close 106 0x20b882b780b7b297b097b0855084b274976492647054b593b983b483b0839253b372b281528142815081876173618261526132618231762186402130321085bab398b1a5b984a1845274b5634281b67175613261a451762160214280218082303210b4a8b398b1a5b1a4b984a1848261a4515341b480823021303210b4a8a485a1847354b083b56386435043b07270624381b6713261a451a84185415341704176218490213061203210b3986094b984b184a184438140813261803184902160b1a5a465a1656594619460948193809395419031
private theorem box27758_10_gram22_checked : box27758_10_gram22.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram22_run (by decide +kernel)

def box27758_10_gram20 : Tree 12 := .split 2 0x61206094 1 9 (188549070389976) box27758_10_gram21 box27758_10_gram22
private theorem box27758_10_gram20_checked : box27758_10_gram20.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram20_run box27758_10_gram20_left_eq box27758_10_gram20_right_eq box27758_10_gram21_checked box27758_10_gram22_checked

private theorem box27758_10_gram23_run : box27758_10_gram19_right.bind (run row27758Orientation.signs 0 0x0) = box27758_10_gram19_right :=
  run_from_zero row27758Orientation.signs 0 box27758_10_gram19_right

private def box27758_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram19_right 0 0 1 9 (188549070389976) false).map Grid.toRows)
private def box27758_10_gram23_left : Option (Grid 12) := box27758_10_gram23_leftRows.map Grid.ofRows
private theorem box27758_10_gram23_left_eq : splitChild? row27758Orientation.signs box27758_10_gram19_right 0 0 1 9 (188549070389976) false = box27758_10_gram23_left := by decide +kernel

private def box27758_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram19_right 0 0 1 9 (188549070389976) true).map Grid.toRows)
private def box27758_10_gram23_right : Option (Grid 12) := box27758_10_gram23_rightRows.map Grid.ofRows
private theorem box27758_10_gram23_right_eq : splitChild? row27758Orientation.signs box27758_10_gram19_right 0 0 1 9 (188549070389976) true = box27758_10_gram23_right := by decide +kernel

private def box27758_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram23_left.bind (run row27758Orientation.signs 32 0x85bab593a821b9802180b0838271a2612180b398827182615341b9802180b984b083438182618541b4808230b398b984b08332618490b48021608640b3986094b984b083b07270814081874180318490a165659461948193809395419031))).map Grid.toRows)
private def box27758_10_gram24_run0 : Option (Grid 12) := box27758_10_gram24_run0Rows.map Grid.ofRows
private theorem box27758_10_gram24_run0_eq : (box27758_10_gram23_left.bind (run row27758Orientation.signs 32 0x85bab593a821b9802180b0838271a2612180b398827182615341b9802180b984b083438182618541b4808230b398b984b08332618490b48021608640b3986094b984b083b07270814081874180318490a165659461948193809395419031)) = box27758_10_gram24_run0 := by decide +kernel

private def box27758_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram24_run0.bind (run row27758Orientation.signs 15 0x85bab593a821b9802180b0838271a2612180b398827182615341b9802180))).map Grid.toRows)
private def box27758_10_gram24_run32 : Option (Grid 12) := box27758_10_gram24_run32Rows.map Grid.ofRows
private theorem box27758_10_gram24_run32_eq : (box27758_10_gram24_run0.bind (run row27758Orientation.signs 15 0x85bab593a821b9802180b0838271a2612180b398827182615341b9802180)) = box27758_10_gram24_run32 := by decide +kernel

private theorem box27758_10_gram24_run : box27758_10_gram23_left.bind (run row27758Orientation.signs 47 0x85bab593a821b9802180b0838271a2612180b398827182615341b9802180b984b083438182618541b4808230b398b984b08332618490b48021608640b3986094b984b083b07270814081874180318490a165659461948193809395419031) = box27758_10_gram24_run32 :=
  run_from_eq row27758Orientation.signs 32 15 0x85bab593a821b9802180b0838271a2612180b398827182615341b9802180b984b083438182618541b4808230b398b984b08332618490b48021608640b3986094b984b083b07270814081874180318490a165659461948193809395419031 box27758_10_gram24_run0_eq (box27758_10_gram24_run32_eq)

def box27758_10_gram24 : Tree 12 := .close 47 0x85bab593a821b9802180b0838271a2612180b398827182615341b9802180b984b083438182618541b4808230b398b984b08332618490b48021608640b3986094b984b083b07270814081874180318490a165659461948193809395419031
private theorem box27758_10_gram24_checked : box27758_10_gram24.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram24_run (by decide +kernel)

private def box27758_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram23_right.bind (run row27758Orientation.signs 29 0xb398b984b480b083b0724381428187418541704150418490214082303210b3986094b98440818031849042602160619460948193809395419031))).map Grid.toRows)
private def box27758_10_gram25_run0 : Option (Grid 12) := box27758_10_gram25_run0Rows.map Grid.ofRows
private theorem box27758_10_gram25_run0_eq : (box27758_10_gram23_right.bind (run row27758Orientation.signs 29 0xb398b984b480b083b0724381428187418541704150418490214082303210b3986094b98440818031849042602160619460948193809395419031)) = box27758_10_gram25_run0 := by decide +kernel

private theorem box27758_10_gram25_run : box27758_10_gram23_right.bind (run row27758Orientation.signs 29 0xb398b984b480b083b0724381428187418541704150418490214082303210b3986094b98440818031849042602160619460948193809395419031) = box27758_10_gram25_run0 :=
  box27758_10_gram25_run0_eq

private def box27758_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram25_run0 0 0 4 6 (-129428272864710) false).map Grid.toRows)
private def box27758_10_gram25_left : Option (Grid 12) := box27758_10_gram25_leftRows.map Grid.ofRows
private theorem box27758_10_gram25_left_eq : splitChild? row27758Orientation.signs box27758_10_gram25_run0 0 0 4 6 (-129428272864710) false = box27758_10_gram25_left := by decide +kernel

private def box27758_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_10_gram25_run0 0 0 4 6 (-129428272864710) true).map Grid.toRows)
private def box27758_10_gram25_right : Option (Grid 12) := box27758_10_gram25_rightRows.map Grid.ofRows
private theorem box27758_10_gram25_right_eq : splitChild? row27758Orientation.signs box27758_10_gram25_run0 0 0 4 6 (-129428272864710) true = box27758_10_gram25_right := by decide +kernel

private def box27758_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram25_left.bind (run row27758Orientation.signs 27 0x85bab574a841b48075949764b0828261a45182317621218082303210a184826121808261a841864182302130a465a165659461943264))).map Grid.toRows)
private def box27758_10_gram26_run0 : Option (Grid 12) := box27758_10_gram26_run0Rows.map Grid.ofRows
private theorem box27758_10_gram26_run0_eq : (box27758_10_gram25_left.bind (run row27758Orientation.signs 27 0x85bab574a841b48075949764b0828261a45182317621218082303210a184826121808261a841864182302130a465a165659461943264)) = box27758_10_gram26_run0 := by decide +kernel

private theorem box27758_10_gram26_run : box27758_10_gram25_left.bind (run row27758Orientation.signs 27 0x85bab574a841b48075949764b0828261a45182317621218082303210a184826121808261a841864182302130a465a165659461943264) = box27758_10_gram26_run0 :=
  box27758_10_gram26_run0_eq

def box27758_10_gram26 : Tree 12 := .close 27 0x85bab574a841b48075949764b0828261a45182317621218082303210a184826121808261a841864182302130a465a165659461943264
private theorem box27758_10_gram26_checked : box27758_10_gram26.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27758_10_gram26_run (by decide +kernel)

private def box27758_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram25_right.bind (run row27758Orientation.signs 32 0x908480545081845185bab574b48075949764b08282618231762121803210b2878764a8618261a841864176212180a465a165659461948264b0834281826186414260))).map Grid.toRows)
private def box27758_10_gram27_run0 : Option (Grid 12) := box27758_10_gram27_run0Rows.map Grid.ofRows
private theorem box27758_10_gram27_run0_eq : (box27758_10_gram25_right.bind (run row27758Orientation.signs 32 0x908480545081845185bab574b48075949764b08282618231762121803210b2878764a8618261a841864176212180a465a165659461948264b0834281826186414260)) = box27758_10_gram27_run0 := by decide +kernel

private def box27758_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_10_gram27_run0.bind (run row27758Orientation.signs 1 0x9084))).map Grid.toRows)
private def box27758_10_gram27_run32 : Option (Grid 12) := box27758_10_gram27_run32Rows.map Grid.ofRows
private theorem box27758_10_gram27_run32_eq : (box27758_10_gram27_run0.bind (run row27758Orientation.signs 1 0x9084)) = box27758_10_gram27_run32 := by decide +kernel

private theorem box27758_10_gram27_run : box27758_10_gram25_right.bind (run row27758Orientation.signs 33 0x908480545081845185bab574b48075949764b08282618231762121803210b2878764a8618261a841864176212180a465a165659461948264b0834281826186414260) = box27758_10_gram27_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x908480545081845185bab574b48075949764b08282618231762121803210b2878764a8618261a841864176212180a465a165659461948264b0834281826186414260 box27758_10_gram27_run0_eq (box27758_10_gram27_run32_eq)

def box27758_10_gram27 : Tree 12 := .close 33 0x908480545081845185bab574b48075949764b08282618231762121803210b2878764a8618261a841864176212180a465a165659461948264b0834281826186414260
private theorem box27758_10_gram27_checked : box27758_10_gram27.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27758_10_gram27_run (by decide +kernel)

def box27758_10_gram25 : Tree 12 := .split 29 0xb398b984b480b083b0724381428187418541704150418490214082303210b3986094b98440818031849042602160619460948193809395419031 4 6 (-129428272864710) box27758_10_gram26 box27758_10_gram27
private theorem box27758_10_gram25_checked : box27758_10_gram25.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram25_run box27758_10_gram25_left_eq box27758_10_gram25_right_eq box27758_10_gram26_checked box27758_10_gram27_checked

def box27758_10_gram23 : Tree 12 := .split 0 0x0 1 9 (188549070389976) box27758_10_gram24 box27758_10_gram25
private theorem box27758_10_gram23_checked : box27758_10_gram23.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram23_run box27758_10_gram23_left_eq box27758_10_gram23_right_eq box27758_10_gram24_checked box27758_10_gram25_checked

def box27758_10_gram19 : Tree 12 := .split 8 0x40818490738040818031819380434391 4 6 (-140631616471862) box27758_10_gram20 box27758_10_gram23
private theorem box27758_10_gram19_checked : box27758_10_gram19.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram19_run box27758_10_gram19_left_eq box27758_10_gram19_right_eq box27758_10_gram20_checked box27758_10_gram23_checked

def box27758_10_gram11 : Tree 12 := .split 0 0x0 1 9 (169246462665178) box27758_10_gram12 box27758_10_gram19
private theorem box27758_10_gram11_checked : box27758_10_gram11.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram11_run box27758_10_gram11_left_eq box27758_10_gram11_right_eq box27758_10_gram12_checked box27758_10_gram19_checked

def box27758_10_gram7 : Tree 12 := .split 0 0x0 4 6 (-163038303686166) box27758_10_gram8 box27758_10_gram11
private theorem box27758_10_gram7_checked : box27758_10_gram7.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27758_10_gram7_run box27758_10_gram7_left_eq box27758_10_gram7_right_eq box27758_10_gram8_checked box27758_10_gram11_checked

def box27758_10_gram1 : Tree 12 := .split 0 0x0 1 9 (130641247215582) box27758_10_gram2 box27758_10_gram7
theorem box27758_10_gram1_checked : box27758_10_gram1.checkToFrom row27758Orientation.signs (fun _ => false) box27758_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27758_10_gram1_run box27758_10_gram1_left_eq box27758_10_gram1_right_eq box27758_10_gram2_checked box27758_10_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram566_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_6_gram567_run0 : Option (Grid 12) := box27686_6_gram567_run0Rows.map Grid.ofRows
private theorem box27686_6_gram567_run0_eq : (box27686_6_gram566_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_6_gram567_run0 := by decide +kernel

private theorem box27686_6_gram567_run : box27686_6_gram566_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_6_gram567_run0 :=
  box27686_6_gram567_run0_eq

private def box27686_6_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram567_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram567_left : Option (Grid 12) := box27686_6_gram567_leftRows.map Grid.ofRows
private theorem box27686_6_gram567_left_eq : splitChild? row27686Orientation.signs box27686_6_gram567_run0 0 0 3 7 (96392489010586) false = box27686_6_gram567_left := by decide +kernel

private def box27686_6_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram567_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram567_right : Option (Grid 12) := box27686_6_gram567_rightRows.map Grid.ofRows
private theorem box27686_6_gram567_right_eq : splitChild? row27686Orientation.signs box27686_6_gram567_run0 0 0 3 7 (96392489010586) true = box27686_6_gram567_right := by decide +kernel

private def box27686_6_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram567_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031))).map Grid.toRows)
private def box27686_6_gram568_run0 : Option (Grid 12) := box27686_6_gram568_run0Rows.map Grid.ofRows
private theorem box27686_6_gram568_run0_eq : (box27686_6_gram567_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031)) = box27686_6_gram568_run0 := by decide +kernel

private theorem box27686_6_gram568_run : box27686_6_gram567_left.bind (run row27686Orientation.signs 6 0x923097833270983080737031) = box27686_6_gram568_run0 :=
  box27686_6_gram568_run0_eq

private def box27686_6_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram568_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram568_left : Option (Grid 12) := box27686_6_gram568_leftRows.map Grid.ofRows
private theorem box27686_6_gram568_left_eq : splitChild? row27686Orientation.signs box27686_6_gram568_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram568_left := by decide +kernel

private def box27686_6_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram568_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram568_right : Option (Grid 12) := box27686_6_gram568_rightRows.map Grid.ofRows
private theorem box27686_6_gram568_right_eq : splitChild? row27686Orientation.signs box27686_6_gram568_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram568_right := by decide +kernel

private def box27686_6_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram568_left.bind (run row27686Orientation.signs 32 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a27187419031849091809840b39891748193a9839783a2738173217380739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031))).map Grid.toRows)
private def box27686_6_gram569_run0 : Option (Grid 12) := box27686_6_gram569_run0Rows.map Grid.ofRows
private theorem box27686_6_gram569_run0_eq : (box27686_6_gram568_left.bind (run row27686Orientation.signs 32 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a27187419031849091809840b39891748193a9839783a2738173217380739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031)) = box27686_6_gram569_run0 := by decide +kernel

private def box27686_6_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram569_run0.bind (run row27686Orientation.signs 32 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a2718741903184909180))).map Grid.toRows)
private def box27686_6_gram569_run32 : Option (Grid 12) := box27686_6_gram569_run32Rows.map Grid.ofRows
private theorem box27686_6_gram569_run32_eq : (box27686_6_gram569_run0.bind (run row27686Orientation.signs 32 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a2718741903184909180)) = box27686_6_gram569_run32 := by decide +kernel

private def box27686_6_gram569_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram569_run32.bind (run row27686Orientation.signs 8 0x312021b882a7b297b197719481939783))).map Grid.toRows)
private def box27686_6_gram569_run64 : Option (Grid 12) := box27686_6_gram569_run64Rows.map Grid.ofRows
private theorem box27686_6_gram569_run64_eq : (box27686_6_gram569_run32.bind (run row27686Orientation.signs 8 0x312021b882a7b297b197719481939783)) = box27686_6_gram569_run64 := by decide +kernel

private theorem box27686_6_gram569_run : box27686_6_gram568_left.bind (run row27686Orientation.signs 72 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a27187419031849091809840b39891748193a9839783a2738173217380739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031) = box27686_6_gram569_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a27187419031849091809840b39891748193a9839783a2738173217380739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031 box27686_6_gram569_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a2718741903184909180 box27686_6_gram569_run32_eq (box27686_6_gram569_run64_eq))

def box27686_6_gram569 : Tree 12 := .close 72 0x312021b882a7b297b19771948193978391838273817387a1b7819741874192a0b7908490b1809840b0987194b184a9749174819397839183b0838173807387a1a08140818471a27187419031849091809840b39891748193a9839783a2738173217380739843914387a184a14371403184a084903270983043a784a591748173a073807387a1a4715471a37143717031
private theorem box27686_6_gram569_checked : box27686_6_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram569_run (by decide +kernel)

private def box27686_6_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram568_right.bind (run row27686Orientation.signs 4 0x6072327076517031))).map Grid.toRows)
private def box27686_6_gram570_run0 : Option (Grid 12) := box27686_6_gram570_run0Rows.map Grid.ofRows
private theorem box27686_6_gram570_run0_eq : (box27686_6_gram568_right.bind (run row27686Orientation.signs 4 0x6072327076517031)) = box27686_6_gram570_run0 := by decide +kernel

private theorem box27686_6_gram570_run : box27686_6_gram568_right.bind (run row27686Orientation.signs 4 0x6072327076517031) = box27686_6_gram570_run0 :=
  box27686_6_gram570_run0_eq

private def box27686_6_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram570_run0 0 0 1 10 (75657216299184) false).map Grid.toRows)
private def box27686_6_gram570_left : Option (Grid 12) := box27686_6_gram570_leftRows.map Grid.ofRows
private theorem box27686_6_gram570_left_eq : splitChild? row27686Orientation.signs box27686_6_gram570_run0 0 0 1 10 (75657216299184) false = box27686_6_gram570_left := by decide +kernel

private def box27686_6_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram570_run0 0 0 1 10 (75657216299184) true).map Grid.toRows)
private def box27686_6_gram570_right : Option (Grid 12) := box27686_6_gram570_rightRows.map Grid.ofRows
private theorem box27686_6_gram570_right_eq : splitChild? row27686Orientation.signs box27686_6_gram570_run0 0 0 1 10 (75657216299184) true = box27686_6_gram570_right := by decide +kernel

private def box27686_6_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram570_left.bind (run row27686Orientation.signs 16 0x817387a186a5817387a1a653635285716320527360725371765375a1a3716320))).map Grid.toRows)
private def box27686_6_gram571_run0 : Option (Grid 12) := box27686_6_gram571_run0Rows.map Grid.ofRows
private theorem box27686_6_gram571_run0_eq : (box27686_6_gram570_left.bind (run row27686Orientation.signs 16 0x817387a186a5817387a1a653635285716320527360725371765375a1a3716320)) = box27686_6_gram571_run0 := by decide +kernel

private theorem box27686_6_gram571_run : box27686_6_gram570_left.bind (run row27686Orientation.signs 16 0x817387a186a5817387a1a653635285716320527360725371765375a1a3716320) = box27686_6_gram571_run0 :=
  box27686_6_gram571_run0_eq

private def box27686_6_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram571_run0 0 0 3 7 (90354243466020) false).map Grid.toRows)
private def box27686_6_gram571_left : Option (Grid 12) := box27686_6_gram571_leftRows.map Grid.ofRows
private theorem box27686_6_gram571_left_eq : splitChild? row27686Orientation.signs box27686_6_gram571_run0 0 0 3 7 (90354243466020) false = box27686_6_gram571_left := by decide +kernel

private def box27686_6_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram571_run0 0 0 3 7 (90354243466020) true).map Grid.toRows)
private def box27686_6_gram571_right : Option (Grid 12) := box27686_6_gram571_rightRows.map Grid.ofRows
private theorem box27686_6_gram571_right_eq : splitChild? row27686Orientation.signs box27686_6_gram571_run0 0 0 3 7 (90354243466020) true = box27686_6_gram571_right := by decide +kernel

private def box27686_6_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram571_left.bind (run row27686Orientation.signs 23 0x826586738573827352636352763287a18571327063a886a5a685857352738173a653635287a1a371537170313270))).map Grid.toRows)
private def box27686_6_gram572_run0 : Option (Grid 12) := box27686_6_gram572_run0Rows.map Grid.ofRows
private theorem box27686_6_gram572_run0_eq : (box27686_6_gram571_left.bind (run row27686Orientation.signs 23 0x826586738573827352636352763287a18571327063a886a5a685857352738173a653635287a1a371537170313270)) = box27686_6_gram572_run0 := by decide +kernel

private theorem box27686_6_gram572_run : box27686_6_gram571_left.bind (run row27686Orientation.signs 23 0x826586738573827352636352763287a18571327063a886a5a685857352738173a653635287a1a371537170313270) = box27686_6_gram572_run0 :=
  box27686_6_gram572_run0_eq

def box27686_6_gram572 : Tree 12 := .close 23 0x826586738573827352636352763287a18571327063a886a5a685857352738173a653635287a1a371537170313270
private theorem box27686_6_gram572_checked : box27686_6_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram571_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram572_run (by decide +kernel)

private def box27686_6_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram571_right.bind (run row27686Orientation.signs 31 0x2186817661a5a6858675617582658673857382738173217352636352763287a1327063a886a5a685857352738173a6537653635287a18571a37170313270))).map Grid.toRows)
private def box27686_6_gram573_run0 : Option (Grid 12) := box27686_6_gram573_run0Rows.map Grid.ofRows
private theorem box27686_6_gram573_run0_eq : (box27686_6_gram571_right.bind (run row27686Orientation.signs 31 0x2186817661a5a6858675617582658673857382738173217352636352763287a1327063a886a5a685857352738173a6537653635287a18571a37170313270)) = box27686_6_gram573_run0 := by decide +kernel

private theorem box27686_6_gram573_run : box27686_6_gram571_right.bind (run row27686Orientation.signs 31 0x2186817661a5a6858675617582658673857382738173217352636352763287a1327063a886a5a685857352738173a6537653635287a18571a37170313270) = box27686_6_gram573_run0 :=
  box27686_6_gram573_run0_eq

def box27686_6_gram573 : Tree 12 := .close 31 0x2186817661a5a6858675617582658673857382738173217352636352763287a1327063a886a5a685857352738173a6537653635287a18571a37170313270
private theorem box27686_6_gram573_checked : box27686_6_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram571_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram573_run (by decide +kernel)

def box27686_6_gram571 : Tree 12 := .split 16 0x817387a186a5817387a1a653635285716320527360725371765375a1a3716320 3 7 (90354243466020) box27686_6_gram572 box27686_6_gram573
private theorem box27686_6_gram571_checked : box27686_6_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram570_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram571_run box27686_6_gram571_left_eq box27686_6_gram571_right_eq box27686_6_gram572_checked box27686_6_gram573_checked

private def box27686_6_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram570_right.bind (run row27686Orientation.signs 6 0x6072527376535371632075a1))).map Grid.toRows)
private def box27686_6_gram574_run0 : Option (Grid 12) := box27686_6_gram574_run0Rows.map Grid.ofRows
private theorem box27686_6_gram574_run0_eq : (box27686_6_gram570_right.bind (run row27686Orientation.signs 6 0x6072527376535371632075a1)) = box27686_6_gram574_run0 := by decide +kernel

private theorem box27686_6_gram574_run : box27686_6_gram570_right.bind (run row27686Orientation.signs 6 0x6072527376535371632075a1) = box27686_6_gram574_run0 :=
  box27686_6_gram574_run0_eq

private def box27686_6_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram574_run0 0 0 3 7 (90354243466020) false).map Grid.toRows)
private def box27686_6_gram574_left : Option (Grid 12) := box27686_6_gram574_leftRows.map Grid.ofRows
private theorem box27686_6_gram574_left_eq : splitChild? row27686Orientation.signs box27686_6_gram574_run0 0 0 3 7 (90354243466020) false = box27686_6_gram574_left := by decide +kernel

private def box27686_6_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram574_run0 0 0 3 7 (90354243466020) true).map Grid.toRows)
private def box27686_6_gram574_right : Option (Grid 12) := box27686_6_gram574_rightRows.map Grid.ofRows
private theorem box27686_6_gram574_right_eq : splitChild? row27686Orientation.signs box27686_6_gram574_run0 0 0 3 7 (90354243466020) true = box27686_6_gram574_right := by decide +kernel

private def box27686_6_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram574_left.bind (run row27686Orientation.signs 24 0x5286867582735273763287a17621327063a886a561a5a685857381732173a6537653635287a1a3715371703132706320))).map Grid.toRows)
private def box27686_6_gram575_run0 : Option (Grid 12) := box27686_6_gram575_run0Rows.map Grid.ofRows
private theorem box27686_6_gram575_run0_eq : (box27686_6_gram574_left.bind (run row27686Orientation.signs 24 0x5286867582735273763287a17621327063a886a561a5a685857381732173a6537653635287a1a3715371703132706320)) = box27686_6_gram575_run0 := by decide +kernel

private theorem box27686_6_gram575_run : box27686_6_gram574_left.bind (run row27686Orientation.signs 24 0x5286867582735273763287a17621327063a886a561a5a685857381732173a6537653635287a1a3715371703132706320) = box27686_6_gram575_run0 :=
  box27686_6_gram575_run0_eq

def box27686_6_gram575 : Tree 12 := .close 24 0x5286867582735273763287a17621327063a886a561a5a685857381732173a6537653635287a1a3715371703132706320
private theorem box27686_6_gram575_checked : box27686_6_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram575_run (by decide +kernel)

private def box27686_6_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram574_right.bind (run row27686Orientation.signs 18 0x706276816081617587a1762161a5817321738073a6537653635287a1a371703132706320))).map Grid.toRows)
private def box27686_6_gram576_run0 : Option (Grid 12) := box27686_6_gram576_run0Rows.map Grid.ofRows
private theorem box27686_6_gram576_run0_eq : (box27686_6_gram574_right.bind (run row27686Orientation.signs 18 0x706276816081617587a1762161a5817321738073a6537653635287a1a371703132706320)) = box27686_6_gram576_run0 := by decide +kernel

private theorem box27686_6_gram576_run : box27686_6_gram574_right.bind (run row27686Orientation.signs 18 0x706276816081617587a1762161a5817321738073a6537653635287a1a371703132706320) = box27686_6_gram576_run0 :=
  box27686_6_gram576_run0_eq

def box27686_6_gram576 : Tree 12 := .close 18 0x706276816081617587a1762161a5817321738073a6537653635287a1a371703132706320
private theorem box27686_6_gram576_checked : box27686_6_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram574_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram576_run (by decide +kernel)

def box27686_6_gram574 : Tree 12 := .split 6 0x6072527376535371632075a1 3 7 (90354243466020) box27686_6_gram575 box27686_6_gram576
private theorem box27686_6_gram574_checked : box27686_6_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram570_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram574_run box27686_6_gram574_left_eq box27686_6_gram574_right_eq box27686_6_gram575_checked box27686_6_gram576_checked

def box27686_6_gram570 : Tree 12 := .split 4 0x6072327076517031 1 10 (75657216299184) box27686_6_gram571 box27686_6_gram574
private theorem box27686_6_gram570_checked : box27686_6_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram570_run box27686_6_gram570_left_eq box27686_6_gram570_right_eq box27686_6_gram571_checked box27686_6_gram574_checked

def box27686_6_gram568 : Tree 12 := .split 6 0x923097833270983080737031 1 7 (-28594055385151) box27686_6_gram569 box27686_6_gram570
private theorem box27686_6_gram568_checked : box27686_6_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram568_run box27686_6_gram568_left_eq box27686_6_gram568_right_eq box27686_6_gram569_checked box27686_6_gram570_checked

private def box27686_6_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram567_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_6_gram577_run0 : Option (Grid 12) := box27686_6_gram577_run0Rows.map Grid.ofRows
private theorem box27686_6_gram577_run0_eq : (box27686_6_gram567_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_6_gram577_run0 := by decide +kernel

private theorem box27686_6_gram577_run : box27686_6_gram567_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_6_gram577_run0 :=
  box27686_6_gram577_run0_eq

private def box27686_6_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram577_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram577_left : Option (Grid 12) := box27686_6_gram577_leftRows.map Grid.ofRows
private theorem box27686_6_gram577_left_eq : splitChild? row27686Orientation.signs box27686_6_gram577_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram577_left := by decide +kernel

private def box27686_6_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram577_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram577_right : Option (Grid 12) := box27686_6_gram577_rightRows.map Grid.ofRows
private theorem box27686_6_gram577_right_eq : splitChild? row27686Orientation.signs box27686_6_gram577_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram577_right := by decide +kernel

private def box27686_6_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram577_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984081938173807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a78173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_6_gram578_run0 : Option (Grid 12) := box27686_6_gram578_run0Rows.map Grid.ofRows
private theorem box27686_6_gram578_run0_eq : (box27686_6_gram577_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984081938173807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a78173a073807387a1a471a3717031)) = box27686_6_gram578_run0 := by decide +kernel

private def box27686_6_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram578_run0.bind (run row27686Orientation.signs 4 0x8174817387a18490))).map Grid.toRows)
private def box27686_6_gram578_run32 : Option (Grid 12) := box27686_6_gram578_run32Rows.map Grid.ofRows
private theorem box27686_6_gram578_run32_eq : (box27686_6_gram578_run0.bind (run row27686Orientation.signs 4 0x8174817387a18490)) = box27686_6_gram578_run32 := by decide +kernel

private theorem box27686_6_gram578_run : box27686_6_gram577_left.bind (run row27686Orientation.signs 36 0x8174817387a18490984081938173807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a78173a073807387a1a471a3717031) = box27686_6_gram578_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8174817387a18490984081938173807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a78173a073807387a1a471a3717031 box27686_6_gram578_run0_eq (box27686_6_gram578_run32_eq)

def box27686_6_gram578 : Tree 12 := .close 36 0x8174817387a18490984081938173807387a140818471874190319174849381939783918381739843914387a184a1437184a08490983084a743a78173a073807387a1a471a3717031
private theorem box27686_6_gram578_checked : box27686_6_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram578_run (by decide +kernel)

private def box27686_6_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram577_right.bind (run row27686Orientation.signs 3 0x327043717031))).map Grid.toRows)
private def box27686_6_gram579_run0 : Option (Grid 12) := box27686_6_gram579_run0Rows.map Grid.ofRows
private theorem box27686_6_gram579_run0_eq : (box27686_6_gram577_right.bind (run row27686Orientation.signs 3 0x327043717031)) = box27686_6_gram579_run0 := by decide +kernel

private theorem box27686_6_gram579_run : box27686_6_gram577_right.bind (run row27686Orientation.signs 3 0x327043717031) = box27686_6_gram579_run0 :=
  box27686_6_gram579_run0_eq

private def box27686_6_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram579_run0 0 0 1 10 (75657216299184) false).map Grid.toRows)
private def box27686_6_gram579_left : Option (Grid 12) := box27686_6_gram579_leftRows.map Grid.ofRows
private theorem box27686_6_gram579_left_eq : splitChild? row27686Orientation.signs box27686_6_gram579_run0 0 0 1 10 (75657216299184) false = box27686_6_gram579_left := by decide +kernel

private def box27686_6_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram579_run0 0 0 1 10 (75657216299184) true).map Grid.toRows)
private def box27686_6_gram579_right : Option (Grid 12) := box27686_6_gram579_rightRows.map Grid.ofRows
private theorem box27686_6_gram579_right_eq : splitChild? row27686Orientation.signs box27686_6_gram579_run0 0 0 1 10 (75657216299184) true = box27686_6_gram579_right := by decide +kernel

private def box27686_6_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram579_left.bind (run row27686Orientation.signs 18 0x76539143607287a198306320817380737653607285715471537184a787a175a1a4716320))).map Grid.toRows)
private def box27686_6_gram580_run0 : Option (Grid 12) := box27686_6_gram580_run0Rows.map Grid.ofRows
private theorem box27686_6_gram580_run0_eq : (box27686_6_gram579_left.bind (run row27686Orientation.signs 18 0x76539143607287a198306320817380737653607285715471537184a787a175a1a4716320)) = box27686_6_gram580_run0 := by decide +kernel

private theorem box27686_6_gram580_run : box27686_6_gram579_left.bind (run row27686Orientation.signs 18 0x76539143607287a198306320817380737653607285715471537184a787a175a1a4716320) = box27686_6_gram580_run0 :=
  box27686_6_gram580_run0_eq

private def box27686_6_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram580_run0 0 0 3 7 (102430734555152) false).map Grid.toRows)
private def box27686_6_gram580_left : Option (Grid 12) := box27686_6_gram580_leftRows.map Grid.ofRows
private theorem box27686_6_gram580_left_eq : splitChild? row27686Orientation.signs box27686_6_gram580_run0 0 0 3 7 (102430734555152) false = box27686_6_gram580_left := by decide +kernel

private def box27686_6_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram580_run0 0 0 3 7 (102430734555152) true).map Grid.toRows)
private def box27686_6_gram580_right : Option (Grid 12) := box27686_6_gram580_rightRows.map Grid.ofRows
private theorem box27686_6_gram580_right_eq : splitChild? row27686Orientation.signs box27686_6_gram580_run0 0 0 3 7 (102430734555152) true = box27686_6_gram580_right := by decide +kernel

private def box27686_6_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram580_left.bind (run row27686Orientation.signs 21 0x5286857686758273763263a886a5a6858573a6537653635285713270632052736072a371537170313270))).map Grid.toRows)
private def box27686_6_gram581_run0 : Option (Grid 12) := box27686_6_gram581_run0Rows.map Grid.ofRows
private theorem box27686_6_gram581_run0_eq : (box27686_6_gram580_left.bind (run row27686Orientation.signs 21 0x5286857686758273763263a886a5a6858573a6537653635285713270632052736072a371537170313270)) = box27686_6_gram581_run0 := by decide +kernel

private theorem box27686_6_gram581_run : box27686_6_gram580_left.bind (run row27686Orientation.signs 21 0x5286857686758273763263a886a5a6858573a6537653635285713270632052736072a371537170313270) = box27686_6_gram581_run0 :=
  box27686_6_gram581_run0_eq

def box27686_6_gram581 : Tree 12 := .close 21 0x5286857686758273763263a886a5a6858573a6537653635285713270632052736072a371537170313270
private theorem box27686_6_gram581_checked : box27686_6_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram581_run (by decide +kernel)

private def box27686_6_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram580_right.bind (run row27686Orientation.signs 32 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a974978391838173807376536453607287a184a1a08185716371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320))).map Grid.toRows)
private def box27686_6_gram582_run0 : Option (Grid 12) := box27686_6_gram582_run0Rows.map Grid.ofRows
private theorem box27686_6_gram582_run0_eq : (box27686_6_gram580_right.bind (run row27686Orientation.signs 32 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a974978391838173807376536453607287a184a1a08185716371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320)) = box27686_6_gram582_run0 := by decide +kernel

private def box27686_6_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram582_run0.bind (run row27686Orientation.signs 32 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a9749783918381738073765364536072))).map Grid.toRows)
private def box27686_6_gram582_run32 : Option (Grid 12) := box27686_6_gram582_run32Rows.map Grid.ofRows
private theorem box27686_6_gram582_run32_eq : (box27686_6_gram582_run0.bind (run row27686Orientation.signs 32 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a9749783918381738073765364536072)) = box27686_6_gram582_run32 := by decide +kernel

private def box27686_6_gram582_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram582_run32.bind (run row27686Orientation.signs 7 0x98b69675867576326370762086b9))).map Grid.toRows)
private def box27686_6_gram582_run64 : Option (Grid 12) := box27686_6_gram582_run64Rows.map Grid.ofRows
private theorem box27686_6_gram582_run64_eq : (box27686_6_gram582_run32.bind (run row27686Orientation.signs 7 0x98b69675867576326370762086b9)) = box27686_6_gram582_run64 := by decide +kernel

private theorem box27686_6_gram582_run : box27686_6_gram580_right.bind (run row27686Orientation.signs 71 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a974978391838173807376536453607287a184a1a08185716371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320) = box27686_6_gram582_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a974978391838173807376536453607287a184a1a08185716371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320 box27686_6_gram582_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a9749783918381738073765364536072 box27686_6_gram582_run32_eq (box27686_6_gram582_run64_eq))

def box27686_6_gram582 : Tree 12 := .close 71 0x98b69675867576326370762086b960a996b863a8a6856072a690864086b996b8765364539672607284a1857163719541983192a043908640632061a5a685a974978391838173807376536453607287a184a1a08185716371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320
private theorem box27686_6_gram582_checked : box27686_6_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram582_run (by decide +kernel)

def box27686_6_gram580 : Tree 12 := .split 18 0x76539143607287a198306320817380737653607285715471537184a787a175a1a4716320 3 7 (102430734555152) box27686_6_gram581 box27686_6_gram582
private theorem box27686_6_gram580_checked : box27686_6_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram579_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram580_run box27686_6_gram580_left_eq box27686_6_gram580_right_eq box27686_6_gram581_checked box27686_6_gram582_checked

private def box27686_6_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram579_right.bind (run row27686Orientation.signs 10 0x607254714051983084a78073507375a154a1a471))).map Grid.toRows)
private def box27686_6_gram583_run0 : Option (Grid 12) := box27686_6_gram583_run0Rows.map Grid.ofRows
private theorem box27686_6_gram583_run0_eq : (box27686_6_gram579_right.bind (run row27686Orientation.signs 10 0x607254714051983084a78073507375a154a1a471)) = box27686_6_gram583_run0 := by decide +kernel

private theorem box27686_6_gram583_run : box27686_6_gram579_right.bind (run row27686Orientation.signs 10 0x607254714051983084a78073507375a154a1a471) = box27686_6_gram583_run0 :=
  box27686_6_gram583_run0_eq

private def box27686_6_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram583_run0 0 0 3 7 (102430734555152) false).map Grid.toRows)
private def box27686_6_gram583_left : Option (Grid 12) := box27686_6_gram583_leftRows.map Grid.ofRows
private theorem box27686_6_gram583_left_eq : splitChild? row27686Orientation.signs box27686_6_gram583_run0 0 0 3 7 (102430734555152) false = box27686_6_gram583_left := by decide +kernel

private def box27686_6_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram583_run0 0 0 3 7 (102430734555152) true).map Grid.toRows)
private def box27686_6_gram583_right : Option (Grid 12) := box27686_6_gram583_rightRows.map Grid.ofRows
private theorem box27686_6_gram583_right_eq : splitChild? row27686Orientation.signs box27686_6_gram583_run0 0 0 3 7 (102430734555152) true = box27686_6_gram583_right := by decide +kernel

private def box27686_6_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram583_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637596729541762192a0984096b886a561a5a974978385739173a6537653a072635287a184a1983063209783a273527381732173807387a1405184a0849032709830a983a0738073a0726072a37153717031))).map Grid.toRows)
private def box27686_6_gram584_run0 : Option (Grid 12) := box27686_6_gram584_run0Rows.map Grid.ofRows
private theorem box27686_6_gram584_run0_eq : (box27686_6_gram583_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637596729541762192a0984096b886a561a5a974978385739173a6537653a072635287a184a1983063209783a273527381732173807387a1405184a0849032709830a983a0738073a0726072a37153717031)) = box27686_6_gram584_run0 := by decide +kernel

private def box27686_6_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram584_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696758675637596729541762192a0984096b886a561a5))).map Grid.toRows)
private def box27686_6_gram584_run32 : Option (Grid 12) := box27686_6_gram584_run32Rows.map Grid.ofRows
private theorem box27686_6_gram584_run32_eq : (box27686_6_gram584_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696758675637596729541762192a0984096b886a561a5)) = box27686_6_gram584_run32 := by decide +kernel

private theorem box27686_6_gram584_run : box27686_6_gram583_left.bind (run row27686Orientation.signs 47 0x63b996b8b39898b696758675637596729541762192a0984096b886a561a5a974978385739173a6537653a072635287a184a1983063209783a273527381732173807387a1405184a0849032709830a983a0738073a0726072a37153717031) = box27686_6_gram584_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b696758675637596729541762192a0984096b886a561a5a974978385739173a6537653a072635287a184a1983063209783a273527381732173807387a1405184a0849032709830a983a0738073a0726072a37153717031 box27686_6_gram584_run0_eq (box27686_6_gram584_run32_eq)

def box27686_6_gram584 : Tree 12 := .close 47 0x63b996b8b39898b696758675637596729541762192a0984096b886a561a5a974978385739173a6537653a072635287a184a1983063209783a273527381732173807387a1405184a0849032709830a983a0738073a0726072a37153717031
private theorem box27686_6_gram584_checked : box27686_6_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram584_run (by decide +kernel)

private def box27686_6_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram583_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675762196b861a5a6537653635286406320607287a176929672954192a096b8a9749783984086405273817321738073607287a184a18571a2714051503184a084903270a98381732173a0735073765364539143a072a37163715371437170316320))).map Grid.toRows)
private def box27686_6_gram585_run0 : Option (Grid 12) := box27686_6_gram585_run0Rows.map Grid.ofRows
private theorem box27686_6_gram585_run0_eq : (box27686_6_gram583_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675762196b861a5a6537653635286406320607287a176929672954192a096b8a9749783984086405273817321738073607287a184a18571a2714051503184a084903270a98381732173a0735073765364539143a072a37163715371437170316320)) = box27686_6_gram585_run0 := by decide +kernel

private def box27686_6_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram585_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758675762196b861a5a6537653635286406320607287a176929672954192a096b8a974))).map Grid.toRows)
private def box27686_6_gram585_run32 : Option (Grid 12) := box27686_6_gram585_run32Rows.map Grid.ofRows
private theorem box27686_6_gram585_run32_eq : (box27686_6_gram585_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758675762196b861a5a6537653635286406320607287a176929672954192a096b8a974)) = box27686_6_gram585_run32 := by decide +kernel

private theorem box27686_6_gram585_run : box27686_6_gram583_right.bind (run row27686Orientation.signs 53 0x86b996b898b696758675762196b861a5a6537653635286406320607287a176929672954192a096b8a9749783984086405273817321738073607287a184a18571a2714051503184a084903270a98381732173a0735073765364539143a072a37163715371437170316320) = box27686_6_gram585_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696758675762196b861a5a6537653635286406320607287a176929672954192a096b8a9749783984086405273817321738073607287a184a18571a2714051503184a084903270a98381732173a0735073765364539143a072a37163715371437170316320 box27686_6_gram585_run0_eq (box27686_6_gram585_run32_eq)

def box27686_6_gram585 : Tree 12 := .close 53 0x86b996b898b696758675762196b861a5a6537653635286406320607287a176929672954192a096b8a9749783984086405273817321738073607287a184a18571a2714051503184a084903270a98381732173a0735073765364539143a072a37163715371437170316320
private theorem box27686_6_gram585_checked : box27686_6_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram583_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram585_run (by decide +kernel)

def box27686_6_gram583 : Tree 12 := .split 10 0x607254714051983084a78073507375a154a1a471 3 7 (102430734555152) box27686_6_gram584 box27686_6_gram585
private theorem box27686_6_gram583_checked : box27686_6_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram583_run box27686_6_gram583_left_eq box27686_6_gram583_right_eq box27686_6_gram584_checked box27686_6_gram585_checked

def box27686_6_gram579 : Tree 12 := .split 3 0x327043717031 1 10 (75657216299184) box27686_6_gram580 box27686_6_gram583
private theorem box27686_6_gram579_checked : box27686_6_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram577_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram579_run box27686_6_gram579_left_eq box27686_6_gram579_right_eq box27686_6_gram580_checked box27686_6_gram583_checked

def box27686_6_gram577 : Tree 12 := .split 1 0x9230 1 7 (-28594055385151) box27686_6_gram578 box27686_6_gram579
private theorem box27686_6_gram577_checked : box27686_6_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram577_run box27686_6_gram577_left_eq box27686_6_gram577_right_eq box27686_6_gram578_checked box27686_6_gram579_checked

def box27686_6_gram567 : Tree 12 := .split 2 0x87a175a1 3 7 (96392489010586) box27686_6_gram568 box27686_6_gram577
theorem box27686_6_gram567_checked : box27686_6_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram567_run box27686_6_gram567_left_eq box27686_6_gram567_right_eq box27686_6_gram568_checked box27686_6_gram577_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box06.Bounds

/-! # Gram checks for row 27679 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram74_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_6_gram102_run0 : Option (Grid 12) := box27679_6_gram102_run0Rows.map Grid.ofRows
private theorem box27679_6_gram102_run0_eq : (box27679_6_gram74_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_6_gram102_run0 := by decide +kernel

private theorem box27679_6_gram102_run : box27679_6_gram74_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_6_gram102_run0 :=
  box27679_6_gram102_run0_eq

private def box27679_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram102_run0 0 0 1 7 (-80265105305746) false).map Grid.toRows)
private def box27679_6_gram102_left : Option (Grid 12) := box27679_6_gram102_leftRows.map Grid.ofRows
private theorem box27679_6_gram102_left_eq : splitChild? row27679Orientation.signs box27679_6_gram102_run0 0 0 1 7 (-80265105305746) false = box27679_6_gram102_left := by decide +kernel

private def box27679_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram102_run0 0 0 1 7 (-80265105305746) true).map Grid.toRows)
private def box27679_6_gram102_right : Option (Grid 12) := box27679_6_gram102_rightRows.map Grid.ofRows
private theorem box27679_6_gram102_right_eq : splitChild? row27679Orientation.signs box27679_6_gram102_run0 0 0 1 7 (-80265105305746) true = box27679_6_gram102_right := by decide +kernel

private def box27679_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram102_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_6_gram103_run0 : Option (Grid 12) := box27679_6_gram103_run0Rows.map Grid.ofRows
private theorem box27679_6_gram103_run0_eq : (box27679_6_gram102_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_6_gram103_run0 := by decide +kernel

private theorem box27679_6_gram103_run : box27679_6_gram102_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_6_gram103_run0 :=
  box27679_6_gram103_run0_eq

private def box27679_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram103_run0 0 0 3 4 (156024981942009) false).map Grid.toRows)
private def box27679_6_gram103_left : Option (Grid 12) := box27679_6_gram103_leftRows.map Grid.ofRows
private theorem box27679_6_gram103_left_eq : splitChild? row27679Orientation.signs box27679_6_gram103_run0 0 0 3 4 (156024981942009) false = box27679_6_gram103_left := by decide +kernel

private def box27679_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram103_run0 0 0 3 4 (156024981942009) true).map Grid.toRows)
private def box27679_6_gram103_right : Option (Grid 12) := box27679_6_gram103_rightRows.map Grid.ofRows
private theorem box27679_6_gram103_right_eq : splitChild? row27679Orientation.signs box27679_6_gram103_run0 0 0 3 4 (156024981942009) true = box27679_6_gram103_right := by decide +kernel

private def box27679_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram103_left.bind (run row27679Orientation.signs 7 0x9140765391439043804354314031))).map Grid.toRows)
private def box27679_6_gram104_run0 : Option (Grid 12) := box27679_6_gram104_run0Rows.map Grid.ofRows
private theorem box27679_6_gram104_run0_eq : (box27679_6_gram103_left.bind (run row27679Orientation.signs 7 0x9140765391439043804354314031)) = box27679_6_gram104_run0 := by decide +kernel

private theorem box27679_6_gram104_run : box27679_6_gram103_left.bind (run row27679Orientation.signs 7 0x9140765391439043804354314031) = box27679_6_gram104_run0 :=
  box27679_6_gram104_run0_eq

private def box27679_6_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram104_run0 0 0 1 7 (-90298604842374) false).map Grid.toRows)
private def box27679_6_gram104_left : Option (Grid 12) := box27679_6_gram104_leftRows.map Grid.ofRows
private theorem box27679_6_gram104_left_eq : splitChild? row27679Orientation.signs box27679_6_gram104_run0 0 0 1 7 (-90298604842374) false = box27679_6_gram104_left := by decide +kernel

private def box27679_6_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram104_run0 0 0 1 7 (-90298604842374) true).map Grid.toRows)
private def box27679_6_gram104_right : Option (Grid 12) := box27679_6_gram104_rightRows.map Grid.ofRows
private theorem box27679_6_gram104_right_eq : splitChild? row27679Orientation.signs box27679_6_gram104_run0 0 0 1 7 (-90298604842374) true = box27679_6_gram104_right := by decide +kernel

private def box27679_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram104_left.bind (run row27679Orientation.signs 11 0xa387a8979840a3978471974081738073974173417041))).map Grid.toRows)
private def box27679_6_gram105_run0 : Option (Grid 12) := box27679_6_gram105_run0Rows.map Grid.ofRows
private theorem box27679_6_gram105_run0_eq : (box27679_6_gram104_left.bind (run row27679Orientation.signs 11 0xa387a8979840a3978471974081738073974173417041)) = box27679_6_gram105_run0 := by decide +kernel

private theorem box27679_6_gram105_run : box27679_6_gram104_left.bind (run row27679Orientation.signs 11 0xa387a8979840a3978471974081738073974173417041) = box27679_6_gram105_run0 :=
  box27679_6_gram105_run0_eq

private def box27679_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram105_run0 0 0 3 4 (150990086687506) false).map Grid.toRows)
private def box27679_6_gram105_left : Option (Grid 12) := box27679_6_gram105_leftRows.map Grid.ofRows
private theorem box27679_6_gram105_left_eq : splitChild? row27679Orientation.signs box27679_6_gram105_run0 0 0 3 4 (150990086687506) false = box27679_6_gram105_left := by decide +kernel

private def box27679_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram105_run0 0 0 3 4 (150990086687506) true).map Grid.toRows)
private def box27679_6_gram105_right : Option (Grid 12) := box27679_6_gram105_rightRows.map Grid.ofRows
private theorem box27679_6_gram105_right_eq : splitChild? row27679Orientation.signs box27679_6_gram105_run0 0 0 3 4 (150990086687506) true = box27679_6_gram105_right := by decide +kernel

private def box27679_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram105_left.bind (run row27679Orientation.signs 32 0x73a5a375a36575a3a67353a276327532534163b9a3875296b6845273645395718471547164318621b490927086b9b398a897a3976197b08475a381939873b6738273217375637632b7819871847197413270a397a387b193b783817380739843914390438043734170414031))).map Grid.toRows)
private def box27679_6_gram106_run0 : Option (Grid 12) := box27679_6_gram106_run0Rows.map Grid.ofRows
private theorem box27679_6_gram106_run0_eq : (box27679_6_gram105_left.bind (run row27679Orientation.signs 32 0x73a5a375a36575a3a67353a276327532534163b9a3875296b6845273645395718471547164318621b490927086b9b398a897a3976197b08475a381939873b6738273217375637632b7819871847197413270a397a387b193b783817380739843914390438043734170414031)) = box27679_6_gram106_run0 := by decide +kernel

private def box27679_6_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram106_run0.bind (run row27679Orientation.signs 22 0x73a5a375a36575a3a67353a276327532534163b9a3875296b6845273645395718471547164318621b4909270))).map Grid.toRows)
private def box27679_6_gram106_run32 : Option (Grid 12) := box27679_6_gram106_run32Rows.map Grid.ofRows
private theorem box27679_6_gram106_run32_eq : (box27679_6_gram106_run0.bind (run row27679Orientation.signs 22 0x73a5a375a36575a3a67353a276327532534163b9a3875296b6845273645395718471547164318621b4909270)) = box27679_6_gram106_run32 := by decide +kernel

private theorem box27679_6_gram106_run : box27679_6_gram105_left.bind (run row27679Orientation.signs 54 0x73a5a375a36575a3a67353a276327532534163b9a3875296b6845273645395718471547164318621b490927086b9b398a897a3976197b08475a381939873b6738273217375637632b7819871847197413270a397a387b193b783817380739843914390438043734170414031) = box27679_6_gram106_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x73a5a375a36575a3a67353a276327532534163b9a3875296b6845273645395718471547164318621b490927086b9b398a897a3976197b08475a381939873b6738273217375637632b7819871847197413270a397a387b193b783817380739843914390438043734170414031 box27679_6_gram106_run0_eq (box27679_6_gram106_run32_eq)

def box27679_6_gram106 : Tree 12 := .close 54 0x73a5a375a36575a3a67353a276327532534163b9a3875296b6845273645395718471547164318621b490927086b9b398a897a3976197b08475a381939873b6738273217375637632b7819871847197413270a397a387b193b783817380739843914390438043734170414031
private theorem box27679_6_gram106_checked : box27679_6_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram105_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram106_run (by decide +kernel)

private def box27679_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram105_right.bind (run row27679Orientation.signs 32 0x735275a152818251325185a753a781a7a387a1875296a895a975a175a36575a3a6737532957185715341a9b0927085a7a897a397a09775965296b08475a3a973827352732173763298719571847154719741b490927032709740a387a087b08475a38193817380737563984391439043734170414031))).map Grid.toRows)
private def box27679_6_gram107_run0 : Option (Grid 12) := box27679_6_gram107_run0Rows.map Grid.ofRows
private theorem box27679_6_gram107_run0_eq : (box27679_6_gram105_right.bind (run row27679Orientation.signs 32 0x735275a152818251325185a753a781a7a387a1875296a895a975a175a36575a3a6737532957185715341a9b0927085a7a897a397a09775965296b08475a3a973827352732173763298719571847154719741b490927032709740a387a087b08475a38193817380737563984391439043734170414031)) = box27679_6_gram107_run0 := by decide +kernel

private def box27679_6_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram107_run0.bind (run row27679Orientation.signs 27 0x735275a152818251325185a753a781a7a387a1875296a895a975a175a36575a3a6737532957185715341a9b0927085a7a897a397a097))).map Grid.toRows)
private def box27679_6_gram107_run32 : Option (Grid 12) := box27679_6_gram107_run32Rows.map Grid.ofRows
private theorem box27679_6_gram107_run32_eq : (box27679_6_gram107_run0.bind (run row27679Orientation.signs 27 0x735275a152818251325185a753a781a7a387a1875296a895a975a175a36575a3a6737532957185715341a9b0927085a7a897a397a097)) = box27679_6_gram107_run32 := by decide +kernel

private theorem box27679_6_gram107_run : box27679_6_gram105_right.bind (run row27679Orientation.signs 59 0x735275a152818251325185a753a781a7a387a1875296a895a975a175a36575a3a6737532957185715341a9b0927085a7a897a397a09775965296b08475a3a973827352732173763298719571847154719741b490927032709740a387a087b08475a38193817380737563984391439043734170414031) = box27679_6_gram107_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0x735275a152818251325185a753a781a7a387a1875296a895a975a175a36575a3a6737532957185715341a9b0927085a7a897a397a09775965296b08475a3a973827352732173763298719571847154719741b490927032709740a387a087b08475a38193817380737563984391439043734170414031 box27679_6_gram107_run0_eq (box27679_6_gram107_run32_eq)

def box27679_6_gram107 : Tree 12 := .close 59 0x735275a152818251325185a753a781a7a387a1875296a895a975a175a36575a3a6737532957185715341a9b0927085a7a897a397a09775965296b08475a3a973827352732173763298719571847154719741b490927032709740a387a087b08475a38193817380737563984391439043734170414031
private theorem box27679_6_gram107_checked : box27679_6_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram105_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram107_run (by decide +kernel)

def box27679_6_gram105 : Tree 12 := .split 11 0xa387a8979840a3978471974081738073974173417041 3 4 (150990086687506) box27679_6_gram106 box27679_6_gram107
private theorem box27679_6_gram105_checked : box27679_6_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram104_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram105_run box27679_6_gram105_left_eq box27679_6_gram105_right_eq box27679_6_gram106_checked box27679_6_gram107_checked

private def box27679_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram104_right.bind (run row27679Orientation.signs 3 0xa89798719741))).map Grid.toRows)
private def box27679_6_gram108_run0 : Option (Grid 12) := box27679_6_gram108_run0Rows.map Grid.ofRows
private theorem box27679_6_gram108_run0_eq : (box27679_6_gram104_right.bind (run row27679Orientation.signs 3 0xa89798719741)) = box27679_6_gram108_run0 := by decide +kernel

private theorem box27679_6_gram108_run : box27679_6_gram104_right.bind (run row27679Orientation.signs 3 0xa89798719741) = box27679_6_gram108_run0 :=
  box27679_6_gram108_run0_eq

private def box27679_6_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram108_run0 0 0 3 4 (150990086687506) false).map Grid.toRows)
private def box27679_6_gram108_left : Option (Grid 12) := box27679_6_gram108_leftRows.map Grid.ofRows
private theorem box27679_6_gram108_left_eq : splitChild? row27679Orientation.signs box27679_6_gram108_run0 0 0 3 4 (150990086687506) false = box27679_6_gram108_left := by decide +kernel

private def box27679_6_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram108_run0 0 0 3 4 (150990086687506) true).map Grid.toRows)
private def box27679_6_gram108_right : Option (Grid 12) := box27679_6_gram108_rightRows.map Grid.ofRows
private theorem box27679_6_gram108_right_eq : splitChild? row27679Orientation.signs box27679_6_gram108_run0 0 0 3 4 (150990086687506) true = box27679_6_gram108_right := by decide +kernel

private def box27679_6_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram108_left.bind (run row27679Orientation.signs 32 0x7352325175415431523153a7a38775965296a895a36575a3a673857395718571927085a7a897a39775a3a973217375637632987197413270a397a3878173984391439043734170414031))).map Grid.toRows)
private def box27679_6_gram109_run0 : Option (Grid 12) := box27679_6_gram109_run0Rows.map Grid.ofRows
private theorem box27679_6_gram109_run0_eq : (box27679_6_gram108_left.bind (run row27679Orientation.signs 32 0x7352325175415431523153a7a38775965296a895a36575a3a673857395718571927085a7a897a39775a3a973217375637632987197413270a397a3878173984391439043734170414031)) = box27679_6_gram109_run0 := by decide +kernel

private def box27679_6_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram109_run0.bind (run row27679Orientation.signs 5 0x73523251754154315231))).map Grid.toRows)
private def box27679_6_gram109_run32 : Option (Grid 12) := box27679_6_gram109_run32Rows.map Grid.ofRows
private theorem box27679_6_gram109_run32_eq : (box27679_6_gram109_run0.bind (run row27679Orientation.signs 5 0x73523251754154315231)) = box27679_6_gram109_run32 := by decide +kernel

private theorem box27679_6_gram109_run : box27679_6_gram108_left.bind (run row27679Orientation.signs 37 0x7352325175415431523153a7a38775965296a895a36575a3a673857395718571927085a7a897a39775a3a973217375637632987197413270a397a3878173984391439043734170414031) = box27679_6_gram109_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x7352325175415431523153a7a38775965296a895a36575a3a673857395718571927085a7a897a39775a3a973217375637632987197413270a397a3878173984391439043734170414031 box27679_6_gram109_run0_eq (box27679_6_gram109_run32_eq)

def box27679_6_gram109 : Tree 12 := .close 37 0x7352325175415431523153a7a38775965296a895a36575a3a673857395718571927085a7a897a39775a3a973217375637632987197413270a397a3878173984391439043734170414031
private theorem box27679_6_gram109_checked : box27679_6_gram109.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram108_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram109_run (by decide +kernel)

private def box27679_6_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram108_right.bind (run row27679Orientation.signs 32 0x7532325175415431523153a7a38775965296a895a36575a3a67395718571927085a7a39775a3a97321737563763297413270a397a3878173984391439043734170414031))).map Grid.toRows)
private def box27679_6_gram110_run0 : Option (Grid 12) := box27679_6_gram110_run0Rows.map Grid.ofRows
private theorem box27679_6_gram110_run0_eq : (box27679_6_gram108_right.bind (run row27679Orientation.signs 32 0x7532325175415431523153a7a38775965296a895a36575a3a67395718571927085a7a39775a3a97321737563763297413270a397a3878173984391439043734170414031)) = box27679_6_gram110_run0 := by decide +kernel

private def box27679_6_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram110_run0.bind (run row27679Orientation.signs 2 0x75323251))).map Grid.toRows)
private def box27679_6_gram110_run32 : Option (Grid 12) := box27679_6_gram110_run32Rows.map Grid.ofRows
private theorem box27679_6_gram110_run32_eq : (box27679_6_gram110_run0.bind (run row27679Orientation.signs 2 0x75323251)) = box27679_6_gram110_run32 := by decide +kernel

private theorem box27679_6_gram110_run : box27679_6_gram108_right.bind (run row27679Orientation.signs 34 0x7532325175415431523153a7a38775965296a895a36575a3a67395718571927085a7a39775a3a97321737563763297413270a397a3878173984391439043734170414031) = box27679_6_gram110_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x7532325175415431523153a7a38775965296a895a36575a3a67395718571927085a7a39775a3a97321737563763297413270a397a3878173984391439043734170414031 box27679_6_gram110_run0_eq (box27679_6_gram110_run32_eq)

def box27679_6_gram110 : Tree 12 := .close 34 0x7532325175415431523153a7a38775965296a895a36575a3a67395718571927085a7a39775a3a97321737563763297413270a397a3878173984391439043734170414031
private theorem box27679_6_gram110_checked : box27679_6_gram110.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram108_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram110_run (by decide +kernel)

def box27679_6_gram108 : Tree 12 := .split 3 0xa89798719741 3 4 (150990086687506) box27679_6_gram109 box27679_6_gram110
private theorem box27679_6_gram108_checked : box27679_6_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram104_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram108_run box27679_6_gram108_left_eq box27679_6_gram108_right_eq box27679_6_gram109_checked box27679_6_gram110_checked

def box27679_6_gram104 : Tree 12 := .split 7 0x9140765391439043804354314031 1 7 (-90298604842374) box27679_6_gram105 box27679_6_gram108
private theorem box27679_6_gram104_checked : box27679_6_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram103_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram104_run box27679_6_gram104_left_eq box27679_6_gram104_right_eq box27679_6_gram105_checked box27679_6_gram108_checked

private def box27679_6_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram103_right.bind (run row27679Orientation.signs 5 0x98319140914390434031))).map Grid.toRows)
private def box27679_6_gram111_run0 : Option (Grid 12) := box27679_6_gram111_run0Rows.map Grid.ofRows
private theorem box27679_6_gram111_run0_eq : (box27679_6_gram103_right.bind (run row27679Orientation.signs 5 0x98319140914390434031)) = box27679_6_gram111_run0 := by decide +kernel

private theorem box27679_6_gram111_run : box27679_6_gram103_right.bind (run row27679Orientation.signs 5 0x98319140914390434031) = box27679_6_gram111_run0 :=
  box27679_6_gram111_run0_eq

private def box27679_6_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram111_run0 0 0 1 7 (-90298604842374) false).map Grid.toRows)
private def box27679_6_gram111_left : Option (Grid 12) := box27679_6_gram111_leftRows.map Grid.ofRows
private theorem box27679_6_gram111_left_eq : splitChild? row27679Orientation.signs box27679_6_gram111_run0 0 0 1 7 (-90298604842374) false = box27679_6_gram111_left := by decide +kernel

private def box27679_6_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram111_run0 0 0 1 7 (-90298604842374) true).map Grid.toRows)
private def box27679_6_gram111_right : Option (Grid 12) := box27679_6_gram111_rightRows.map Grid.ofRows
private theorem box27679_6_gram111_right_eq : splitChild? row27679Orientation.signs box27679_6_gram111_run0 0 0 1 7 (-90298604842374) true = box27679_6_gram111_right := by decide +kernel

private def box27679_6_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram111_left.bind (run row27679Orientation.signs 4 0xa897974097417041))).map Grid.toRows)
private def box27679_6_gram112_run0 : Option (Grid 12) := box27679_6_gram112_run0Rows.map Grid.ofRows
private theorem box27679_6_gram112_run0_eq : (box27679_6_gram111_left.bind (run row27679Orientation.signs 4 0xa897974097417041)) = box27679_6_gram112_run0 := by decide +kernel

private theorem box27679_6_gram112_run : box27679_6_gram111_left.bind (run row27679Orientation.signs 4 0xa897974097417041) = box27679_6_gram112_run0 :=
  box27679_6_gram112_run0_eq

private def box27679_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram112_run0 0 0 3 4 (161059877196512) false).map Grid.toRows)
private def box27679_6_gram112_left : Option (Grid 12) := box27679_6_gram112_leftRows.map Grid.ofRows
private theorem box27679_6_gram112_left_eq : splitChild? row27679Orientation.signs box27679_6_gram112_run0 0 0 3 4 (161059877196512) false = box27679_6_gram112_left := by decide +kernel

private def box27679_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram112_run0 0 0 3 4 (161059877196512) true).map Grid.toRows)
private def box27679_6_gram112_right : Option (Grid 12) := box27679_6_gram112_rightRows.map Grid.ofRows
private theorem box27679_6_gram112_right_eq : splitChild? row27679Orientation.signs box27679_6_gram112_run0 0 0 3 4 (161059877196512) true = box27679_6_gram112_right := by decide +kernel

private def box27679_6_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram112_left.bind (run row27679Orientation.signs 32 0x21a5a175217575a352a3a273a173a3527532a3875296a895a365a67395718571927085a7a897a39775a352a3a97375637632987197413270a397a387984391439043734170414031))).map Grid.toRows)
private def box27679_6_gram113_run0 : Option (Grid 12) := box27679_6_gram113_run0Rows.map Grid.ofRows
private theorem box27679_6_gram113_run0_eq : (box27679_6_gram112_left.bind (run row27679Orientation.signs 32 0x21a5a175217575a352a3a273a173a3527532a3875296a895a365a67395718571927085a7a897a39775a352a3a97375637632987197413270a397a387984391439043734170414031)) = box27679_6_gram113_run0 := by decide +kernel

private def box27679_6_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram113_run0.bind (run row27679Orientation.signs 4 0x21a5a175217575a3))).map Grid.toRows)
private def box27679_6_gram113_run32 : Option (Grid 12) := box27679_6_gram113_run32Rows.map Grid.ofRows
private theorem box27679_6_gram113_run32_eq : (box27679_6_gram113_run0.bind (run row27679Orientation.signs 4 0x21a5a175217575a3)) = box27679_6_gram113_run32 := by decide +kernel

private theorem box27679_6_gram113_run : box27679_6_gram112_left.bind (run row27679Orientation.signs 36 0x21a5a175217575a352a3a273a173a3527532a3875296a895a365a67395718571927085a7a897a39775a352a3a97375637632987197413270a397a387984391439043734170414031) = box27679_6_gram113_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x21a5a175217575a352a3a273a173a3527532a3875296a895a365a67395718571927085a7a897a39775a352a3a97375637632987197413270a397a387984391439043734170414031 box27679_6_gram113_run0_eq (box27679_6_gram113_run32_eq)

def box27679_6_gram113 : Tree 12 := .close 36 0x21a5a175217575a352a3a273a173a3527532a3875296a895a365a67395718571927085a7a897a39775a352a3a97375637632987197413270a397a387984391439043734170414031
private theorem box27679_6_gram113_checked : box27679_6_gram113.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram112_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram113_run (by decide +kernel)

private def box27679_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram112_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471a821b490a187a165b084a673a173a821a321b490a387a165b084a673a132b490a897a3976197b08421737632827197413270a387914390438043734170414031))).map Grid.toRows)
private def box27679_6_gram114_run0 : Option (Grid 12) := box27679_6_gram114_run0Rows.map Grid.ofRows
private theorem box27679_6_gram114_run0_eq : (box27679_6_gram112_right.bind (run row27679Orientation.signs 32 0xa8b4a871a471a821b490a187a165b084a673a173a821a321b490a387a165b084a673a132b490a897a3976197b08421737632827197413270a387914390438043734170414031)) = box27679_6_gram114_run0 := by decide +kernel

private def box27679_6_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram114_run0.bind (run row27679Orientation.signs 3 0xa8b4a871a471))).map Grid.toRows)
private def box27679_6_gram114_run32 : Option (Grid 12) := box27679_6_gram114_run32Rows.map Grid.ofRows
private theorem box27679_6_gram114_run32_eq : (box27679_6_gram114_run0.bind (run row27679Orientation.signs 3 0xa8b4a871a471)) = box27679_6_gram114_run32 := by decide +kernel

private theorem box27679_6_gram114_run : box27679_6_gram112_right.bind (run row27679Orientation.signs 35 0xa8b4a871a471a821b490a187a165b084a673a173a821a321b490a387a165b084a673a132b490a897a3976197b08421737632827197413270a387914390438043734170414031) = box27679_6_gram114_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0xa8b4a871a471a821b490a187a165b084a673a173a821a321b490a387a165b084a673a132b490a897a3976197b08421737632827197413270a387914390438043734170414031 box27679_6_gram114_run0_eq (box27679_6_gram114_run32_eq)

def box27679_6_gram114 : Tree 12 := .close 35 0xa8b4a871a471a821b490a187a165b084a673a173a821a321b490a387a165b084a673a132b490a897a3976197b08421737632827197413270a387914390438043734170414031
private theorem box27679_6_gram114_checked : box27679_6_gram114.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram112_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram114_run (by decide +kernel)

def box27679_6_gram112 : Tree 12 := .split 4 0xa897974097417041 3 4 (161059877196512) box27679_6_gram113 box27679_6_gram114
private theorem box27679_6_gram112_checked : box27679_6_gram112.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram111_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram112_run box27679_6_gram112_left_eq box27679_6_gram112_right_eq box27679_6_gram113_checked box27679_6_gram114_checked

private def box27679_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram111_right.bind (run row27679Orientation.signs 2 0xa8979741))).map Grid.toRows)
private def box27679_6_gram115_run0 : Option (Grid 12) := box27679_6_gram115_run0Rows.map Grid.ofRows
private theorem box27679_6_gram115_run0_eq : (box27679_6_gram111_right.bind (run row27679Orientation.signs 2 0xa8979741)) = box27679_6_gram115_run0 := by decide +kernel

private theorem box27679_6_gram115_run : box27679_6_gram111_right.bind (run row27679Orientation.signs 2 0xa8979741) = box27679_6_gram115_run0 :=
  box27679_6_gram115_run0_eq

private def box27679_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram115_run0 0 0 3 4 (161059877196512) false).map Grid.toRows)
private def box27679_6_gram115_left : Option (Grid 12) := box27679_6_gram115_leftRows.map Grid.ofRows
private theorem box27679_6_gram115_left_eq : splitChild? row27679Orientation.signs box27679_6_gram115_run0 0 0 3 4 (161059877196512) false = box27679_6_gram115_left := by decide +kernel

private def box27679_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram115_run0 0 0 3 4 (161059877196512) true).map Grid.toRows)
private def box27679_6_gram115_right : Option (Grid 12) := box27679_6_gram115_rightRows.map Grid.ofRows
private theorem box27679_6_gram115_right_eq : splitChild? row27679Orientation.signs box27679_6_gram115_run0 0 0 3 4 (161059877196512) true = box27679_6_gram115_right := by decide +kernel

private def box27679_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram115_left.bind (run row27679Orientation.signs 32 0x70627651605175415041543153a7a3877596a8956175a965a36575a3a6739571857185a7a89761976097a36575a3a973a67375637632987197413270a397a38798439143734170414031))).map Grid.toRows)
private def box27679_6_gram116_run0 : Option (Grid 12) := box27679_6_gram116_run0Rows.map Grid.ofRows
private theorem box27679_6_gram116_run0_eq : (box27679_6_gram115_left.bind (run row27679Orientation.signs 32 0x70627651605175415041543153a7a3877596a8956175a965a36575a3a6739571857185a7a89761976097a36575a3a973a67375637632987197413270a397a38798439143734170414031)) = box27679_6_gram116_run0 := by decide +kernel

private def box27679_6_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram116_run0.bind (run row27679Orientation.signs 5 0x70627651605175415041))).map Grid.toRows)
private def box27679_6_gram116_run32 : Option (Grid 12) := box27679_6_gram116_run32Rows.map Grid.ofRows
private theorem box27679_6_gram116_run32_eq : (box27679_6_gram116_run0.bind (run row27679Orientation.signs 5 0x70627651605175415041)) = box27679_6_gram116_run32 := by decide +kernel

private theorem box27679_6_gram116_run : box27679_6_gram115_left.bind (run row27679Orientation.signs 37 0x70627651605175415041543153a7a3877596a8956175a965a36575a3a6739571857185a7a89761976097a36575a3a973a67375637632987197413270a397a38798439143734170414031) = box27679_6_gram116_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x70627651605175415041543153a7a3877596a8956175a965a36575a3a6739571857185a7a89761976097a36575a3a973a67375637632987197413270a397a38798439143734170414031 box27679_6_gram116_run0_eq (box27679_6_gram116_run32_eq)

def box27679_6_gram116 : Tree 12 := .close 37 0x70627651605175415041543153a7a3877596a8956175a965a36575a3a6739571857185a7a89761976097a36575a3a973a67375637632987197413270a397a38798439143734170414031
private theorem box27679_6_gram116_checked : box27679_6_gram116.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram115_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram116_run (by decide +kernel)

private def box27679_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram115_right.bind (run row27679Orientation.signs 30 0x81a7a187a165a854a6738571a4715471a37185a7a387a365a16575a3a673a132a897a3976197217375637632974198313270a3879143734170414031))).map Grid.toRows)
private def box27679_6_gram117_run0 : Option (Grid 12) := box27679_6_gram117_run0Rows.map Grid.ofRows
private theorem box27679_6_gram117_run0_eq : (box27679_6_gram115_right.bind (run row27679Orientation.signs 30 0x81a7a187a165a854a6738571a4715471a37185a7a387a365a16575a3a673a132a897a3976197217375637632974198313270a3879143734170414031)) = box27679_6_gram117_run0 := by decide +kernel

private theorem box27679_6_gram117_run : box27679_6_gram115_right.bind (run row27679Orientation.signs 30 0x81a7a187a165a854a6738571a4715471a37185a7a387a365a16575a3a673a132a897a3976197217375637632974198313270a3879143734170414031) = box27679_6_gram117_run0 :=
  box27679_6_gram117_run0_eq

def box27679_6_gram117 : Tree 12 := .close 30 0x81a7a187a165a854a6738571a4715471a37185a7a387a365a16575a3a673a132a897a3976197217375637632974198313270a3879143734170414031
private theorem box27679_6_gram117_checked : box27679_6_gram117.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram115_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram117_run (by decide +kernel)

def box27679_6_gram115 : Tree 12 := .split 2 0xa8979741 3 4 (161059877196512) box27679_6_gram116 box27679_6_gram117
private theorem box27679_6_gram115_checked : box27679_6_gram115.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram111_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram115_run box27679_6_gram115_left_eq box27679_6_gram115_right_eq box27679_6_gram116_checked box27679_6_gram117_checked

def box27679_6_gram111 : Tree 12 := .split 5 0x98319140914390434031 1 7 (-90298604842374) box27679_6_gram112 box27679_6_gram115
private theorem box27679_6_gram111_checked : box27679_6_gram111.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram103_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram111_run box27679_6_gram111_left_eq box27679_6_gram111_right_eq box27679_6_gram112_checked box27679_6_gram115_checked

def box27679_6_gram103 : Tree 12 := .split 2 0x70317341 3 4 (156024981942009) box27679_6_gram104 box27679_6_gram111
private theorem box27679_6_gram103_checked : box27679_6_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram102_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram103_run box27679_6_gram103_left_eq box27679_6_gram103_right_eq box27679_6_gram104_checked box27679_6_gram111_checked

private def box27679_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram102_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_6_gram118_run0 : Option (Grid 12) := box27679_6_gram118_run0Rows.map Grid.ofRows
private theorem box27679_6_gram118_run0_eq : (box27679_6_gram102_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_6_gram118_run0 := by decide +kernel

private theorem box27679_6_gram118_run : box27679_6_gram102_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_6_gram118_run0 :=
  box27679_6_gram118_run0_eq

private def box27679_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram118_run0 0 0 3 4 (156024981942009) false).map Grid.toRows)
private def box27679_6_gram118_left : Option (Grid 12) := box27679_6_gram118_leftRows.map Grid.ofRows
private theorem box27679_6_gram118_left_eq : splitChild? row27679Orientation.signs box27679_6_gram118_run0 0 0 3 4 (156024981942009) false = box27679_6_gram118_left := by decide +kernel

private def box27679_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram118_run0 0 0 3 4 (156024981942009) true).map Grid.toRows)
private def box27679_6_gram118_right : Option (Grid 12) := box27679_6_gram118_rightRows.map Grid.ofRows
private theorem box27679_6_gram118_right_eq : splitChild? row27679Orientation.signs box27679_6_gram118_run0 0 0 3 4 (156024981942009) true = box27679_6_gram118_right := by decide +kernel

private def box27679_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram118_left.bind (run row27679Orientation.signs 10 0xb7409140b084b193765391439043804370414031))).map Grid.toRows)
private def box27679_6_gram119_run0 : Option (Grid 12) := box27679_6_gram119_run0Rows.map Grid.ofRows
private theorem box27679_6_gram119_run0_eq : (box27679_6_gram118_left.bind (run row27679Orientation.signs 10 0xb7409140b084b193765391439043804370414031)) = box27679_6_gram119_run0 := by decide +kernel

private theorem box27679_6_gram119_run : box27679_6_gram118_left.bind (run row27679Orientation.signs 10 0xb7409140b084b193765391439043804370414031) = box27679_6_gram119_run0 :=
  box27679_6_gram119_run0_eq

private def box27679_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram119_run0 0 0 1 7 (-70231605769118) false).map Grid.toRows)
private def box27679_6_gram119_left : Option (Grid 12) := box27679_6_gram119_leftRows.map Grid.ofRows
private theorem box27679_6_gram119_left_eq : splitChild? row27679Orientation.signs box27679_6_gram119_run0 0 0 1 7 (-70231605769118) false = box27679_6_gram119_left := by decide +kernel

private def box27679_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram119_run0 0 0 1 7 (-70231605769118) true).map Grid.toRows)
private def box27679_6_gram119_right : Option (Grid 12) := box27679_6_gram119_rightRows.map Grid.ofRows
private theorem box27679_6_gram119_right_eq : splitChild? row27679Orientation.signs box27679_6_gram119_run0 0 0 1 7 (-70231605769118) true = box27679_6_gram119_right := by decide +kernel

private def box27679_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram119_left.bind (run row27679Orientation.signs 8 0xa3873270a897a3979871974173417041))).map Grid.toRows)
private def box27679_6_gram120_run0 : Option (Grid 12) := box27679_6_gram120_run0Rows.map Grid.ofRows
private theorem box27679_6_gram120_run0_eq : (box27679_6_gram119_left.bind (run row27679Orientation.signs 8 0xa3873270a897a3979871974173417041)) = box27679_6_gram120_run0 := by decide +kernel

private theorem box27679_6_gram120_run : box27679_6_gram119_left.bind (run row27679Orientation.signs 8 0xa3873270a897a3979871974173417041) = box27679_6_gram120_run0 :=
  box27679_6_gram120_run0_eq

private def box27679_6_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram120_run0 0 0 3 4 (150990086687506) false).map Grid.toRows)
private def box27679_6_gram120_left : Option (Grid 12) := box27679_6_gram120_leftRows.map Grid.ofRows
private theorem box27679_6_gram120_left_eq : splitChild? row27679Orientation.signs box27679_6_gram120_run0 0 0 3 4 (150990086687506) false = box27679_6_gram120_left := by decide +kernel

private def box27679_6_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram120_run0 0 0 3 4 (150990086687506) true).map Grid.toRows)
private def box27679_6_gram120_right : Option (Grid 12) := box27679_6_gram120_rightRows.map Grid.ofRows
private theorem box27679_6_gram120_right_eq : splitChild? row27679Orientation.signs box27679_6_gram120_run0 0 0 3 4 (150990086687506) true = box27679_6_gram120_right := by decide +kernel

private def box27679_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram120_left.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a371a387a187a895a165a973a673a8327632957185719741327085a7a3976197a38775a3827381737563984391437632734170414031))).map Grid.toRows)
private def box27679_6_gram121_run0 : Option (Grid 12) := box27679_6_gram121_run0Rows.map Grid.ofRows
private theorem box27679_6_gram121_run0_eq : (box27679_6_gram120_left.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a371a387a187a895a165a973a673a8327632957185719741327085a7a3976197a38775a3827381737563984391437632734170414031)) = box27679_6_gram121_run0 := by decide +kernel

private theorem box27679_6_gram121_run : box27679_6_gram120_left.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a371a387a187a895a165a973a673a8327632957185719741327085a7a3976197a38775a3827381737563984391437632734170414031) = box27679_6_gram121_run0 :=
  box27679_6_gram121_run0_eq

def box27679_6_gram121 : Tree 12 := .close 32 0x719661a576a3a673a653a371a387a187a895a165a973a673a8327632957185719741327085a7a3976197a38775a3827381737563984391437632734170414031
private theorem box27679_6_gram121_checked : box27679_6_gram121.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram120_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram121_run (by decide +kernel)

private def box27679_6_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram120_right.bind (run row27679Orientation.signs 28 0x716575a3a37153716197a387a1877596a895a17575a3a97375637632957185719741327085a7a38775a37563984391437632734170414031))).map Grid.toRows)
private def box27679_6_gram122_run0 : Option (Grid 12) := box27679_6_gram122_run0Rows.map Grid.ofRows
private theorem box27679_6_gram122_run0_eq : (box27679_6_gram120_right.bind (run row27679Orientation.signs 28 0x716575a3a37153716197a387a1877596a895a17575a3a97375637632957185719741327085a7a38775a37563984391437632734170414031)) = box27679_6_gram122_run0 := by decide +kernel

private theorem box27679_6_gram122_run : box27679_6_gram120_right.bind (run row27679Orientation.signs 28 0x716575a3a37153716197a387a1877596a895a17575a3a97375637632957185719741327085a7a38775a37563984391437632734170414031) = box27679_6_gram122_run0 :=
  box27679_6_gram122_run0_eq

def box27679_6_gram122 : Tree 12 := .close 28 0x716575a3a37153716197a387a1877596a895a17575a3a97375637632957185719741327085a7a38775a37563984391437632734170414031
private theorem box27679_6_gram122_checked : box27679_6_gram122.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram120_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram122_run (by decide +kernel)

def box27679_6_gram120 : Tree 12 := .split 8 0xa3873270a897a3979871974173417041 3 4 (150990086687506) box27679_6_gram121 box27679_6_gram122
private theorem box27679_6_gram120_checked : box27679_6_gram120.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram119_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram120_run box27679_6_gram120_left_eq box27679_6_gram120_right_eq box27679_6_gram121_checked box27679_6_gram122_checked

private def box27679_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram119_right.bind (run row27679Orientation.signs 32 0x3196917676a563a561a5a675976576a375a37563a65353416197a387a187a36576a3a673a653a87195715471a371a85185a7a17575a375638571a3715341a187a17575a3a13254712130a3877563763253413270a8b7a397b7815471974173417041))).map Grid.toRows)
private def box27679_6_gram123_run0 : Option (Grid 12) := box27679_6_gram123_run0Rows.map Grid.ofRows
private theorem box27679_6_gram123_run0_eq : (box27679_6_gram119_right.bind (run row27679Orientation.signs 32 0x3196917676a563a561a5a675976576a375a37563a65353416197a387a187a36576a3a673a653a87195715471a371a85185a7a17575a375638571a3715341a187a17575a3a13254712130a3877563763253413270a8b7a397b7815471974173417041)) = box27679_6_gram123_run0 := by decide +kernel

private def box27679_6_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram123_run0.bind (run row27679Orientation.signs 17 0x3196917676a563a561a5a675976576a375a37563a65353416197a387a187a36576a3))).map Grid.toRows)
private def box27679_6_gram123_run32 : Option (Grid 12) := box27679_6_gram123_run32Rows.map Grid.ofRows
private theorem box27679_6_gram123_run32_eq : (box27679_6_gram123_run0.bind (run row27679Orientation.signs 17 0x3196917676a563a561a5a675976576a375a37563a65353416197a387a187a36576a3)) = box27679_6_gram123_run32 := by decide +kernel

private theorem box27679_6_gram123_run : box27679_6_gram119_right.bind (run row27679Orientation.signs 49 0x3196917676a563a561a5a675976576a375a37563a65353416197a387a187a36576a3a673a653a87195715471a371a85185a7a17575a375638571a3715341a187a17575a3a13254712130a3877563763253413270a8b7a397b7815471974173417041) = box27679_6_gram123_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x3196917676a563a561a5a675976576a375a37563a65353416197a387a187a36576a3a673a653a87195715471a371a85185a7a17575a375638571a3715341a187a17575a3a13254712130a3877563763253413270a8b7a397b7815471974173417041 box27679_6_gram123_run0_eq (box27679_6_gram123_run32_eq)

def box27679_6_gram123 : Tree 12 := .close 49 0x3196917676a563a561a5a675976576a375a37563a65353416197a387a187a36576a3a673a653a87195715471a371a85185a7a17575a375638571a3715341a187a17575a3a13254712130a3877563763253413270a8b7a397b7815471974173417041
private theorem box27679_6_gram123_checked : box27679_6_gram123.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram119_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram123_run (by decide +kernel)

def box27679_6_gram119 : Tree 12 := .split 10 0xb7409140b084b193765391439043804370414031 1 7 (-70231605769118) box27679_6_gram120 box27679_6_gram123
private theorem box27679_6_gram119_checked : box27679_6_gram119.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram118_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram119_run box27679_6_gram119_left_eq box27679_6_gram119_right_eq box27679_6_gram120_checked box27679_6_gram123_checked

private def box27679_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram118_right.bind (run row27679Orientation.signs 13 0x9840b7409140b184b084b1938193984391439043804370414031))).map Grid.toRows)
private def box27679_6_gram124_run0 : Option (Grid 12) := box27679_6_gram124_run0Rows.map Grid.ofRows
private theorem box27679_6_gram124_run0_eq : (box27679_6_gram118_right.bind (run row27679Orientation.signs 13 0x9840b7409140b184b084b1938193984391439043804370414031)) = box27679_6_gram124_run0 := by decide +kernel

private theorem box27679_6_gram124_run : box27679_6_gram118_right.bind (run row27679Orientation.signs 13 0x9840b7409140b184b084b1938193984391439043804370414031) = box27679_6_gram124_run0 :=
  box27679_6_gram124_run0_eq

private def box27679_6_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram124_run0 0 0 1 7 (-70231605769118) false).map Grid.toRows)
private def box27679_6_gram124_left : Option (Grid 12) := box27679_6_gram124_leftRows.map Grid.ofRows
private theorem box27679_6_gram124_left_eq : splitChild? row27679Orientation.signs box27679_6_gram124_run0 0 0 1 7 (-70231605769118) false = box27679_6_gram124_left := by decide +kernel

private def box27679_6_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram124_run0 0 0 1 7 (-70231605769118) true).map Grid.toRows)
private def box27679_6_gram124_right : Option (Grid 12) := box27679_6_gram124_rightRows.map Grid.ofRows
private theorem box27679_6_gram124_right_eq : splitChild? row27679Orientation.signs box27679_6_gram124_run0 0 0 1 7 (-70231605769118) true = box27679_6_gram124_right := by decide +kernel

private def box27679_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram124_left.bind (run row27679Orientation.signs 9 0x7563867276323270a897a397974173417041))).map Grid.toRows)
private def box27679_6_gram125_run0 : Option (Grid 12) := box27679_6_gram125_run0Rows.map Grid.ofRows
private theorem box27679_6_gram125_run0_eq : (box27679_6_gram124_left.bind (run row27679Orientation.signs 9 0x7563867276323270a897a397974173417041)) = box27679_6_gram125_run0 := by decide +kernel

private theorem box27679_6_gram125_run : box27679_6_gram124_left.bind (run row27679Orientation.signs 9 0x7563867276323270a897a397974173417041) = box27679_6_gram125_run0 :=
  box27679_6_gram125_run0_eq

private def box27679_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram125_run0 0 0 3 4 (161059877196512) false).map Grid.toRows)
private def box27679_6_gram125_left : Option (Grid 12) := box27679_6_gram125_leftRows.map Grid.ofRows
private theorem box27679_6_gram125_left_eq : splitChild? row27679Orientation.signs box27679_6_gram125_run0 0 0 3 4 (161059877196512) false = box27679_6_gram125_left := by decide +kernel

private def box27679_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_6_gram125_run0 0 0 3 4 (161059877196512) true).map Grid.toRows)
private def box27679_6_gram125_right : Option (Grid 12) := box27679_6_gram125_rightRows.map Grid.ofRows
private theorem box27679_6_gram125_right_eq : splitChild? row27679Orientation.signs box27679_6_gram125_run0 0 0 3 4 (161059877196512) true = box27679_6_gram125_right := by decide +kernel

private def box27679_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram125_left.bind (run row27679Orientation.signs 25 0x7196617575a37563a37153716197a175a36575a3a67375637632a132974153413270a397a387217391435471734170414031))).map Grid.toRows)
private def box27679_6_gram126_run0 : Option (Grid 12) := box27679_6_gram126_run0Rows.map Grid.ofRows
private theorem box27679_6_gram126_run0_eq : (box27679_6_gram125_left.bind (run row27679Orientation.signs 25 0x7196617575a37563a37153716197a175a36575a3a67375637632a132974153413270a397a387217391435471734170414031)) = box27679_6_gram126_run0 := by decide +kernel

private theorem box27679_6_gram126_run : box27679_6_gram125_left.bind (run row27679Orientation.signs 25 0x7196617575a37563a37153716197a175a36575a3a67375637632a132974153413270a397a387217391435471734170414031) = box27679_6_gram126_run0 :=
  box27679_6_gram126_run0_eq

def box27679_6_gram126 : Tree 12 := .close 25 0x7196617575a37563a37153716197a175a36575a3a67375637632a132974153413270a397a387217391435471734170414031
private theorem box27679_6_gram126_checked : box27679_6_gram126.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram125_left = true :=
  Tree.checkToFrom_close_eq box27679_6_gram126_run (by decide +kernel)

private def box27679_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram125_right.bind (run row27679Orientation.signs 32 0xa681a8718671a651863181a7a18761a5a165a673a173a863a6538671a371534186b96197a365a165b673a67361737632a132b7815471974198313270a3872173756398439143734170414031))).map Grid.toRows)
private def box27679_6_gram127_run0 : Option (Grid 12) := box27679_6_gram127_run0Rows.map Grid.ofRows
private theorem box27679_6_gram127_run0_eq : (box27679_6_gram125_right.bind (run row27679Orientation.signs 32 0xa681a8718671a651863181a7a18761a5a165a673a173a863a6538671a371534186b96197a365a165b673a67361737632a132b7815471974198313270a3872173756398439143734170414031)) = box27679_6_gram127_run0 := by decide +kernel

private def box27679_6_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram127_run0.bind (run row27679Orientation.signs 6 0xa681a8718671a651863181a7))).map Grid.toRows)
private def box27679_6_gram127_run32 : Option (Grid 12) := box27679_6_gram127_run32Rows.map Grid.ofRows
private theorem box27679_6_gram127_run32_eq : (box27679_6_gram127_run0.bind (run row27679Orientation.signs 6 0xa681a8718671a651863181a7)) = box27679_6_gram127_run32 := by decide +kernel

private theorem box27679_6_gram127_run : box27679_6_gram125_right.bind (run row27679Orientation.signs 38 0xa681a8718671a651863181a7a18761a5a165a673a173a863a6538671a371534186b96197a365a165b673a67361737632a132b7815471974198313270a3872173756398439143734170414031) = box27679_6_gram127_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa681a8718671a651863181a7a18761a5a165a673a173a863a6538671a371534186b96197a365a165b673a67361737632a132b7815471974198313270a3872173756398439143734170414031 box27679_6_gram127_run0_eq (box27679_6_gram127_run32_eq)

def box27679_6_gram127 : Tree 12 := .close 38 0xa681a8718671a651863181a7a18761a5a165a673a173a863a6538671a371534186b96197a365a165b673a67361737632a132b7815471974198313270a3872173756398439143734170414031
private theorem box27679_6_gram127_checked : box27679_6_gram127.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram125_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram127_run (by decide +kernel)

def box27679_6_gram125 : Tree 12 := .split 9 0x7563867276323270a897a397974173417041 3 4 (161059877196512) box27679_6_gram126 box27679_6_gram127
private theorem box27679_6_gram125_checked : box27679_6_gram125.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram124_left = true :=
  Tree.checkToFrom_split_eq box27679_6_gram125_run box27679_6_gram125_left_eq box27679_6_gram125_right_eq box27679_6_gram126_checked box27679_6_gram127_checked

private def box27679_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram124_right.bind (run row27679Orientation.signs 32 0x976197417631762171a561a521a5a175a67352737563526375a1a3415341a187a895a365a165a673a97195718571a4715471a37185a7a187a16575a3a673a17375635341a365a6735471a36575635341a67354712130a3876173756376323270a8b7a397b781974173417041))).map Grid.toRows)
private def box27679_6_gram128_run0 : Option (Grid 12) := box27679_6_gram128_run0Rows.map Grid.ofRows
private theorem box27679_6_gram128_run0_eq : (box27679_6_gram124_right.bind (run row27679Orientation.signs 32 0x976197417631762171a561a521a5a175a67352737563526375a1a3415341a187a895a365a165a673a97195718571a4715471a37185a7a187a16575a3a673a17375635341a365a6735471a36575635341a67354712130a3876173756376323270a8b7a397b781974173417041)) = box27679_6_gram128_run0 := by decide +kernel

private def box27679_6_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_6_gram128_run0.bind (run row27679Orientation.signs 22 0x976197417631762171a561a521a5a175a67352737563526375a1a3415341a187a895a365a165a673a9719571))).map Grid.toRows)
private def box27679_6_gram128_run32 : Option (Grid 12) := box27679_6_gram128_run32Rows.map Grid.ofRows
private theorem box27679_6_gram128_run32_eq : (box27679_6_gram128_run0.bind (run row27679Orientation.signs 22 0x976197417631762171a561a521a5a175a67352737563526375a1a3415341a187a895a365a165a673a9719571)) = box27679_6_gram128_run32 := by decide +kernel

private theorem box27679_6_gram128_run : box27679_6_gram124_right.bind (run row27679Orientation.signs 54 0x976197417631762171a561a521a5a175a67352737563526375a1a3415341a187a895a365a165a673a97195718571a4715471a37185a7a187a16575a3a673a17375635341a365a6735471a36575635341a67354712130a3876173756376323270a8b7a397b781974173417041) = box27679_6_gram128_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x976197417631762171a561a521a5a175a67352737563526375a1a3415341a187a895a365a165a673a97195718571a4715471a37185a7a187a16575a3a673a17375635341a365a6735471a36575635341a67354712130a3876173756376323270a8b7a397b781974173417041 box27679_6_gram128_run0_eq (box27679_6_gram128_run32_eq)

def box27679_6_gram128 : Tree 12 := .close 54 0x976197417631762171a561a521a5a175a67352737563526375a1a3415341a187a895a365a165a673a97195718571a4715471a37185a7a187a16575a3a673a17375635341a365a6735471a36575635341a67354712130a3876173756376323270a8b7a397b781974173417041
private theorem box27679_6_gram128_checked : box27679_6_gram128.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram124_right = true :=
  Tree.checkToFrom_close_eq box27679_6_gram128_run (by decide +kernel)

def box27679_6_gram124 : Tree 12 := .split 13 0x9840b7409140b184b084b1938193984391439043804370414031 1 7 (-70231605769118) box27679_6_gram125 box27679_6_gram128
private theorem box27679_6_gram124_checked : box27679_6_gram124.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram118_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram124_run box27679_6_gram124_left_eq box27679_6_gram124_right_eq box27679_6_gram125_checked box27679_6_gram128_checked

def box27679_6_gram118 : Tree 12 := .split 2 0x70317341 3 4 (156024981942009) box27679_6_gram119 box27679_6_gram124
private theorem box27679_6_gram118_checked : box27679_6_gram118.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram102_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram118_run box27679_6_gram118_left_eq box27679_6_gram118_right_eq box27679_6_gram119_checked box27679_6_gram124_checked

def box27679_6_gram102 : Tree 12 := .split 1 0xb384 1 7 (-80265105305746) box27679_6_gram103 box27679_6_gram118
theorem box27679_6_gram102_checked : box27679_6_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_6_gram74_right = true :=
  Tree.checkToFrom_split_eq box27679_6_gram102_run box27679_6_gram102_left_eq box27679_6_gram102_right_eq box27679_6_gram103_checked box27679_6_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

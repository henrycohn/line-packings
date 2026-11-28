module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box03.Bounds

/-! # Gram checks for row 27758 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_3_gram46_run : box27758_3_gram20_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram20_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram20_right

private def box27758_3_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram20_right 0 0 4 6 (-67434296973385) false).map Grid.toRows)
private def box27758_3_gram46_left : Option (Grid 12) := box27758_3_gram46_leftRows.map Grid.ofRows
private theorem box27758_3_gram46_left_eq : splitChild? row27758Orientation.signs box27758_3_gram20_right 0 0 4 6 (-67434296973385) false = box27758_3_gram46_left := by decide +kernel

private def box27758_3_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram20_right 0 0 4 6 (-67434296973385) true).map Grid.toRows)
private def box27758_3_gram46_right : Option (Grid 12) := box27758_3_gram46_rightRows.map Grid.ofRows
private theorem box27758_3_gram46_right_eq : splitChild? row27758Orientation.signs box27758_3_gram20_right 0 0 4 6 (-67434296973385) true = box27758_3_gram46_right := by decide +kernel

private theorem box27758_3_gram47_run : box27758_3_gram46_left.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram46_left :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram46_left

private def box27758_3_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram46_left 0 0 1 9 (165729213480100) false).map Grid.toRows)
private def box27758_3_gram47_left : Option (Grid 12) := box27758_3_gram47_leftRows.map Grid.ofRows
private theorem box27758_3_gram47_left_eq : splitChild? row27758Orientation.signs box27758_3_gram46_left 0 0 1 9 (165729213480100) false = box27758_3_gram47_left := by decide +kernel

private def box27758_3_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram46_left 0 0 1 9 (165729213480100) true).map Grid.toRows)
private def box27758_3_gram47_right : Option (Grid 12) := box27758_3_gram47_rightRows.map Grid.ofRows
private theorem box27758_3_gram47_right_eq : splitChild? row27758Orientation.signs box27758_3_gram46_left 0 0 1 9 (165729213480100) true = box27758_3_gram47_right := by decide +kernel

private def box27758_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram47_left.bind (run row27758Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box27758_3_gram48_run0 : Option (Grid 12) := box27758_3_gram48_run0Rows.map Grid.ofRows
private theorem box27758_3_gram48_run0_eq : (box27758_3_gram47_left.bind (run row27758Orientation.signs 4 0x4031438181934391)) = box27758_3_gram48_run0 := by decide +kernel

private theorem box27758_3_gram48_run : box27758_3_gram47_left.bind (run row27758Orientation.signs 4 0x4031438181934391) = box27758_3_gram48_run0 :=
  box27758_3_gram48_run0_eq

private def box27758_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram48_run0 0 0 4 6 (-90406185272195) false).map Grid.toRows)
private def box27758_3_gram48_left : Option (Grid 12) := box27758_3_gram48_leftRows.map Grid.ofRows
private theorem box27758_3_gram48_left_eq : splitChild? row27758Orientation.signs box27758_3_gram48_run0 0 0 4 6 (-90406185272195) false = box27758_3_gram48_left := by decide +kernel

private def box27758_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram48_run0 0 0 4 6 (-90406185272195) true).map Grid.toRows)
private def box27758_3_gram48_right : Option (Grid 12) := box27758_3_gram48_rightRows.map Grid.ofRows
private theorem box27758_3_gram48_right_eq : splitChild? row27758Orientation.signs box27758_3_gram48_run0 0 0 4 6 (-90406185272195) true = box27758_3_gram48_right := by decide +kernel

private theorem box27758_3_gram49_run : box27758_3_gram48_left.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram48_left :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram48_left

private def box27758_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram48_left 0 0 1 9 (145961006837027) false).map Grid.toRows)
private def box27758_3_gram49_left : Option (Grid 12) := box27758_3_gram49_leftRows.map Grid.ofRows
private theorem box27758_3_gram49_left_eq : splitChild? row27758Orientation.signs box27758_3_gram48_left 0 0 1 9 (145961006837027) false = box27758_3_gram49_left := by decide +kernel

private def box27758_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram48_left 0 0 1 9 (145961006837027) true).map Grid.toRows)
private def box27758_3_gram49_right : Option (Grid 12) := box27758_3_gram49_rightRows.map Grid.ofRows
private theorem box27758_3_gram49_right_eq : splitChild? row27758Orientation.signs box27758_3_gram48_left 0 0 1 9 (145961006837027) true = box27758_3_gram49_right := by decide +kernel

private def box27758_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram49_left.bind (run row27758Orientation.signs 25 0x4031762184902160823076206094b58485938043706243817081874153418031403161946094819343918091509195419031))).map Grid.toRows)
private def box27758_3_gram50_run0 : Option (Grid 12) := box27758_3_gram50_run0Rows.map Grid.ofRows
private theorem box27758_3_gram50_run0_eq : (box27758_3_gram49_left.bind (run row27758Orientation.signs 25 0x4031762184902160823076206094b58485938043706243817081874153418031403161946094819343918091509195419031)) = box27758_3_gram50_run0 := by decide +kernel

private theorem box27758_3_gram50_run : box27758_3_gram49_left.bind (run row27758Orientation.signs 25 0x4031762184902160823076206094b58485938043706243817081874153418031403161946094819343918091509195419031) = box27758_3_gram50_run0 :=
  box27758_3_gram50_run0_eq

private def box27758_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram50_run0 0 0 4 6 (-101892129421600) false).map Grid.toRows)
private def box27758_3_gram50_left : Option (Grid 12) := box27758_3_gram50_leftRows.map Grid.ofRows
private theorem box27758_3_gram50_left_eq : splitChild? row27758Orientation.signs box27758_3_gram50_run0 0 0 4 6 (-101892129421600) false = box27758_3_gram50_left := by decide +kernel

private def box27758_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram50_run0 0 0 4 6 (-101892129421600) true).map Grid.toRows)
private def box27758_3_gram50_right : Option (Grid 12) := box27758_3_gram50_rightRows.map Grid.ofRows
private theorem box27758_3_gram50_right_eq : splitChild? row27758Orientation.signs box27758_3_gram50_run0 0 0 4 6 (-101892129421600) true = box27758_3_gram50_right := by decide +kernel

private def box27758_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram50_left.bind (run row27758Orientation.signs 6 0x761060727062764161946094))).map Grid.toRows)
private def box27758_3_gram51_run0 : Option (Grid 12) := box27758_3_gram51_run0Rows.map Grid.ofRows
private theorem box27758_3_gram51_run0_eq : (box27758_3_gram50_left.bind (run row27758Orientation.signs 6 0x761060727062764161946094)) = box27758_3_gram51_run0 := by decide +kernel

private theorem box27758_3_gram51_run : box27758_3_gram50_left.bind (run row27758Orientation.signs 6 0x761060727062764161946094) = box27758_3_gram51_run0 :=
  box27758_3_gram51_run0_eq

def box27758_3_gram51 : Tree 12 := .close 6 0x761060727062764161946094
private theorem box27758_3_gram51_checked : box27758_3_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram50_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram51_run (by decide +kernel)

private def box27758_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram50_right.bind (run row27758Orientation.signs 28 0x84934381845185baa841a450a084a1828271a461a2618261a0618695a1657194657497648764a06276212160759465947194619460949764))).map Grid.toRows)
private def box27758_3_gram52_run0 : Option (Grid 12) := box27758_3_gram52_run0Rows.map Grid.ofRows
private theorem box27758_3_gram52_run0_eq : (box27758_3_gram50_right.bind (run row27758Orientation.signs 28 0x84934381845185baa841a450a084a1828271a461a2618261a0618695a1657194657497648764a06276212160759465947194619460949764)) = box27758_3_gram52_run0 := by decide +kernel

private theorem box27758_3_gram52_run : box27758_3_gram50_right.bind (run row27758Orientation.signs 28 0x84934381845185baa841a450a084a1828271a461a2618261a0618695a1657194657497648764a06276212160759465947194619460949764) = box27758_3_gram52_run0 :=
  box27758_3_gram52_run0_eq

def box27758_3_gram52 : Tree 12 := .close 28 0x84934381845185baa841a450a084a1828271a461a2618261a0618695a1657194657497648764a06276212160759465947194619460949764
private theorem box27758_3_gram52_checked : box27758_3_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram50_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram52_run (by decide +kernel)

def box27758_3_gram50 : Tree 12 := .split 25 0x4031762184902160823076206094b58485938043706243817081874153418031403161946094819343918091509195419031 4 6 (-101892129421600) box27758_3_gram51 box27758_3_gram52
private theorem box27758_3_gram50_checked : box27758_3_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram49_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram50_run box27758_3_gram50_left_eq box27758_3_gram50_right_eq box27758_3_gram51_checked box27758_3_gram52_checked

private def box27758_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram49_right.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b0836543438182618541504176218490b98021608640b3986094b98440818490b480823076207584b083b07270814081874185415341803184906194609481938043439195419031))).map Grid.toRows)
private def box27758_3_gram53_run0 : Option (Grid 12) := box27758_3_gram53_run0Rows.map Grid.ofRows
private theorem box27758_3_gram53_run0_eq : (box27758_3_gram49_right.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b0836543438182618541504176218490b98021608640b3986094b98440818490b480823076207584b083b07270814081874185415341803184906194609481938043439195419031)) = box27758_3_gram53_run0 := by decide +kernel

private def box27758_3_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram53_run0.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b083654343818261))).map Grid.toRows)
private def box27758_3_gram53_run32 : Option (Grid 12) := box27758_3_gram53_run32Rows.map Grid.ofRows
private theorem box27758_3_gram53_run32_eq : (box27758_3_gram53_run0.bind (run row27758Orientation.signs 32 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b083654343818261)) = box27758_3_gram53_run32 := by decide +kernel

private def box27758_3_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram53_run32.bind (run row27758Orientation.signs 4 0xb18787b5b1a5a165))).map Grid.toRows)
private def box27758_3_gram53_run64 : Option (Grid 12) := box27758_3_gram53_run64Rows.map Grid.ofRows
private theorem box27758_3_gram53_run64_eq : (box27758_3_gram53_run32.bind (run row27758Orientation.signs 4 0xb18787b5b1a5a165)) = box27758_3_gram53_run64 := by decide +kernel

private theorem box27758_3_gram53_run : box27758_3_gram49_right.bind (run row27758Orientation.signs 68 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b0836543438182618541504176218490b98021608640b3986094b98440818490b480823076207584b083b07270814081874185415341803184906194609481938043439195419031) = box27758_3_gram53_run64 :=
  run_from_eq row27758Orientation.signs 32 36 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b0836543438182618541504176218490b98021608640b3986094b98440818490b480823076207584b083b07270814081874185415341803184906194609481938043439195419031 box27758_3_gram53_run0_eq (run_from_eq row27758Orientation.signs 32 4 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b083654343818261 box27758_3_gram53_run32_eq (box27758_3_gram53_run64_eq))

def box27758_3_gram53 : Tree 12 := .close 68 0xb18787b5b1a5a16575946574976487647164b593b193a182758182718761a261826153417621b9802180b13085bab398a895b095a1657594508465749764b593b0836543438182618541504176218490b98021608640b3986094b98440818490b480823076207584b083b07270814081874185415341803184906194609481938043439195419031
private theorem box27758_3_gram53_checked : box27758_3_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram53_run (by decide +kernel)

def box27758_3_gram49 : Tree 12 := .split 0 0x0 1 9 (145961006837027) box27758_3_gram50 box27758_3_gram53
private theorem box27758_3_gram49_checked : box27758_3_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram49_run box27758_3_gram49_left_eq box27758_3_gram49_right_eq box27758_3_gram50_checked box27758_3_gram53_checked

private theorem box27758_3_gram54_run : box27758_3_gram48_right.bind (run row27758Orientation.signs 0 0x0) = box27758_3_gram48_right :=
  run_from_zero row27758Orientation.signs 0 box27758_3_gram48_right

private def box27758_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram48_right 0 0 1 9 (145961006837027) false).map Grid.toRows)
private def box27758_3_gram54_left : Option (Grid 12) := box27758_3_gram54_leftRows.map Grid.ofRows
private theorem box27758_3_gram54_left_eq : splitChild? row27758Orientation.signs box27758_3_gram48_right 0 0 1 9 (145961006837027) false = box27758_3_gram54_left := by decide +kernel

private def box27758_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram48_right 0 0 1 9 (145961006837027) true).map Grid.toRows)
private def box27758_3_gram54_right : Option (Grid 12) := box27758_3_gram54_rightRows.map Grid.ofRows
private theorem box27758_3_gram54_right_eq : splitChild? row27758Orientation.signs box27758_3_gram48_right 0 0 1 9 (145961006837027) true = box27758_3_gram54_right := by decide +kernel

private def box27758_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram54_left.bind (run row27758Orientation.signs 20 0x92537620706284906094b58485935341403143817081874180316194819380434391509195419031))).map Grid.toRows)
private def box27758_3_gram55_run0 : Option (Grid 12) := box27758_3_gram55_run0Rows.map Grid.ofRows
private theorem box27758_3_gram55_run0_eq : (box27758_3_gram54_left.bind (run row27758Orientation.signs 20 0x92537620706284906094b58485935341403143817081874180316194819380434391509195419031)) = box27758_3_gram55_run0 := by decide +kernel

private theorem box27758_3_gram55_run : box27758_3_gram54_left.bind (run row27758Orientation.signs 20 0x92537620706284906094b58485935341403143817081874180316194819380434391509195419031) = box27758_3_gram55_run0 :=
  box27758_3_gram55_run0_eq

private def box27758_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram55_run0 0 0 4 6 (-78920241122790) false).map Grid.toRows)
private def box27758_3_gram55_left : Option (Grid 12) := box27758_3_gram55_leftRows.map Grid.ofRows
private theorem box27758_3_gram55_left_eq : splitChild? row27758Orientation.signs box27758_3_gram55_run0 0 0 4 6 (-78920241122790) false = box27758_3_gram55_left := by decide +kernel

private def box27758_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram55_run0 0 0 4 6 (-78920241122790) true).map Grid.toRows)
private def box27758_3_gram55_right : Option (Grid 12) := box27758_3_gram55_rightRows.map Grid.ofRows
private theorem box27758_3_gram55_right_eq : splitChild? row27758Orientation.signs box27758_3_gram55_run0 0 0 4 6 (-78920241122790) true = box27758_3_gram55_right := by decide +kernel

private def box27758_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram55_left.bind (run row27758Orientation.signs 30 0x815484934381845185baa861a821a16565748271a2617621a16575947194657497648764826186417621216082967594619460949764926486434260))).map Grid.toRows)
private def box27758_3_gram56_run0 : Option (Grid 12) := box27758_3_gram56_run0Rows.map Grid.ofRows
private theorem box27758_3_gram56_run0_eq : (box27758_3_gram55_left.bind (run row27758Orientation.signs 30 0x815484934381845185baa861a821a16565748271a2617621a16575947194657497648764826186417621216082967594619460949764926486434260)) = box27758_3_gram56_run0 := by decide +kernel

private theorem box27758_3_gram56_run : box27758_3_gram55_left.bind (run row27758Orientation.signs 30 0x815484934381845185baa861a821a16565748271a2617621a16575947194657497648764826186417621216082967594619460949764926486434260) = box27758_3_gram56_run0 :=
  box27758_3_gram56_run0_eq

def box27758_3_gram56 : Tree 12 := .close 30 0x815484934381845185baa861a821a16565748271a2617621a16575947194657497648764826186417621216082967594619460949764926486434260
private theorem box27758_3_gram56_checked : box27758_3_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram55_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram56_run (by decide +kernel)

private def box27758_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram55_right.bind (run row27758Orientation.signs 32 0x615465a3a341a450a398a098a986a861a461a821a9508271a261a0612160a165719461849764876482646593a06242818261864165417621216082966394619460946184926486414260))).map Grid.toRows)
private def box27758_3_gram57_run0 : Option (Grid 12) := box27758_3_gram57_run0Rows.map Grid.ofRows
private theorem box27758_3_gram57_run0_eq : (box27758_3_gram55_right.bind (run row27758Orientation.signs 32 0x615465a3a341a450a398a098a986a861a461a821a9508271a261a0612160a165719461849764876482646593a06242818261864165417621216082966394619460946184926486414260)) = box27758_3_gram57_run0 := by decide +kernel

private def box27758_3_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram57_run0.bind (run row27758Orientation.signs 5 0x615465a3a341a450a398))).map Grid.toRows)
private def box27758_3_gram57_run32 : Option (Grid 12) := box27758_3_gram57_run32Rows.map Grid.ofRows
private theorem box27758_3_gram57_run32_eq : (box27758_3_gram57_run0.bind (run row27758Orientation.signs 5 0x615465a3a341a450a398)) = box27758_3_gram57_run32 := by decide +kernel

private theorem box27758_3_gram57_run : box27758_3_gram55_right.bind (run row27758Orientation.signs 37 0x615465a3a341a450a398a098a986a861a461a821a9508271a261a0612160a165719461849764876482646593a06242818261864165417621216082966394619460946184926486414260) = box27758_3_gram57_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0x615465a3a341a450a398a098a986a861a461a821a9508271a261a0612160a165719461849764876482646593a06242818261864165417621216082966394619460946184926486414260 box27758_3_gram57_run0_eq (box27758_3_gram57_run32_eq)

def box27758_3_gram57 : Tree 12 := .close 37 0x615465a3a341a450a398a098a986a861a461a821a9508271a261a0612160a165719461849764876482646593a06242818261864165417621216082966394619460946184926486414260
private theorem box27758_3_gram57_checked : box27758_3_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram55_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram57_run (by decide +kernel)

def box27758_3_gram55 : Tree 12 := .split 20 0x92537620706284906094b58485935341403143817081874180316194819380434391509195419031 4 6 (-78920241122790) box27758_3_gram56 box27758_3_gram57
private theorem box27758_3_gram55_checked : box27758_3_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram55_run box27758_3_gram55_left_eq box27758_3_gram55_right_eq box27758_3_gram56_checked box27758_3_gram57_checked

private def box27758_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram54_right.bind (run row27758Orientation.signs 32 0xa154a482a182a46282a1a28142818271a861a2618261a8212180a16561846593a26182615341849021608230a165609461846084654343814081874186415341803184906394619481934391809195419031))).map Grid.toRows)
private def box27758_3_gram58_run0 : Option (Grid 12) := box27758_3_gram58_run0Rows.map Grid.ofRows
private theorem box27758_3_gram58_run0_eq : (box27758_3_gram54_right.bind (run row27758Orientation.signs 32 0xa154a482a182a46282a1a28142818271a861a2618261a8212180a16561846593a26182615341849021608230a165609461846084654343814081874186415341803184906394619481934391809195419031)) = box27758_3_gram58_run0 := by decide +kernel

private def box27758_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram58_run0.bind (run row27758Orientation.signs 9 0xa154a482a182a46282a1a28142818271a861))).map Grid.toRows)
private def box27758_3_gram58_run32 : Option (Grid 12) := box27758_3_gram58_run32Rows.map Grid.ofRows
private theorem box27758_3_gram58_run32_eq : (box27758_3_gram58_run0.bind (run row27758Orientation.signs 9 0xa154a482a182a46282a1a28142818271a861)) = box27758_3_gram58_run32 := by decide +kernel

private theorem box27758_3_gram58_run : box27758_3_gram54_right.bind (run row27758Orientation.signs 41 0xa154a482a182a46282a1a28142818271a861a2618261a8212180a16561846593a26182615341849021608230a165609461846084654343814081874186415341803184906394619481934391809195419031) = box27758_3_gram58_run32 :=
  run_from_eq row27758Orientation.signs 32 9 0xa154a482a182a46282a1a28142818271a861a2618261a8212180a16561846593a26182615341849021608230a165609461846084654343814081874186415341803184906394619481934391809195419031 box27758_3_gram58_run0_eq (box27758_3_gram58_run32_eq)

def box27758_3_gram58 : Tree 12 := .close 41 0xa154a482a182a46282a1a28142818271a861a2618261a8212180a16561846593a26182615341849021608230a165609461846084654343814081874186415341803184906394619481934391809195419031
private theorem box27758_3_gram58_checked : box27758_3_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram58_run (by decide +kernel)

def box27758_3_gram54 : Tree 12 := .split 0 0x0 1 9 (145961006837027) box27758_3_gram55 box27758_3_gram58
private theorem box27758_3_gram54_checked : box27758_3_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram54_run box27758_3_gram54_left_eq box27758_3_gram54_right_eq box27758_3_gram55_checked box27758_3_gram58_checked

def box27758_3_gram48 : Tree 12 := .split 4 0x4031438181934391 4 6 (-90406185272195) box27758_3_gram49 box27758_3_gram54
private theorem box27758_3_gram48_checked : box27758_3_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram47_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram48_run box27758_3_gram48_left_eq box27758_3_gram48_right_eq box27758_3_gram49_checked box27758_3_gram54_checked

private def box27758_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram47_right.bind (run row27758Orientation.signs 14 0x43814081849082304081803184906194819380938043439195419031))).map Grid.toRows)
private def box27758_3_gram59_run0 : Option (Grid 12) := box27758_3_gram59_run0Rows.map Grid.ofRows
private theorem box27758_3_gram59_run0_eq : (box27758_3_gram47_right.bind (run row27758Orientation.signs 14 0x43814081849082304081803184906194819380938043439195419031)) = box27758_3_gram59_run0 := by decide +kernel

private theorem box27758_3_gram59_run : box27758_3_gram47_right.bind (run row27758Orientation.signs 14 0x43814081849082304081803184906194819380938043439195419031) = box27758_3_gram59_run0 :=
  box27758_3_gram59_run0_eq

private def box27758_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram59_run0 0 0 4 6 (-90406185272195) false).map Grid.toRows)
private def box27758_3_gram59_left : Option (Grid 12) := box27758_3_gram59_leftRows.map Grid.ofRows
private theorem box27758_3_gram59_left_eq : splitChild? row27758Orientation.signs box27758_3_gram59_run0 0 0 4 6 (-90406185272195) false = box27758_3_gram59_left := by decide +kernel

private def box27758_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram59_run0 0 0 4 6 (-90406185272195) true).map Grid.toRows)
private def box27758_3_gram59_right : Option (Grid 12) := box27758_3_gram59_rightRows.map Grid.ofRows
private theorem box27758_3_gram59_right_eq : splitChild? row27758Orientation.signs box27758_3_gram59_run0 0 0 4 6 (-90406185272195) true = box27758_3_gram59_right := by decide +kernel

private def box27758_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram59_left.bind (run row27758Orientation.signs 1 0x6194))).map Grid.toRows)
private def box27758_3_gram60_run0 : Option (Grid 12) := box27758_3_gram60_run0Rows.map Grid.ofRows
private theorem box27758_3_gram60_run0_eq : (box27758_3_gram59_left.bind (run row27758Orientation.signs 1 0x6194)) = box27758_3_gram60_run0 := by decide +kernel

private theorem box27758_3_gram60_run : box27758_3_gram59_left.bind (run row27758Orientation.signs 1 0x6194) = box27758_3_gram60_run0 :=
  box27758_3_gram60_run0_eq

private def box27758_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram60_run0 0 0 1 9 (185497420123172) false).map Grid.toRows)
private def box27758_3_gram60_left : Option (Grid 12) := box27758_3_gram60_leftRows.map Grid.ofRows
private theorem box27758_3_gram60_left_eq : splitChild? row27758Orientation.signs box27758_3_gram60_run0 0 0 1 9 (185497420123172) false = box27758_3_gram60_left := by decide +kernel

private def box27758_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram60_run0 0 0 1 9 (185497420123172) true).map Grid.toRows)
private def box27758_3_gram60_right : Option (Grid 12) := box27758_3_gram60_rightRows.map Grid.ofRows
private theorem box27758_3_gram60_right_eq : splitChild? row27758Orientation.signs box27758_3_gram60_run0 0 0 1 9 (185497420123172) true = box27758_3_gram60_right := by decide +kernel

private def box27758_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram60_left.bind (run row27758Orientation.signs 32 0x81b7b1a5b193a18282718761a2617621b9802180b398b984b584b184618482618541b480864082302130b083b0727081408132618741803184902160a1656594609461848193809395419031))).map Grid.toRows)
private def box27758_3_gram61_run0 : Option (Grid 12) := box27758_3_gram61_run0Rows.map Grid.ofRows
private theorem box27758_3_gram61_run0_eq : (box27758_3_gram60_left.bind (run row27758Orientation.signs 32 0x81b7b1a5b193a18282718761a2617621b9802180b398b984b584b184618482618541b480864082302130b083b0727081408132618741803184902160a1656594609461848193809395419031)) = box27758_3_gram61_run0 := by decide +kernel

private def box27758_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram61_run0.bind (run row27758Orientation.signs 6 0x81b7b1a5b193a18282718761))).map Grid.toRows)
private def box27758_3_gram61_run32 : Option (Grid 12) := box27758_3_gram61_run32Rows.map Grid.ofRows
private theorem box27758_3_gram61_run32_eq : (box27758_3_gram61_run0.bind (run row27758Orientation.signs 6 0x81b7b1a5b193a18282718761)) = box27758_3_gram61_run32 := by decide +kernel

private theorem box27758_3_gram61_run : box27758_3_gram60_left.bind (run row27758Orientation.signs 38 0x81b7b1a5b193a18282718761a2617621b9802180b398b984b584b184618482618541b480864082302130b083b0727081408132618741803184902160a1656594609461848193809395419031) = box27758_3_gram61_run32 :=
  run_from_eq row27758Orientation.signs 32 6 0x81b7b1a5b193a18282718761a2617621b9802180b398b984b584b184618482618541b480864082302130b083b0727081408132618741803184902160a1656594609461848193809395419031 box27758_3_gram61_run0_eq (box27758_3_gram61_run32_eq)

def box27758_3_gram61 : Tree 12 := .close 38 0x81b7b1a5b193a18282718761a2617621b9802180b398b984b584b184618482618541b480864082302130b083b0727081408132618741803184902160a1656594609461848193809395419031
private theorem box27758_3_gram61_checked : box27758_3_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram60_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram61_run (by decide +kernel)

private def box27758_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram60_right.bind (run row27758Orientation.signs 32 0x65a3a38282a1a281a861a361a261826132615341a32121808640a3103210a396a986a186a165639460946184659343814081a2618261a061a84153418031849021608640a465a1656594619460946184608481938093439195419031))).map Grid.toRows)
private def box27758_3_gram62_run0 : Option (Grid 12) := box27758_3_gram62_run0Rows.map Grid.ofRows
private theorem box27758_3_gram62_run0_eq : (box27758_3_gram60_right.bind (run row27758Orientation.signs 32 0x65a3a38282a1a281a861a361a261826132615341a32121808640a3103210a396a986a186a165639460946184659343814081a2618261a061a84153418031849021608640a465a1656594619460946184608481938093439195419031)) = box27758_3_gram62_run0 := by decide +kernel

private def box27758_3_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram62_run0.bind (run row27758Orientation.signs 14 0x65a3a38282a1a281a861a361a261826132615341a32121808640a310))).map Grid.toRows)
private def box27758_3_gram62_run32 : Option (Grid 12) := box27758_3_gram62_run32Rows.map Grid.ofRows
private theorem box27758_3_gram62_run32_eq : (box27758_3_gram62_run0.bind (run row27758Orientation.signs 14 0x65a3a38282a1a281a861a361a261826132615341a32121808640a310)) = box27758_3_gram62_run32 := by decide +kernel

private theorem box27758_3_gram62_run : box27758_3_gram60_right.bind (run row27758Orientation.signs 46 0x65a3a38282a1a281a861a361a261826132615341a32121808640a3103210a396a986a186a165639460946184659343814081a2618261a061a84153418031849021608640a465a1656594619460946184608481938093439195419031) = box27758_3_gram62_run32 :=
  run_from_eq row27758Orientation.signs 32 14 0x65a3a38282a1a281a861a361a261826132615341a32121808640a3103210a396a986a186a165639460946184659343814081a2618261a061a84153418031849021608640a465a1656594619460946184608481938093439195419031 box27758_3_gram62_run0_eq (box27758_3_gram62_run32_eq)

def box27758_3_gram62 : Tree 12 := .close 46 0x65a3a38282a1a281a861a361a261826132615341a32121808640a3103210a396a986a186a165639460946184659343814081a2618261a061a84153418031849021608640a465a1656594619460946184608481938093439195419031
private theorem box27758_3_gram62_checked : box27758_3_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram62_run (by decide +kernel)

def box27758_3_gram60 : Tree 12 := .split 1 0x6194 1 9 (185497420123172) box27758_3_gram61 box27758_3_gram62
private theorem box27758_3_gram60_checked : box27758_3_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram60_run box27758_3_gram60_left_eq box27758_3_gram60_right_eq box27758_3_gram61_checked box27758_3_gram62_checked

private def box27758_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram59_right.bind (run row27758Orientation.signs 20 0x61a5a18282a1a281a26182612180a165659382616541534121608640439661946094618460848640))).map Grid.toRows)
private def box27758_3_gram63_run0 : Option (Grid 12) := box27758_3_gram63_run0Rows.map Grid.ofRows
private theorem box27758_3_gram63_run0_eq : (box27758_3_gram59_right.bind (run row27758Orientation.signs 20 0x61a5a18282a1a281a26182612180a165659382616541534121608640439661946094618460848640)) = box27758_3_gram63_run0 := by decide +kernel

private theorem box27758_3_gram63_run : box27758_3_gram59_right.bind (run row27758Orientation.signs 20 0x61a5a18282a1a281a26182612180a165659382616541534121608640439661946094618460848640) = box27758_3_gram63_run0 :=
  box27758_3_gram63_run0_eq

def box27758_3_gram63 : Tree 12 := .close 20 0x61a5a18282a1a281a26182612180a165659382616541534121608640439661946094618460848640
private theorem box27758_3_gram63_checked : box27758_3_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram63_run (by decide +kernel)

def box27758_3_gram59 : Tree 12 := .split 14 0x43814081849082304081803184906194819380938043439195419031 4 6 (-90406185272195) box27758_3_gram60 box27758_3_gram63
private theorem box27758_3_gram59_checked : box27758_3_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram47_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram59_run box27758_3_gram59_left_eq box27758_3_gram59_right_eq box27758_3_gram60_checked box27758_3_gram63_checked

def box27758_3_gram47 : Tree 12 := .split 0 0x0 1 9 (165729213480100) box27758_3_gram48 box27758_3_gram59
private theorem box27758_3_gram47_checked : box27758_3_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram46_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram47_run box27758_3_gram47_left_eq box27758_3_gram47_right_eq box27758_3_gram48_checked box27758_3_gram59_checked

private def box27758_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram46_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_3_gram64_run0 : Option (Grid 12) := box27758_3_gram64_run0Rows.map Grid.ofRows
private theorem box27758_3_gram64_run0_eq : (box27758_3_gram46_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_3_gram64_run0 := by decide +kernel

private theorem box27758_3_gram64_run : box27758_3_gram46_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_3_gram64_run0 :=
  box27758_3_gram64_run0_eq

private def box27758_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram64_run0 0 0 1 9 (165644319852400) false).map Grid.toRows)
private def box27758_3_gram64_left : Option (Grid 12) := box27758_3_gram64_leftRows.map Grid.ofRows
private theorem box27758_3_gram64_left_eq : splitChild? row27758Orientation.signs box27758_3_gram64_run0 0 0 1 9 (165644319852400) false = box27758_3_gram64_left := by decide +kernel

private def box27758_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram64_run0 0 0 1 9 (165644319852400) true).map Grid.toRows)
private def box27758_3_gram64_right : Option (Grid 12) := box27758_3_gram64_rightRows.map Grid.ofRows
private theorem box27758_3_gram64_right_eq : splitChild? row27758Orientation.signs box27758_3_gram64_run0 0 0 1 9 (165644319852400) true = box27758_3_gram64_right := by decide +kernel

private def box27758_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram64_left.bind (run row27758Orientation.signs 1 0x4391))).map Grid.toRows)
private def box27758_3_gram65_run0 : Option (Grid 12) := box27758_3_gram65_run0Rows.map Grid.ofRows
private theorem box27758_3_gram65_run0_eq : (box27758_3_gram64_left.bind (run row27758Orientation.signs 1 0x4391)) = box27758_3_gram65_run0 := by decide +kernel

private theorem box27758_3_gram65_run : box27758_3_gram64_left.bind (run row27758Orientation.signs 1 0x4391) = box27758_3_gram65_run0 :=
  box27758_3_gram65_run0_eq

private def box27758_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram65_run0 0 0 4 6 (-44462408674575) false).map Grid.toRows)
private def box27758_3_gram65_left : Option (Grid 12) := box27758_3_gram65_leftRows.map Grid.ofRows
private theorem box27758_3_gram65_left_eq : splitChild? row27758Orientation.signs box27758_3_gram65_run0 0 0 4 6 (-44462408674575) false = box27758_3_gram65_left := by decide +kernel

private def box27758_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram65_run0 0 0 4 6 (-44462408674575) true).map Grid.toRows)
private def box27758_3_gram65_right : Option (Grid 12) := box27758_3_gram65_rightRows.map Grid.ofRows
private theorem box27758_3_gram65_right_eq : splitChild? row27758Orientation.signs box27758_3_gram65_run0 0 0 4 6 (-44462408674575) true = box27758_3_gram65_right := by decide +kernel

private def box27758_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram65_left.bind (run row27758Orientation.signs 6 0x609465935341403143966194))).map Grid.toRows)
private def box27758_3_gram66_run0 : Option (Grid 12) := box27758_3_gram66_run0Rows.map Grid.ofRows
private theorem box27758_3_gram66_run0_eq : (box27758_3_gram65_left.bind (run row27758Orientation.signs 6 0x609465935341403143966194)) = box27758_3_gram66_run0 := by decide +kernel

private theorem box27758_3_gram66_run : box27758_3_gram65_left.bind (run row27758Orientation.signs 6 0x609465935341403143966194) = box27758_3_gram66_run0 :=
  box27758_3_gram66_run0_eq

private def box27758_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram66_run0 0 0 1 9 (145918560023177) false).map Grid.toRows)
private def box27758_3_gram66_left : Option (Grid 12) := box27758_3_gram66_leftRows.map Grid.ofRows
private theorem box27758_3_gram66_left_eq : splitChild? row27758Orientation.signs box27758_3_gram66_run0 0 0 1 9 (145918560023177) false = box27758_3_gram66_left := by decide +kernel

private def box27758_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_3_gram66_run0 0 0 1 9 (145918560023177) true).map Grid.toRows)
private def box27758_3_gram66_right : Option (Grid 12) := box27758_3_gram66_rightRows.map Grid.ofRows
private theorem box27758_3_gram66_right_eq : splitChild? row27758Orientation.signs box27758_3_gram66_run0 0 0 1 9 (145918560023177) true = box27758_3_gram66_right := by decide +kernel

private def box27758_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram66_left.bind (run row27758Orientation.signs 32 0x635465a3a3415341a450a310a398a098a896a986a495a16565936543a062a871a950a84086404396a165639460946084a062a06187416541534180314031a16561848493819386436543804360434391509195419031))).map Grid.toRows)
private def box27758_3_gram67_run0 : Option (Grid 12) := box27758_3_gram67_run0Rows.map Grid.ofRows
private theorem box27758_3_gram67_run0_eq : (box27758_3_gram66_left.bind (run row27758Orientation.signs 32 0x635465a3a3415341a450a310a398a098a896a986a495a16565936543a062a871a950a84086404396a165639460946084a062a06187416541534180314031a16561848493819386436543804360434391509195419031)) = box27758_3_gram67_run0 := by decide +kernel

private def box27758_3_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram67_run0.bind (run row27758Orientation.signs 11 0x635465a3a3415341a450a310a398a098a896a986a495))).map Grid.toRows)
private def box27758_3_gram67_run32 : Option (Grid 12) := box27758_3_gram67_run32Rows.map Grid.ofRows
private theorem box27758_3_gram67_run32_eq : (box27758_3_gram67_run0.bind (run row27758Orientation.signs 11 0x635465a3a3415341a450a310a398a098a896a986a495)) = box27758_3_gram67_run32 := by decide +kernel

private theorem box27758_3_gram67_run : box27758_3_gram66_left.bind (run row27758Orientation.signs 43 0x635465a3a3415341a450a310a398a098a896a986a495a16565936543a062a871a950a84086404396a165639460946084a062a06187416541534180314031a16561848493819386436543804360434391509195419031) = box27758_3_gram67_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x635465a3a3415341a450a310a398a098a896a986a495a16565936543a062a871a950a84086404396a165639460946084a062a06187416541534180314031a16561848493819386436543804360434391509195419031 box27758_3_gram67_run0_eq (box27758_3_gram67_run32_eq)

def box27758_3_gram67 : Tree 12 := .close 43 0x635465a3a3415341a450a310a398a098a896a986a495a16565936543a062a871a950a84086404396a165639460946084a062a06187416541534180314031a16561848493819386436543804360434391509195419031
private theorem box27758_3_gram67_checked : box27758_3_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram66_left = true :=
  Tree.checkToFrom_close_eq box27758_3_gram67_run (by decide +kernel)

private def box27758_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram66_right.bind (run row27758Orientation.signs 14 0xa861a8418641a495a165619461846593849381936543914343919541))).map Grid.toRows)
private def box27758_3_gram68_run0 : Option (Grid 12) := box27758_3_gram68_run0Rows.map Grid.ofRows
private theorem box27758_3_gram68_run0_eq : (box27758_3_gram66_right.bind (run row27758Orientation.signs 14 0xa861a8418641a495a165619461846593849381936543914343919541)) = box27758_3_gram68_run0 := by decide +kernel

private theorem box27758_3_gram68_run : box27758_3_gram66_right.bind (run row27758Orientation.signs 14 0xa861a8418641a495a165619461846593849381936543914343919541) = box27758_3_gram68_run0 :=
  box27758_3_gram68_run0_eq

def box27758_3_gram68 : Tree 12 := .close 14 0xa861a8418641a495a165619461846593849381936543914343919541
private theorem box27758_3_gram68_checked : box27758_3_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram66_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram68_run (by decide +kernel)

def box27758_3_gram66 : Tree 12 := .split 6 0x609465935341403143966194 1 9 (145918560023177) box27758_3_gram67 box27758_3_gram68
private theorem box27758_3_gram66_checked : box27758_3_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram66_run box27758_3_gram66_left_eq box27758_3_gram66_right_eq box27758_3_gram67_checked box27758_3_gram68_checked

private def box27758_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram65_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_3_gram69_run0 : Option (Grid 12) := box27758_3_gram69_run0Rows.map Grid.ofRows
private theorem box27758_3_gram69_run0_eq : (box27758_3_gram65_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_3_gram69_run0 := by decide +kernel

private theorem box27758_3_gram69_run : box27758_3_gram65_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_3_gram69_run0 :=
  box27758_3_gram69_run0_eq

def box27758_3_gram69 : Tree 12 := .close 2 0x94314396
private theorem box27758_3_gram69_checked : box27758_3_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram69_run (by decide +kernel)

def box27758_3_gram65 : Tree 12 := .split 1 0x4391 4 6 (-44462408674575) box27758_3_gram66 box27758_3_gram69
private theorem box27758_3_gram65_checked : box27758_3_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box27758_3_gram65_run box27758_3_gram65_left_eq box27758_3_gram65_right_eq box27758_3_gram66_checked box27758_3_gram69_checked

private def box27758_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_3_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_3_gram70_run0 : Option (Grid 12) := box27758_3_gram70_run0Rows.map Grid.ofRows
private theorem box27758_3_gram70_run0_eq : (box27758_3_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_3_gram70_run0 := by decide +kernel

private theorem box27758_3_gram70_run : box27758_3_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_3_gram70_run0 :=
  box27758_3_gram70_run0_eq

def box27758_3_gram70 : Tree 12 := .close 3 0x419391434391
private theorem box27758_3_gram70_checked : box27758_3_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram64_right = true :=
  Tree.checkToFrom_close_eq box27758_3_gram70_run (by decide +kernel)

def box27758_3_gram64 : Tree 12 := .split 1 0x4396 1 9 (165644319852400) box27758_3_gram65 box27758_3_gram70
private theorem box27758_3_gram64_checked : box27758_3_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram46_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram64_run box27758_3_gram64_left_eq box27758_3_gram64_right_eq box27758_3_gram65_checked box27758_3_gram70_checked

def box27758_3_gram46 : Tree 12 := .split 0 0x0 4 6 (-67434296973385) box27758_3_gram47 box27758_3_gram64
theorem box27758_3_gram46_checked : box27758_3_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box27758_3_gram46_run box27758_3_gram46_left_eq box27758_3_gram46_right_eq box27758_3_gram47_checked box27758_3_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

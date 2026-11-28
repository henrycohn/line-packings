module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

/-! # Gram checks for row 27758 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_12_gram36_run : box27758_12_gram35_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram35_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram35_left

private def box27758_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram35_left 0 0 1 9 (93584593220613) false).map Grid.toRows)
private def box27758_12_gram36_left : Option (Grid 12) := box27758_12_gram36_leftRows.map Grid.ofRows
private theorem box27758_12_gram36_left_eq : splitChild? row27758Orientation.signs box27758_12_gram35_left 0 0 1 9 (93584593220613) false = box27758_12_gram36_left := by decide +kernel

private def box27758_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram35_left 0 0 1 9 (93584593220613) true).map Grid.toRows)
private def box27758_12_gram36_right : Option (Grid 12) := box27758_12_gram36_rightRows.map Grid.ofRows
private theorem box27758_12_gram36_right_eq : splitChild? row27758Orientation.signs box27758_12_gram35_left 0 0 1 9 (93584593220613) true = box27758_12_gram36_right := by decide +kernel

private def box27758_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram36_left.bind (run row27758Orientation.signs 28 0x6094906490536072539150914091534190416490914043104096609470549053607253414031954076947054759143915091409197819741))).map Grid.toRows)
private def box27758_12_gram37_run0 : Option (Grid 12) := box27758_12_gram37_run0Rows.map Grid.ofRows
private theorem box27758_12_gram37_run0_eq : (box27758_12_gram36_left.bind (run row27758Orientation.signs 28 0x6094906490536072539150914091534190416490914043104096609470549053607253414031954076947054759143915091409197819741)) = box27758_12_gram37_run0 := by decide +kernel

private theorem box27758_12_gram37_run : box27758_12_gram36_left.bind (run row27758Orientation.signs 28 0x6094906490536072539150914091534190416490914043104096609470549053607253414031954076947054759143915091409197819741) = box27758_12_gram37_run0 :=
  box27758_12_gram37_run0_eq

def box27758_12_gram37 : Tree 12 := .close 28 0x6094906490536072539150914091534190416490914043104096609470549053607253414031954076947054759143915091409197819741
private theorem box27758_12_gram37_checked : box27758_12_gram37.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram37_run (by decide +kernel)

private theorem box27758_12_gram38_run : box27758_12_gram36_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram36_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram36_right

private def box27758_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram36_right 0 0 4 6 (-97379342164345) false).map Grid.toRows)
private def box27758_12_gram38_left : Option (Grid 12) := box27758_12_gram38_leftRows.map Grid.ofRows
private theorem box27758_12_gram38_left_eq : splitChild? row27758Orientation.signs box27758_12_gram36_right 0 0 4 6 (-97379342164345) false = box27758_12_gram38_left := by decide +kernel

private def box27758_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram36_right 0 0 4 6 (-97379342164345) true).map Grid.toRows)
private def box27758_12_gram38_right : Option (Grid 12) := box27758_12_gram38_rightRows.map Grid.ofRows
private theorem box27758_12_gram38_right_eq : splitChild? row27758Orientation.signs box27758_12_gram36_right 0 0 4 6 (-97379342164345) true = box27758_12_gram38_right := by decide +kernel

private def box27758_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram38_left.bind (run row27758Orientation.signs 1 0x9764))).map Grid.toRows)
private def box27758_12_gram39_run0 : Option (Grid 12) := box27758_12_gram39_run0Rows.map Grid.ofRows
private theorem box27758_12_gram39_run0_eq : (box27758_12_gram38_left.bind (run row27758Orientation.signs 1 0x9764)) = box27758_12_gram39_run0 := by decide +kernel

private theorem box27758_12_gram39_run : box27758_12_gram38_left.bind (run row27758Orientation.signs 1 0x9764) = box27758_12_gram39_run0 :=
  box27758_12_gram39_run0_eq

private def box27758_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram39_run0 0 0 1 9 (112752252671951) false).map Grid.toRows)
private def box27758_12_gram39_left : Option (Grid 12) := box27758_12_gram39_leftRows.map Grid.ofRows
private theorem box27758_12_gram39_left_eq : splitChild? row27758Orientation.signs box27758_12_gram39_run0 0 0 1 9 (112752252671951) false = box27758_12_gram39_left := by decide +kernel

private def box27758_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram39_run0 0 0 1 9 (112752252671951) true).map Grid.toRows)
private def box27758_12_gram39_right : Option (Grid 12) := box27758_12_gram39_rightRows.map Grid.ofRows
private theorem box27758_12_gram39_right_eq : splitChild? row27758Orientation.signs box27758_12_gram39_run0 0 0 1 9 (112752252671951) true = box27758_12_gram39_right := by decide +kernel

private def box27758_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram39_left.bind (run row27758Orientation.signs 13 0x4096609490536072534140317694705475914391509197419541))).map Grid.toRows)
private def box27758_12_gram40_run0 : Option (Grid 12) := box27758_12_gram40_run0Rows.map Grid.ofRows
private theorem box27758_12_gram40_run0_eq : (box27758_12_gram39_left.bind (run row27758Orientation.signs 13 0x4096609490536072534140317694705475914391509197419541)) = box27758_12_gram40_run0 := by decide +kernel

private theorem box27758_12_gram40_run : box27758_12_gram39_left.bind (run row27758Orientation.signs 13 0x4096609490536072534140317694705475914391509197419541) = box27758_12_gram40_run0 :=
  box27758_12_gram40_run0_eq

def box27758_12_gram40 : Tree 12 := .close 13 0x4096609490536072534140317694705475914391509197419541
private theorem box27758_12_gram40_checked : box27758_12_gram40.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram40_run (by decide +kernel)

private def box27758_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram39_right.bind (run row27758Orientation.signs 15 0x705475919764762070547591709460949053534150414031439150919541))).map Grid.toRows)
private def box27758_12_gram41_run0 : Option (Grid 12) := box27758_12_gram41_run0Rows.map Grid.ofRows
private theorem box27758_12_gram41_run0_eq : (box27758_12_gram39_right.bind (run row27758Orientation.signs 15 0x705475919764762070547591709460949053534150414031439150919541)) = box27758_12_gram41_run0 := by decide +kernel

private theorem box27758_12_gram41_run : box27758_12_gram39_right.bind (run row27758Orientation.signs 15 0x705475919764762070547591709460949053534150414031439150919541) = box27758_12_gram41_run0 :=
  box27758_12_gram41_run0_eq

private def box27758_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram41_run0 0 0 4 6 (-108500462940775) false).map Grid.toRows)
private def box27758_12_gram41_left : Option (Grid 12) := box27758_12_gram41_leftRows.map Grid.ofRows
private theorem box27758_12_gram41_left_eq : splitChild? row27758Orientation.signs box27758_12_gram41_run0 0 0 4 6 (-108500462940775) false = box27758_12_gram41_left := by decide +kernel

private def box27758_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram41_run0 0 0 4 6 (-108500462940775) true).map Grid.toRows)
private def box27758_12_gram41_right : Option (Grid 12) := box27758_12_gram41_rightRows.map Grid.ofRows
private theorem box27758_12_gram41_right_eq : splitChild? row27758Orientation.signs box27758_12_gram41_run0 0 0 4 6 (-108500462940775) true = box27758_12_gram41_right := by decide +kernel

private def box27758_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram41_left.bind (run row27758Orientation.signs 4 0x4096607276416194))).map Grid.toRows)
private def box27758_12_gram42_run0 : Option (Grid 12) := box27758_12_gram42_run0Rows.map Grid.ofRows
private theorem box27758_12_gram42_run0_eq : (box27758_12_gram41_left.bind (run row27758Orientation.signs 4 0x4096607276416194)) = box27758_12_gram42_run0 := by decide +kernel

private theorem box27758_12_gram42_run : box27758_12_gram41_left.bind (run row27758Orientation.signs 4 0x4096607276416194) = box27758_12_gram42_run0 :=
  box27758_12_gram42_run0_eq

def box27758_12_gram42 : Tree 12 := .close 4 0x4096607276416194
private theorem box27758_12_gram42_checked : box27758_12_gram42.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram41_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram42_run (by decide +kernel)

private def box27758_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram41_right.bind (run row27758Orientation.signs 32 0xa1656574a0617620a16565746072706276207694607270629741754176947194976497417620719497646072706276949741719497647620607270627694a4519741719497647620a164a06460727062764161946094))).map Grid.toRows)
private def box27758_12_gram43_run0 : Option (Grid 12) := box27758_12_gram43_run0Rows.map Grid.ofRows
private theorem box27758_12_gram43_run0_eq : (box27758_12_gram41_right.bind (run row27758Orientation.signs 32 0xa1656574a0617620a16565746072706276207694607270629741754176947194976497417620719497646072706276949741719497647620607270627694a4519741719497647620a164a06460727062764161946094)) = box27758_12_gram43_run0 := by decide +kernel

private def box27758_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram43_run0.bind (run row27758Orientation.signs 11 0xa1656574a0617620a165657460727062762076946072))).map Grid.toRows)
private def box27758_12_gram43_run32 : Option (Grid 12) := box27758_12_gram43_run32Rows.map Grid.ofRows
private theorem box27758_12_gram43_run32_eq : (box27758_12_gram43_run0.bind (run row27758Orientation.signs 11 0xa1656574a0617620a165657460727062762076946072)) = box27758_12_gram43_run32 := by decide +kernel

private theorem box27758_12_gram43_run : box27758_12_gram41_right.bind (run row27758Orientation.signs 43 0xa1656574a0617620a16565746072706276207694607270629741754176947194976497417620719497646072706276949741719497647620607270627694a4519741719497647620a164a06460727062764161946094) = box27758_12_gram43_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0xa1656574a0617620a16565746072706276207694607270629741754176947194976497417620719497646072706276949741719497647620607270627694a4519741719497647620a164a06460727062764161946094 box27758_12_gram43_run0_eq (box27758_12_gram43_run32_eq)

private def box27758_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram43_run32 0 0 1 9 (122336082397620) false).map Grid.toRows)
private def box27758_12_gram43_left : Option (Grid 12) := box27758_12_gram43_leftRows.map Grid.ofRows
private theorem box27758_12_gram43_left_eq : splitChild? row27758Orientation.signs box27758_12_gram43_run32 0 0 1 9 (122336082397620) false = box27758_12_gram43_left := by decide +kernel

private def box27758_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram43_run32 0 0 1 9 (122336082397620) true).map Grid.toRows)
private def box27758_12_gram43_right : Option (Grid 12) := box27758_12_gram43_rightRows.map Grid.ofRows
private theorem box27758_12_gram43_right_eq : splitChild? row27758Orientation.signs box27758_12_gram43_run32 0 0 1 9 (122336082397620) true = box27758_12_gram43_right := by decide +kernel

private def box27758_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram43_left.bind (run row27758Orientation.signs 4 0x7062769470919741))).map Grid.toRows)
private def box27758_12_gram44_run0 : Option (Grid 12) := box27758_12_gram44_run0Rows.map Grid.ofRows
private theorem box27758_12_gram44_run0_eq : (box27758_12_gram43_left.bind (run row27758Orientation.signs 4 0x7062769470919741)) = box27758_12_gram44_run0 := by decide +kernel

private theorem box27758_12_gram44_run : box27758_12_gram43_left.bind (run row27758Orientation.signs 4 0x7062769470919741) = box27758_12_gram44_run0 :=
  box27758_12_gram44_run0_eq

def box27758_12_gram44 : Tree 12 := .close 4 0x7062769470919741
private theorem box27758_12_gram44_checked : box27758_12_gram44.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram44_run (by decide +kernel)

private def box27758_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram43_right.bind (run row27758Orientation.signs 21 0x41a5a185a1848593a451a84185415341a450a16565946194a1848493819343915091a06195419031a450))).map Grid.toRows)
private def box27758_12_gram45_run0 : Option (Grid 12) := box27758_12_gram45_run0Rows.map Grid.ofRows
private theorem box27758_12_gram45_run0_eq : (box27758_12_gram43_right.bind (run row27758Orientation.signs 21 0x41a5a185a1848593a451a84185415341a450a16565946194a1848493819343915091a06195419031a450)) = box27758_12_gram45_run0 := by decide +kernel

private theorem box27758_12_gram45_run : box27758_12_gram43_right.bind (run row27758Orientation.signs 21 0x41a5a185a1848593a451a84185415341a450a16565946194a1848493819343915091a06195419031a450) = box27758_12_gram45_run0 :=
  box27758_12_gram45_run0_eq

def box27758_12_gram45 : Tree 12 := .close 21 0x41a5a185a1848593a451a84185415341a450a16565946194a1848493819343915091a06195419031a450
private theorem box27758_12_gram45_checked : box27758_12_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram45_run (by decide +kernel)

def box27758_12_gram43 : Tree 12 := .split 43 0xa1656574a0617620a16565746072706276207694607270629741754176947194976497417620719497646072706276949741719497647620607270627694a4519741719497647620a164a06460727062764161946094 1 9 (122336082397620) box27758_12_gram44 box27758_12_gram45
private theorem box27758_12_gram43_checked : box27758_12_gram43.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram43_run box27758_12_gram43_left_eq box27758_12_gram43_right_eq box27758_12_gram44_checked box27758_12_gram45_checked

def box27758_12_gram41 : Tree 12 := .split 15 0x705475919764762070547591709460949053534150414031439150919541 4 6 (-108500462940775) box27758_12_gram42 box27758_12_gram43
private theorem box27758_12_gram41_checked : box27758_12_gram41.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram39_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram41_run box27758_12_gram41_left_eq box27758_12_gram41_right_eq box27758_12_gram42_checked box27758_12_gram43_checked

def box27758_12_gram39 : Tree 12 := .split 1 0x9764 1 9 (112752252671951) box27758_12_gram40 box27758_12_gram41
private theorem box27758_12_gram39_checked : box27758_12_gram39.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram39_run box27758_12_gram39_left_eq box27758_12_gram39_right_eq box27758_12_gram40_checked box27758_12_gram41_checked

private theorem box27758_12_gram46_run : box27758_12_gram38_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram38_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram38_right

private def box27758_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram38_right 0 0 1 9 (112752252671951) false).map Grid.toRows)
private def box27758_12_gram46_left : Option (Grid 12) := box27758_12_gram46_leftRows.map Grid.ofRows
private theorem box27758_12_gram46_left_eq : splitChild? row27758Orientation.signs box27758_12_gram38_right 0 0 1 9 (112752252671951) false = box27758_12_gram46_left := by decide +kernel

private def box27758_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram38_right 0 0 1 9 (112752252671951) true).map Grid.toRows)
private def box27758_12_gram46_right : Option (Grid 12) := box27758_12_gram46_rightRows.map Grid.ofRows
private theorem box27758_12_gram46_right_eq : splitChild? row27758Orientation.signs box27758_12_gram38_right 0 0 1 9 (112752252671951) true = box27758_12_gram46_right := by decide +kernel

private def box27758_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram46_left.bind (run row27758Orientation.signs 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541))).map Grid.toRows)
private def box27758_12_gram47_run0 : Option (Grid 12) := box27758_12_gram47_run0Rows.map Grid.ofRows
private theorem box27758_12_gram47_run0_eq : (box27758_12_gram46_left.bind (run row27758Orientation.signs 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541)) = box27758_12_gram47_run0 := by decide +kernel

private theorem box27758_12_gram47_run : box27758_12_gram46_left.bind (run row27758Orientation.signs 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541) = box27758_12_gram47_run0 :=
  box27758_12_gram47_run0_eq

private def box27758_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram47_run0 0 0 4 6 (-86258221387916) false).map Grid.toRows)
private def box27758_12_gram47_left : Option (Grid 12) := box27758_12_gram47_leftRows.map Grid.ofRows
private theorem box27758_12_gram47_left_eq : splitChild? row27758Orientation.signs box27758_12_gram47_run0 0 0 4 6 (-86258221387916) false = box27758_12_gram47_left := by decide +kernel

private def box27758_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram47_run0 0 0 4 6 (-86258221387916) true).map Grid.toRows)
private def box27758_12_gram47_right : Option (Grid 12) := box27758_12_gram47_rightRows.map Grid.ofRows
private theorem box27758_12_gram47_right_eq : splitChild? row27758Orientation.signs box27758_12_gram47_run0 0 0 4 6 (-86258221387916) true = box27758_12_gram47_right := by decide +kernel

private def box27758_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram47_left.bind (run row27758Orientation.signs 11 0x91709740971040967194976460727062762076946094))).map Grid.toRows)
private def box27758_12_gram48_run0 : Option (Grid 12) := box27758_12_gram48_run0Rows.map Grid.ofRows
private theorem box27758_12_gram48_run0_eq : (box27758_12_gram47_left.bind (run row27758Orientation.signs 11 0x91709740971040967194976460727062762076946094)) = box27758_12_gram48_run0 := by decide +kernel

private theorem box27758_12_gram48_run : box27758_12_gram47_left.bind (run row27758Orientation.signs 11 0x91709740971040967194976460727062762076946094) = box27758_12_gram48_run0 :=
  box27758_12_gram48_run0_eq

def box27758_12_gram48 : Tree 12 := .close 11 0x91709740971040967194976460727062762076946094
private theorem box27758_12_gram48_checked : box27758_12_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram48_run (by decide +kernel)

private def box27758_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram47_right.bind (run row27758Orientation.signs 32 0xa165719465749764527376323250736452737632325073645273763232507364527376323250736452735263763232507364527376323250527332505273325052979764736492537591974192703250762052a6719470946574976497415260762032107194709497649264a164a06252614260216065407620619470946094))).map Grid.toRows)
private def box27758_12_gram49_run0 : Option (Grid 12) := box27758_12_gram49_run0Rows.map Grid.ofRows
private theorem box27758_12_gram49_run0_eq : (box27758_12_gram47_right.bind (run row27758Orientation.signs 32 0xa165719465749764527376323250736452737632325073645273763232507364527376323250736452735263763232507364527376323250527332505273325052979764736492537591974192703250762052a6719470946574976497415260762032107194709497649264a164a06252614260216065407620619470946094)) = box27758_12_gram49_run0 := by decide +kernel

private def box27758_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram49_run0.bind (run row27758Orientation.signs 32 0xa1657194657497645273763232507364527376323250736452737632325073645273763232507364527352637632325073645273763232505273325052733250))).map Grid.toRows)
private def box27758_12_gram49_run32 : Option (Grid 12) := box27758_12_gram49_run32Rows.map Grid.ofRows
private theorem box27758_12_gram49_run32_eq : (box27758_12_gram49_run0.bind (run row27758Orientation.signs 32 0xa1657194657497645273763232507364527376323250736452737632325073645273763232507364527352637632325073645273763232505273325052733250)) = box27758_12_gram49_run32 := by decide +kernel

private theorem box27758_12_gram49_run : box27758_12_gram47_right.bind (run row27758Orientation.signs 64 0xa165719465749764527376323250736452737632325073645273763232507364527376323250736452735263763232507364527376323250527332505273325052979764736492537591974192703250762052a6719470946574976497415260762032107194709497649264a164a06252614260216065407620619470946094) = box27758_12_gram49_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0xa165719465749764527376323250736452737632325073645273763232507364527376323250736452735263763232507364527376323250527332505273325052979764736492537591974192703250762052a6719470946574976497415260762032107194709497649264a164a06252614260216065407620619470946094 box27758_12_gram49_run0_eq (box27758_12_gram49_run32_eq)

private def box27758_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram49_run32 0 0 1 9 (103168422946282) false).map Grid.toRows)
private def box27758_12_gram49_left : Option (Grid 12) := box27758_12_gram49_leftRows.map Grid.ofRows
private theorem box27758_12_gram49_left_eq : splitChild? row27758Orientation.signs box27758_12_gram49_run32 0 0 1 9 (103168422946282) false = box27758_12_gram49_left := by decide +kernel

private def box27758_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram49_run32 0 0 1 9 (103168422946282) true).map Grid.toRows)
private def box27758_12_gram49_right : Option (Grid 12) := box27758_12_gram49_rightRows.map Grid.ofRows
private theorem box27758_12_gram49_right_eq : splitChild? row27758Orientation.signs box27758_12_gram49_run32 0 0 1 9 (103168422946282) true = box27758_12_gram49_right := by decide +kernel

private def box27758_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram49_left.bind (run row27758Orientation.signs 10 0x4096609490536072509153414031769443919741))).map Grid.toRows)
private def box27758_12_gram50_run0 : Option (Grid 12) := box27758_12_gram50_run0Rows.map Grid.ofRows
private theorem box27758_12_gram50_run0_eq : (box27758_12_gram49_left.bind (run row27758Orientation.signs 10 0x4096609490536072509153414031769443919741)) = box27758_12_gram50_run0 := by decide +kernel

private theorem box27758_12_gram50_run : box27758_12_gram49_left.bind (run row27758Orientation.signs 10 0x4096609490536072509153414031769443919741) = box27758_12_gram50_run0 :=
  box27758_12_gram50_run0_eq

def box27758_12_gram50 : Tree 12 := .close 10 0x4096609490536072509153414031769443919741
private theorem box27758_12_gram50_checked : box27758_12_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram50_run (by decide +kernel)

private def box27758_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram49_right.bind (run row27758Orientation.signs 32 0x50a660a5a085609465748593a062763280915091a051a84153414031a4503250a495a16576946594639461946094657473648493819352739053763273915391439150914091a0519741954190313250))).map Grid.toRows)
private def box27758_12_gram51_run0 : Option (Grid 12) := box27758_12_gram51_run0Rows.map Grid.ofRows
private theorem box27758_12_gram51_run0_eq : (box27758_12_gram49_right.bind (run row27758Orientation.signs 32 0x50a660a5a085609465748593a062763280915091a051a84153414031a4503250a495a16576946594639461946094657473648493819352739053763273915391439150914091a0519741954190313250)) = box27758_12_gram51_run0 := by decide +kernel

private def box27758_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram51_run0.bind (run row27758Orientation.signs 8 0x50a660a5a085609465748593a0627632))).map Grid.toRows)
private def box27758_12_gram51_run32 : Option (Grid 12) := box27758_12_gram51_run32Rows.map Grid.ofRows
private theorem box27758_12_gram51_run32_eq : (box27758_12_gram51_run0.bind (run row27758Orientation.signs 8 0x50a660a5a085609465748593a0627632)) = box27758_12_gram51_run32 := by decide +kernel

private theorem box27758_12_gram51_run : box27758_12_gram49_right.bind (run row27758Orientation.signs 40 0x50a660a5a085609465748593a062763280915091a051a84153414031a4503250a495a16576946594639461946094657473648493819352739053763273915391439150914091a0519741954190313250) = box27758_12_gram51_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x50a660a5a085609465748593a062763280915091a051a84153414031a4503250a495a16576946594639461946094657473648493819352739053763273915391439150914091a0519741954190313250 box27758_12_gram51_run0_eq (box27758_12_gram51_run32_eq)

def box27758_12_gram51 : Tree 12 := .close 40 0x50a660a5a085609465748593a062763280915091a051a84153414031a4503250a495a16576946594639461946094657473648493819352739053763273915391439150914091a0519741954190313250
private theorem box27758_12_gram51_checked : box27758_12_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram51_run (by decide +kernel)

def box27758_12_gram49 : Tree 12 := .split 64 0xa165719465749764527376323250736452737632325073645273763232507364527376323250736452735263763232507364527376323250527332505273325052979764736492537591974192703250762052a6719470946574976497415260762032107194709497649264a164a06252614260216065407620619470946094 1 9 (103168422946282) box27758_12_gram50 box27758_12_gram51
private theorem box27758_12_gram49_checked : box27758_12_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram47_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram49_run box27758_12_gram49_left_eq box27758_12_gram49_right_eq box27758_12_gram50_checked box27758_12_gram51_checked

def box27758_12_gram47 : Tree 12 := .split 19 0x9053974195407194976476207094609470549053759197815341403181934391509197419541 4 6 (-86258221387916) box27758_12_gram48 box27758_12_gram49
private theorem box27758_12_gram47_checked : box27758_12_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram47_run box27758_12_gram47_left_eq box27758_12_gram47_right_eq box27758_12_gram48_checked box27758_12_gram49_checked

private def box27758_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram46_right.bind (run row27758Orientation.signs 8 0x75848593403153914391509195419031))).map Grid.toRows)
private def box27758_12_gram52_run0 : Option (Grid 12) := box27758_12_gram52_run0Rows.map Grid.ofRows
private theorem box27758_12_gram52_run0_eq : (box27758_12_gram46_right.bind (run row27758Orientation.signs 8 0x75848593403153914391509195419031)) = box27758_12_gram52_run0 := by decide +kernel

private theorem box27758_12_gram52_run : box27758_12_gram46_right.bind (run row27758Orientation.signs 8 0x75848593403153914391509195419031) = box27758_12_gram52_run0 :=
  box27758_12_gram52_run0_eq

private def box27758_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram52_run0 0 0 4 6 (-86258221387916) false).map Grid.toRows)
private def box27758_12_gram52_left : Option (Grid 12) := box27758_12_gram52_leftRows.map Grid.ofRows
private theorem box27758_12_gram52_left_eq : splitChild? row27758Orientation.signs box27758_12_gram52_run0 0 0 4 6 (-86258221387916) false = box27758_12_gram52_left := by decide +kernel

private def box27758_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram52_run0 0 0 4 6 (-86258221387916) true).map Grid.toRows)
private def box27758_12_gram52_right : Option (Grid 12) := box27758_12_gram52_rightRows.map Grid.ofRows
private theorem box27758_12_gram52_right_eq : splitChild? row27758Orientation.signs box27758_12_gram52_run0 0 0 4 6 (-86258221387916) true = box27758_12_gram52_right := by decide +kernel

private def box27758_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram52_left.bind (run row27758Orientation.signs 4 0x9764762070546094))).map Grid.toRows)
private def box27758_12_gram53_run0 : Option (Grid 12) := box27758_12_gram53_run0Rows.map Grid.ofRows
private theorem box27758_12_gram53_run0_eq : (box27758_12_gram52_left.bind (run row27758Orientation.signs 4 0x9764762070546094)) = box27758_12_gram53_run0 := by decide +kernel

private theorem box27758_12_gram53_run : box27758_12_gram52_left.bind (run row27758Orientation.signs 4 0x9764762070546094) = box27758_12_gram53_run0 :=
  box27758_12_gram53_run0_eq

private def box27758_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram53_run0 0 0 1 9 (122336082397620) false).map Grid.toRows)
private def box27758_12_gram53_left : Option (Grid 12) := box27758_12_gram53_leftRows.map Grid.ofRows
private theorem box27758_12_gram53_left_eq : splitChild? row27758Orientation.signs box27758_12_gram53_run0 0 0 1 9 (122336082397620) false = box27758_12_gram53_left := by decide +kernel

private def box27758_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram53_run0 0 0 1 9 (122336082397620) true).map Grid.toRows)
private def box27758_12_gram53_right : Option (Grid 12) := box27758_12_gram53_rightRows.map Grid.ofRows
private theorem box27758_12_gram53_right_eq : splitChild? row27758Orientation.signs box27758_12_gram53_run0 0 0 1 9 (122336082397620) true = box27758_12_gram53_right := by decide +kernel

private def box27758_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram53_left.bind (run row27758Orientation.signs 32 0xa2818271a261826187412160a1656574617471646072827065407620759460949764a1647054905360727062764153414031762061946094705481938643759143918091509195419031))).map Grid.toRows)
private def box27758_12_gram54_run0 : Option (Grid 12) := box27758_12_gram54_run0Rows.map Grid.ofRows
private theorem box27758_12_gram54_run0_eq : (box27758_12_gram53_left.bind (run row27758Orientation.signs 32 0xa2818271a261826187412160a1656574617471646072827065407620759460949764a1647054905360727062764153414031762061946094705481938643759143918091509195419031)) = box27758_12_gram54_run0 := by decide +kernel

private def box27758_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram54_run0.bind (run row27758Orientation.signs 5 0xa2818271a26182618741))).map Grid.toRows)
private def box27758_12_gram54_run32 : Option (Grid 12) := box27758_12_gram54_run32Rows.map Grid.ofRows
private theorem box27758_12_gram54_run32_eq : (box27758_12_gram54_run0.bind (run row27758Orientation.signs 5 0xa2818271a26182618741)) = box27758_12_gram54_run32 := by decide +kernel

private theorem box27758_12_gram54_run : box27758_12_gram53_left.bind (run row27758Orientation.signs 37 0xa2818271a261826187412160a1656574617471646072827065407620759460949764a1647054905360727062764153414031762061946094705481938643759143918091509195419031) = box27758_12_gram54_run32 :=
  run_from_eq row27758Orientation.signs 32 5 0xa2818271a261826187412160a1656574617471646072827065407620759460949764a1647054905360727062764153414031762061946094705481938643759143918091509195419031 box27758_12_gram54_run0_eq (box27758_12_gram54_run32_eq)

def box27758_12_gram54 : Tree 12 := .close 37 0xa2818271a261826187412160a1656574617471646072827065407620759460949764a1647054905360727062764153414031762061946094705481938643759143918091509195419031
private theorem box27758_12_gram54_checked : box27758_12_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram54_run (by decide +kernel)

private def box27758_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram53_right.bind (run row27758Orientation.signs 32 0x85baa841a450a1656574a461a0617620a16570946574976470547620759470946094b5849764a164705485935341403176206594619470548493819375914391509195419031))).map Grid.toRows)
private def box27758_12_gram55_run0 : Option (Grid 12) := box27758_12_gram55_run0Rows.map Grid.ofRows
private theorem box27758_12_gram55_run0_eq : (box27758_12_gram53_right.bind (run row27758Orientation.signs 32 0x85baa841a450a1656574a461a0617620a16570946574976470547620759470946094b5849764a164705485935341403176206594619470548493819375914391509195419031)) = box27758_12_gram55_run0 := by decide +kernel

private def box27758_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram55_run0.bind (run row27758Orientation.signs 3 0x85baa841a450))).map Grid.toRows)
private def box27758_12_gram55_run32 : Option (Grid 12) := box27758_12_gram55_run32Rows.map Grid.ofRows
private theorem box27758_12_gram55_run32_eq : (box27758_12_gram55_run0.bind (run row27758Orientation.signs 3 0x85baa841a450)) = box27758_12_gram55_run32 := by decide +kernel

private theorem box27758_12_gram55_run : box27758_12_gram53_right.bind (run row27758Orientation.signs 35 0x85baa841a450a1656574a461a0617620a16570946574976470547620759470946094b5849764a164705485935341403176206594619470548493819375914391509195419031) = box27758_12_gram55_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0x85baa841a450a1656574a461a0617620a16570946574976470547620759470946094b5849764a164705485935341403176206594619470548493819375914391509195419031 box27758_12_gram55_run0_eq (box27758_12_gram55_run32_eq)

def box27758_12_gram55 : Tree 12 := .close 35 0x85baa841a450a1656574a461a0617620a16570946574976470547620759470946094b5849764a164705485935341403176206594619470548493819375914391509195419031
private theorem box27758_12_gram55_checked : box27758_12_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram55_run (by decide +kernel)

def box27758_12_gram53 : Tree 12 := .split 4 0x9764762070546094 1 9 (122336082397620) box27758_12_gram54 box27758_12_gram55
private theorem box27758_12_gram53_checked : box27758_12_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram53_run box27758_12_gram53_left_eq box27758_12_gram53_right_eq box27758_12_gram54_checked box27758_12_gram55_checked

private def box27758_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram52_right.bind (run row27758Orientation.signs 9 0x976476207054759197647620705470946094))).map Grid.toRows)
private def box27758_12_gram56_run0 : Option (Grid 12) := box27758_12_gram56_run0Rows.map Grid.ofRows
private theorem box27758_12_gram56_run0_eq : (box27758_12_gram52_right.bind (run row27758Orientation.signs 9 0x976476207054759197647620705470946094)) = box27758_12_gram56_run0 := by decide +kernel

private theorem box27758_12_gram56_run : box27758_12_gram52_right.bind (run row27758Orientation.signs 9 0x976476207054759197647620705470946094) = box27758_12_gram56_run0 :=
  box27758_12_gram56_run0_eq

private def box27758_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram56_run0 0 0 1 9 (122336082397620) false).map Grid.toRows)
private def box27758_12_gram56_left : Option (Grid 12) := box27758_12_gram56_leftRows.map Grid.ofRows
private theorem box27758_12_gram56_left_eq : splitChild? row27758Orientation.signs box27758_12_gram56_run0 0 0 1 9 (122336082397620) false = box27758_12_gram56_left := by decide +kernel

private def box27758_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram56_run0 0 0 1 9 (122336082397620) true).map Grid.toRows)
private def box27758_12_gram56_right : Option (Grid 12) := box27758_12_gram56_rightRows.map Grid.ofRows
private theorem box27758_12_gram56_right_eq : splitChild? row27758Orientation.signs box27758_12_gram56_run0 0 0 1 9 (122336082397620) true = box27758_12_gram56_right := by decide +kernel

private def box27758_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram56_left.bind (run row27758Orientation.signs 32 0x50a660a5a0856574a061a8418490a4507620a165709465749764a06280915091a0519741654076207194709460949764a164a154705485939053534140317620a4956194709470548193759143915091974195419031))).map Grid.toRows)
private def box27758_12_gram57_run0 : Option (Grid 12) := box27758_12_gram57_run0Rows.map Grid.ofRows
private theorem box27758_12_gram57_run0_eq : (box27758_12_gram56_left.bind (run row27758Orientation.signs 32 0x50a660a5a0856574a061a8418490a4507620a165709465749764a06280915091a0519741654076207194709460949764a164a154705485939053534140317620a4956194709470548193759143915091974195419031)) = box27758_12_gram57_run0 := by decide +kernel

private def box27758_12_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram57_run0.bind (run row27758Orientation.signs 11 0x50a660a5a0856574a061a8418490a4507620a1657094))).map Grid.toRows)
private def box27758_12_gram57_run32 : Option (Grid 12) := box27758_12_gram57_run32Rows.map Grid.ofRows
private theorem box27758_12_gram57_run32_eq : (box27758_12_gram57_run0.bind (run row27758Orientation.signs 11 0x50a660a5a0856574a061a8418490a4507620a1657094)) = box27758_12_gram57_run32 := by decide +kernel

private theorem box27758_12_gram57_run : box27758_12_gram56_left.bind (run row27758Orientation.signs 43 0x50a660a5a0856574a061a8418490a4507620a165709465749764a06280915091a0519741654076207194709460949764a164a154705485939053534140317620a4956194709470548193759143915091974195419031) = box27758_12_gram57_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x50a660a5a0856574a061a8418490a4507620a165709465749764a06280915091a0519741654076207194709460949764a164a154705485939053534140317620a4956194709470548193759143915091974195419031 box27758_12_gram57_run0_eq (box27758_12_gram57_run32_eq)

def box27758_12_gram57 : Tree 12 := .close 43 0x50a660a5a0856574a061a8418490a4507620a165709465749764a06280915091a0519741654076207194709460949764a164a154705485939053534140317620a4956194709470548193759143915091974195419031
private theorem box27758_12_gram57_checked : box27758_12_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram57_run (by decide +kernel)

private def box27758_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram56_right.bind (run row27758Orientation.signs 26 0x9054958385baa861a841a450a165a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031))).map Grid.toRows)
private def box27758_12_gram58_run0 : Option (Grid 12) := box27758_12_gram58_run0Rows.map Grid.ofRows
private theorem box27758_12_gram58_run0_eq : (box27758_12_gram56_right.bind (run row27758Orientation.signs 26 0x9054958385baa861a841a450a165a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031)) = box27758_12_gram58_run0 := by decide +kernel

private theorem box27758_12_gram58_run : box27758_12_gram56_right.bind (run row27758Orientation.signs 26 0x9054958385baa861a841a450a165a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031) = box27758_12_gram58_run0 :=
  box27758_12_gram58_run0_eq

def box27758_12_gram58 : Tree 12 := .close 26 0x9054958385baa861a841a450a165a0616540a1656094b5848593654153414031a495869465946194849381934391509195419031
private theorem box27758_12_gram58_checked : box27758_12_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram58_run (by decide +kernel)

def box27758_12_gram56 : Tree 12 := .split 9 0x976476207054759197647620705470946094 1 9 (122336082397620) box27758_12_gram57 box27758_12_gram58
private theorem box27758_12_gram56_checked : box27758_12_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram52_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram56_run box27758_12_gram56_left_eq box27758_12_gram56_right_eq box27758_12_gram57_checked box27758_12_gram58_checked

def box27758_12_gram52 : Tree 12 := .split 8 0x75848593403153914391509195419031 4 6 (-86258221387916) box27758_12_gram53 box27758_12_gram56
private theorem box27758_12_gram52_checked : box27758_12_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram52_run box27758_12_gram52_left_eq box27758_12_gram52_right_eq box27758_12_gram53_checked box27758_12_gram56_checked

def box27758_12_gram46 : Tree 12 := .split 0 0x0 1 9 (112752252671951) box27758_12_gram47 box27758_12_gram52
private theorem box27758_12_gram46_checked : box27758_12_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram46_run box27758_12_gram46_left_eq box27758_12_gram46_right_eq box27758_12_gram47_checked box27758_12_gram52_checked

def box27758_12_gram38 : Tree 12 := .split 0 0x0 4 6 (-97379342164345) box27758_12_gram39 box27758_12_gram46
private theorem box27758_12_gram38_checked : box27758_12_gram38.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram38_run box27758_12_gram38_left_eq box27758_12_gram38_right_eq box27758_12_gram39_checked box27758_12_gram46_checked

def box27758_12_gram36 : Tree 12 := .split 0 0x0 1 9 (93584593220613) box27758_12_gram37 box27758_12_gram38
theorem box27758_12_gram36_checked : box27758_12_gram36.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram36_run box27758_12_gram36_left_eq box27758_12_gram36_right_eq box27758_12_gram37_checked box27758_12_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

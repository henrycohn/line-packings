module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box03.Bounds

/-! # Gram checks for row 27919 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram25_right.bind (run row27919Orientation.signs 3 0x854171545471))).map Grid.toRows)
private def box27919_3_gram99_run0 : Option (Grid 12) := box27919_3_gram99_run0Rows.map Grid.ofRows
private theorem box27919_3_gram99_run0_eq : (box27919_3_gram25_right.bind (run row27919Orientation.signs 3 0x854171545471)) = box27919_3_gram99_run0 := by decide +kernel

private theorem box27919_3_gram99_run : box27919_3_gram25_right.bind (run row27919Orientation.signs 3 0x854171545471) = box27919_3_gram99_run0 :=
  box27919_3_gram99_run0_eq

private def box27919_3_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram99_run0 0 0 3 7 (63937605559042) false).map Grid.toRows)
private def box27919_3_gram99_left : Option (Grid 12) := box27919_3_gram99_leftRows.map Grid.ofRows
private theorem box27919_3_gram99_left_eq : splitChild? row27919Orientation.signs box27919_3_gram99_run0 0 0 3 7 (63937605559042) false = box27919_3_gram99_left := by decide +kernel

private def box27919_3_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram99_run0 0 0 3 7 (63937605559042) true).map Grid.toRows)
private def box27919_3_gram99_right : Option (Grid 12) := box27919_3_gram99_rightRows.map Grid.ofRows
private theorem box27919_3_gram99_right_eq : splitChild? row27919Orientation.signs box27919_3_gram99_run0 0 0 3 7 (63937605559042) true = box27919_3_gram99_right := by decide +kernel

private def box27919_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram99_left.bind (run row27919Orientation.signs 29 0x94505341504140317154905354714371534150414031715454714371715454717154547132709740715454717031945043757154547150717031))).map Grid.toRows)
private def box27919_3_gram100_run0 : Option (Grid 12) := box27919_3_gram100_run0Rows.map Grid.ofRows
private theorem box27919_3_gram100_run0_eq : (box27919_3_gram99_left.bind (run row27919Orientation.signs 29 0x94505341504140317154905354714371534150414031715454714371715454717154547132709740715454717031945043757154547150717031)) = box27919_3_gram100_run0 := by decide +kernel

private theorem box27919_3_gram100_run : box27919_3_gram99_left.bind (run row27919Orientation.signs 29 0x94505341504140317154905354714371534150414031715454714371715454717154547132709740715454717031945043757154547150717031) = box27919_3_gram100_run0 :=
  box27919_3_gram100_run0_eq

private def box27919_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram100_run0 0 0 3 7 (40382935357842) false).map Grid.toRows)
private def box27919_3_gram100_left : Option (Grid 12) := box27919_3_gram100_leftRows.map Grid.ofRows
private theorem box27919_3_gram100_left_eq : splitChild? row27919Orientation.signs box27919_3_gram100_run0 0 0 3 7 (40382935357842) false = box27919_3_gram100_left := by decide +kernel

private def box27919_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram100_run0 0 0 3 7 (40382935357842) true).map Grid.toRows)
private def box27919_3_gram100_right : Option (Grid 12) := box27919_3_gram100_rightRows.map Grid.ofRows
private theorem box27919_3_gram100_right_eq : splitChild? row27919Orientation.signs box27919_3_gram100_run0 0 0 3 7 (40382935357842) true = box27919_3_gram100_right := by decide +kernel

private def box27919_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram100_left.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371))).map Grid.toRows)
private def box27919_3_gram101_run0 : Option (Grid 12) := box27919_3_gram101_run0Rows.map Grid.ofRows
private theorem box27919_3_gram101_run0_eq : (box27919_3_gram100_left.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371)) = box27919_3_gram101_run0 := by decide +kernel

private theorem box27919_3_gram101_run : box27919_3_gram100_left.bind (run row27919Orientation.signs 10 0x32a5a395a5745273a7913250a194917397535371) = box27919_3_gram101_run0 :=
  box27919_3_gram101_run0_eq

def box27919_3_gram101 : Tree 12 := .close 10 0x32a5a395a5745273a7913250a194917397535371
private theorem box27919_3_gram101_checked : box27919_3_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram100_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram101_run (by decide +kernel)

private def box27919_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram100_right.bind (run row27919Orientation.signs 15 0x732032a5a395a5745273a79153413250a194527391739753537143717031))).map Grid.toRows)
private def box27919_3_gram102_run0 : Option (Grid 12) := box27919_3_gram102_run0Rows.map Grid.ofRows
private theorem box27919_3_gram102_run0_eq : (box27919_3_gram100_right.bind (run row27919Orientation.signs 15 0x732032a5a395a5745273a79153413250a194527391739753537143717031)) = box27919_3_gram102_run0 := by decide +kernel

private theorem box27919_3_gram102_run : box27919_3_gram100_right.bind (run row27919Orientation.signs 15 0x732032a5a395a5745273a79153413250a194527391739753537143717031) = box27919_3_gram102_run0 :=
  box27919_3_gram102_run0_eq

def box27919_3_gram102 : Tree 12 := .close 15 0x732032a5a395a5745273a79153413250a194527391739753537143717031
private theorem box27919_3_gram102_checked : box27919_3_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram100_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram102_run (by decide +kernel)

def box27919_3_gram100 : Tree 12 := .split 29 0x94505341504140317154905354714371534150414031715454714371715454717154547132709740715454717031945043757154547150717031 3 7 (40382935357842) box27919_3_gram101 box27919_3_gram102
private theorem box27919_3_gram100_checked : box27919_3_gram100.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram99_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram100_run box27919_3_gram100_left_eq box27919_3_gram100_right_eq box27919_3_gram101_checked box27919_3_gram102_checked

private def box27919_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram99_right.bind (run row27919Orientation.signs 13 0x7154547171549783547171545471715454714375715454715371))).map Grid.toRows)
private def box27919_3_gram103_run0 : Option (Grid 12) := box27919_3_gram103_run0Rows.map Grid.ofRows
private theorem box27919_3_gram103_run0_eq : (box27919_3_gram99_right.bind (run row27919Orientation.signs 13 0x7154547171549783547171545471715454714375715454715371)) = box27919_3_gram103_run0 := by decide +kernel

private theorem box27919_3_gram103_run : box27919_3_gram99_right.bind (run row27919Orientation.signs 13 0x7154547171549783547171545471715454714375715454715371) = box27919_3_gram103_run0 :=
  box27919_3_gram103_run0_eq

private def box27919_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram103_run0 0 0 3 7 (87492275760242) false).map Grid.toRows)
private def box27919_3_gram103_left : Option (Grid 12) := box27919_3_gram103_leftRows.map Grid.ofRows
private theorem box27919_3_gram103_left_eq : splitChild? row27919Orientation.signs box27919_3_gram103_run0 0 0 3 7 (87492275760242) false = box27919_3_gram103_left := by decide +kernel

private def box27919_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram103_run0 0 0 3 7 (87492275760242) true).map Grid.toRows)
private def box27919_3_gram103_right : Option (Grid 12) := box27919_3_gram103_rightRows.map Grid.ofRows
private theorem box27919_3_gram103_right_eq : splitChild? row27919Orientation.signs box27919_3_gram103_run0 0 0 3 7 (87492275760242) true = box27919_3_gram103_right := by decide +kernel

private def box27919_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram103_left.bind (run row27919Orientation.signs 1 0x5371))).map Grid.toRows)
private def box27919_3_gram104_run0 : Option (Grid 12) := box27919_3_gram104_run0Rows.map Grid.ofRows
private theorem box27919_3_gram104_run0_eq : (box27919_3_gram103_left.bind (run row27919Orientation.signs 1 0x5371)) = box27919_3_gram104_run0 := by decide +kernel

private theorem box27919_3_gram104_run : box27919_3_gram103_left.bind (run row27919Orientation.signs 1 0x5371) = box27919_3_gram104_run0 :=
  box27919_3_gram104_run0_eq

private def box27919_3_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram104_run0 0 0 3 7 (75714940659642) false).map Grid.toRows)
private def box27919_3_gram104_left : Option (Grid 12) := box27919_3_gram104_leftRows.map Grid.ofRows
private theorem box27919_3_gram104_left_eq : splitChild? row27919Orientation.signs box27919_3_gram104_run0 0 0 3 7 (75714940659642) false = box27919_3_gram104_left := by decide +kernel

private def box27919_3_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram104_run0 0 0 3 7 (75714940659642) true).map Grid.toRows)
private def box27919_3_gram104_right : Option (Grid 12) := box27919_3_gram104_rightRows.map Grid.ofRows
private theorem box27919_3_gram104_right_eq : splitChild? row27919Orientation.signs box27919_3_gram104_run0 0 0 3 7 (75714940659642) true = box27919_3_gram104_right := by decide +kernel

private def box27919_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram104_left.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_3_gram105_run0 : Option (Grid 12) := box27919_3_gram105_run0Rows.map Grid.ofRows
private theorem box27919_3_gram105_run0_eq : (box27919_3_gram104_left.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031)) = box27919_3_gram105_run0 := by decide +kernel

private theorem box27919_3_gram105_run : box27919_3_gram104_left.bind (run row27919Orientation.signs 13 0x32a5a395a5745273a79153413270a19491739753945343717031) = box27919_3_gram105_run0 :=
  box27919_3_gram105_run0_eq

def box27919_3_gram105 : Tree 12 := .close 13 0x32a5a395a5745273a79153413270a19491739753945343717031
private theorem box27919_3_gram105_checked : box27919_3_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram104_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram105_run (by decide +kernel)

private def box27919_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram104_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031))).map Grid.toRows)
private def box27919_3_gram106_run0 : Option (Grid 12) := box27919_3_gram106_run0Rows.map Grid.ofRows
private theorem box27919_3_gram106_run0_eq : (box27919_3_gram104_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031)) = box27919_3_gram106_run0 := by decide +kernel

private theorem box27919_3_gram106_run : box27919_3_gram104_right.bind (run row27919Orientation.signs 12 0x32a5a395a574a7913270a194917397539453537143717031) = box27919_3_gram106_run0 :=
  box27919_3_gram106_run0_eq

def box27919_3_gram106 : Tree 12 := .close 12 0x32a5a395a574a7913270a194917397539453537143717031
private theorem box27919_3_gram106_checked : box27919_3_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram104_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram106_run (by decide +kernel)

def box27919_3_gram104 : Tree 12 := .split 1 0x5371 3 7 (75714940659642) box27919_3_gram105 box27919_3_gram106
private theorem box27919_3_gram104_checked : box27919_3_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram103_left = true :=
  Tree.checkToFrom_split_eq box27919_3_gram104_run box27919_3_gram104_left_eq box27919_3_gram104_right_eq box27919_3_gram105_checked box27919_3_gram106_checked

private def box27919_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram103_right.bind (run row27919Orientation.signs 21 0x658282712180b475b78182712180b17582712180b7858571847182712180827032708173217380737031))).map Grid.toRows)
private def box27919_3_gram107_run0 : Option (Grid 12) := box27919_3_gram107_run0Rows.map Grid.ofRows
private theorem box27919_3_gram107_run0_eq : (box27919_3_gram103_right.bind (run row27919Orientation.signs 21 0x658282712180b475b78182712180b17582712180b7858571847182712180827032708173217380737031)) = box27919_3_gram107_run0 := by decide +kernel

private theorem box27919_3_gram107_run : box27919_3_gram103_right.bind (run row27919Orientation.signs 21 0x658282712180b475b78182712180b17582712180b7858571847182712180827032708173217380737031) = box27919_3_gram107_run0 :=
  box27919_3_gram107_run0_eq

private def box27919_3_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram107_run0 0 0 3 7 (99269610860842) false).map Grid.toRows)
private def box27919_3_gram107_left : Option (Grid 12) := box27919_3_gram107_leftRows.map Grid.ofRows
private theorem box27919_3_gram107_left_eq : splitChild? row27919Orientation.signs box27919_3_gram107_run0 0 0 3 7 (99269610860842) false = box27919_3_gram107_left := by decide +kernel

private def box27919_3_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram107_run0 0 0 3 7 (99269610860842) true).map Grid.toRows)
private def box27919_3_gram107_right : Option (Grid 12) := box27919_3_gram107_rightRows.map Grid.ofRows
private theorem box27919_3_gram107_right_eq : splitChild? row27919Orientation.signs box27919_3_gram107_run0 0 0 3 7 (99269610860842) true = box27919_3_gram107_right := by decide +kernel

private def box27919_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram107_left.bind (run row27919Orientation.signs 13 0x608280628271218060b5b0848173807350436072437150717031))).map Grid.toRows)
private def box27919_3_gram108_run0 : Option (Grid 12) := box27919_3_gram108_run0Rows.map Grid.ofRows
private theorem box27919_3_gram108_run0_eq : (box27919_3_gram107_left.bind (run row27919Orientation.signs 13 0x608280628271218060b5b0848173807350436072437150717031)) = box27919_3_gram108_run0 := by decide +kernel

private theorem box27919_3_gram108_run : box27919_3_gram107_left.bind (run row27919Orientation.signs 13 0x608280628271218060b5b0848173807350436072437150717031) = box27919_3_gram108_run0 :=
  box27919_3_gram108_run0_eq

def box27919_3_gram108 : Tree 12 := .close 13 0x608280628271218060b5b0848173807350436072437150717031
private theorem box27919_3_gram108_checked : box27919_3_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram107_left = true :=
  Tree.checkToFrom_close_eq box27919_3_gram108_run (by decide +kernel)

private def box27919_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram107_right.bind (run row27919Orientation.signs 14 0x80628271218060b5b084827381738073504360724371327150717031))).map Grid.toRows)
private def box27919_3_gram109_run0 : Option (Grid 12) := box27919_3_gram109_run0Rows.map Grid.ofRows
private theorem box27919_3_gram109_run0_eq : (box27919_3_gram107_right.bind (run row27919Orientation.signs 14 0x80628271218060b5b084827381738073504360724371327150717031)) = box27919_3_gram109_run0 := by decide +kernel

private theorem box27919_3_gram109_run : box27919_3_gram107_right.bind (run row27919Orientation.signs 14 0x80628271218060b5b084827381738073504360724371327150717031) = box27919_3_gram109_run0 :=
  box27919_3_gram109_run0_eq

def box27919_3_gram109 : Tree 12 := .close 14 0x80628271218060b5b084827381738073504360724371327150717031
private theorem box27919_3_gram109_checked : box27919_3_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram107_right = true :=
  Tree.checkToFrom_close_eq box27919_3_gram109_run (by decide +kernel)

def box27919_3_gram107 : Tree 12 := .split 21 0x658282712180b475b78182712180b17582712180b7858571847182712180827032708173217380737031 3 7 (99269610860842) box27919_3_gram108 box27919_3_gram109
private theorem box27919_3_gram107_checked : box27919_3_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram103_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram107_run box27919_3_gram107_left_eq box27919_3_gram107_right_eq box27919_3_gram108_checked box27919_3_gram109_checked

def box27919_3_gram103 : Tree 12 := .split 13 0x7154547171549783547171545471715454714375715454715371 3 7 (87492275760242) box27919_3_gram104 box27919_3_gram107
private theorem box27919_3_gram103_checked : box27919_3_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram99_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram103_run box27919_3_gram103_left_eq box27919_3_gram103_right_eq box27919_3_gram104_checked box27919_3_gram107_checked

def box27919_3_gram99 : Tree 12 := .split 3 0x854171545471 3 7 (63937605559042) box27919_3_gram100 box27919_3_gram103
theorem box27919_3_gram99_checked : box27919_3_gram99.checkToFrom row27919Orientation.signs (fun _ => false) box27919_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_3_gram99_run box27919_3_gram99_left_eq box27919_3_gram99_right_eq box27919_3_gram100_checked box27919_3_gram103_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

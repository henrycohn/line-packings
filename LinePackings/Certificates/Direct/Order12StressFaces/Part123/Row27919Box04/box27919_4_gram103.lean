module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box04.Bounds

/-! # Gram checks for row 27919 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471))).map Grid.toRows)
private def box27919_4_gram103_run0 : Option (Grid 12) := box27919_4_gram103_run0Rows.map Grid.ofRows
private theorem box27919_4_gram103_run0_eq : (box27919_4_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471)) = box27919_4_gram103_run0 := by decide +kernel

private theorem box27919_4_gram103_run : box27919_4_gram25_right.bind (run row27919Orientation.signs 7 0x7154547171545471854171545471) = box27919_4_gram103_run0 :=
  box27919_4_gram103_run0_eq

private def box27919_4_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram103_run0 0 0 3 7 (64837470614226) false).map Grid.toRows)
private def box27919_4_gram103_left : Option (Grid 12) := box27919_4_gram103_leftRows.map Grid.ofRows
private theorem box27919_4_gram103_left_eq : splitChild? row27919Orientation.signs box27919_4_gram103_run0 0 0 3 7 (64837470614226) false = box27919_4_gram103_left := by decide +kernel

private def box27919_4_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram103_run0 0 0 3 7 (64837470614226) true).map Grid.toRows)
private def box27919_4_gram103_right : Option (Grid 12) := box27919_4_gram103_rightRows.map Grid.ofRows
private theorem box27919_4_gram103_right_eq : splitChild? row27919Orientation.signs box27919_4_gram103_run0 0 0 3 7 (64837470614226) true = box27919_4_gram103_right := by decide +kernel

private def box27919_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram103_left.bind (run row27919Orientation.signs 23 0x945032509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031))).map Grid.toRows)
private def box27919_4_gram104_run0 : Option (Grid 12) := box27919_4_gram104_run0Rows.map Grid.ofRows
private theorem box27919_4_gram104_run0_eq : (box27919_4_gram103_left.bind (run row27919Orientation.signs 23 0x945032509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031)) = box27919_4_gram104_run0 := by decide +kernel

private theorem box27919_4_gram104_run : box27919_4_gram103_left.bind (run row27919Orientation.signs 23 0x945032509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031) = box27919_4_gram104_run0 :=
  box27919_4_gram104_run0_eq

private def box27919_4_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram104_run0 0 0 3 7 (41371205271068) false).map Grid.toRows)
private def box27919_4_gram104_left : Option (Grid 12) := box27919_4_gram104_leftRows.map Grid.ofRows
private theorem box27919_4_gram104_left_eq : splitChild? row27919Orientation.signs box27919_4_gram104_run0 0 0 3 7 (41371205271068) false = box27919_4_gram104_left := by decide +kernel

private def box27919_4_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram104_run0 0 0 3 7 (41371205271068) true).map Grid.toRows)
private def box27919_4_gram104_right : Option (Grid 12) := box27919_4_gram104_rightRows.map Grid.ofRows
private theorem box27919_4_gram104_right_eq : splitChild? row27919Orientation.signs box27919_4_gram104_run0 0 0 3 7 (41371205271068) true = box27919_4_gram104_right := by decide +kernel

private def box27919_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram104_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371))).map Grid.toRows)
private def box27919_4_gram105_run0 : Option (Grid 12) := box27919_4_gram105_run0Rows.map Grid.ofRows
private theorem box27919_4_gram105_run0_eq : (box27919_4_gram104_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371)) = box27919_4_gram105_run0 := by decide +kernel

private theorem box27919_4_gram105_run : box27919_4_gram104_left.bind (run row27919Orientation.signs 11 0x32a5a395a5745273a7913210a1949173217397535371) = box27919_4_gram105_run0 :=
  box27919_4_gram105_run0_eq

def box27919_4_gram105 : Tree 12 := .close 11 0x32a5a395a5745273a7913210a1949173217397535371
private theorem box27919_4_gram105_checked : box27919_4_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram104_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram105_run (by decide +kernel)

private def box27919_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram104_right.bind (run row27919Orientation.signs 22 0xa274a754a793a593a352423142503250a57452732173a7915341504140313250a19452739173975353714371))).map Grid.toRows)
private def box27919_4_gram106_run0 : Option (Grid 12) := box27919_4_gram106_run0Rows.map Grid.ofRows
private theorem box27919_4_gram106_run0_eq : (box27919_4_gram104_right.bind (run row27919Orientation.signs 22 0xa274a754a793a593a352423142503250a57452732173a7915341504140313250a19452739173975353714371)) = box27919_4_gram106_run0 := by decide +kernel

private theorem box27919_4_gram106_run : box27919_4_gram104_right.bind (run row27919Orientation.signs 22 0xa274a754a793a593a352423142503250a57452732173a7915341504140313250a19452739173975353714371) = box27919_4_gram106_run0 :=
  box27919_4_gram106_run0_eq

def box27919_4_gram106 : Tree 12 := .close 22 0xa274a754a793a593a352423142503250a57452732173a7915341504140313250a19452739173975353714371
private theorem box27919_4_gram106_checked : box27919_4_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram104_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram106_run (by decide +kernel)

def box27919_4_gram104 : Tree 12 := .split 23 0x945032509053534150414031437171545471715454717154547197b8b785437571549853b7818571547150717031 3 7 (41371205271068) box27919_4_gram105 box27919_4_gram106
private theorem box27919_4_gram104_checked : box27919_4_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram103_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram104_run box27919_4_gram104_left_eq box27919_4_gram104_right_eq box27919_4_gram105_checked box27919_4_gram106_checked

private def box27919_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram103_right.bind (run row27919Orientation.signs 6 0x715454714375715454715371))).map Grid.toRows)
private def box27919_4_gram107_run0 : Option (Grid 12) := box27919_4_gram107_run0Rows.map Grid.ofRows
private theorem box27919_4_gram107_run0_eq : (box27919_4_gram103_right.bind (run row27919Orientation.signs 6 0x715454714375715454715371)) = box27919_4_gram107_run0 := by decide +kernel

private theorem box27919_4_gram107_run : box27919_4_gram103_right.bind (run row27919Orientation.signs 6 0x715454714375715454715371) = box27919_4_gram107_run0 :=
  box27919_4_gram107_run0_eq

private def box27919_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram107_run0 0 0 3 7 (88303735957384) false).map Grid.toRows)
private def box27919_4_gram107_left : Option (Grid 12) := box27919_4_gram107_leftRows.map Grid.ofRows
private theorem box27919_4_gram107_left_eq : splitChild? row27919Orientation.signs box27919_4_gram107_run0 0 0 3 7 (88303735957384) false = box27919_4_gram107_left := by decide +kernel

private def box27919_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram107_run0 0 0 3 7 (88303735957384) true).map Grid.toRows)
private def box27919_4_gram107_right : Option (Grid 12) := box27919_4_gram107_rightRows.map Grid.ofRows
private theorem box27919_4_gram107_right_eq : splitChild? row27919Orientation.signs box27919_4_gram107_run0 0 0 3 7 (88303735957384) true = box27919_4_gram107_right := by decide +kernel

private def box27919_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram107_left.bind (run row27919Orientation.signs 9 0x987153419783817398539753914353714371))).map Grid.toRows)
private def box27919_4_gram108_run0 : Option (Grid 12) := box27919_4_gram108_run0Rows.map Grid.ofRows
private theorem box27919_4_gram108_run0_eq : (box27919_4_gram107_left.bind (run row27919Orientation.signs 9 0x987153419783817398539753914353714371)) = box27919_4_gram108_run0 := by decide +kernel

private theorem box27919_4_gram108_run : box27919_4_gram107_left.bind (run row27919Orientation.signs 9 0x987153419783817398539753914353714371) = box27919_4_gram108_run0 :=
  box27919_4_gram108_run0_eq

private def box27919_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram108_run0 0 0 3 7 (76570603285805) false).map Grid.toRows)
private def box27919_4_gram108_left : Option (Grid 12) := box27919_4_gram108_leftRows.map Grid.ofRows
private theorem box27919_4_gram108_left_eq : splitChild? row27919Orientation.signs box27919_4_gram108_run0 0 0 3 7 (76570603285805) false = box27919_4_gram108_left := by decide +kernel

private def box27919_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram108_run0 0 0 3 7 (76570603285805) true).map Grid.toRows)
private def box27919_4_gram108_right : Option (Grid 12) := box27919_4_gram108_rightRows.map Grid.ofRows
private theorem box27919_4_gram108_right_eq : splitChild? row27919Orientation.signs box27919_4_gram108_run0 0 0 3 7 (76570603285805) true = box27919_4_gram108_right := by decide +kernel

private def box27919_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram108_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_4_gram109_run0 : Option (Grid 12) := box27919_4_gram109_run0Rows.map Grid.ofRows
private theorem box27919_4_gram109_run0_eq : (box27919_4_gram108_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031)) = box27919_4_gram109_run0 := by decide +kernel

private theorem box27919_4_gram109_run : box27919_4_gram108_left.bind (run row27919Orientation.signs 11 0x32a5a395a574a7913270a19491739753945343717031) = box27919_4_gram109_run0 :=
  box27919_4_gram109_run0_eq

def box27919_4_gram109 : Tree 12 := .close 11 0x32a5a395a574a7913270a19491739753945343717031
private theorem box27919_4_gram109_checked : box27919_4_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram108_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram109_run (by decide +kernel)

private def box27919_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram108_right.bind (run row27919Orientation.signs 15 0x32a5a395a574a79153413270a19497839873917397539453537143717031))).map Grid.toRows)
private def box27919_4_gram110_run0 : Option (Grid 12) := box27919_4_gram110_run0Rows.map Grid.ofRows
private theorem box27919_4_gram110_run0_eq : (box27919_4_gram108_right.bind (run row27919Orientation.signs 15 0x32a5a395a574a79153413270a19497839873917397539453537143717031)) = box27919_4_gram110_run0 := by decide +kernel

private theorem box27919_4_gram110_run : box27919_4_gram108_right.bind (run row27919Orientation.signs 15 0x32a5a395a574a79153413270a19497839873917397539453537143717031) = box27919_4_gram110_run0 :=
  box27919_4_gram110_run0_eq

def box27919_4_gram110 : Tree 12 := .close 15 0x32a5a395a574a79153413270a19497839873917397539453537143717031
private theorem box27919_4_gram110_checked : box27919_4_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram108_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram110_run (by decide +kernel)

def box27919_4_gram108 : Tree 12 := .split 9 0x987153419783817398539753914353714371 3 7 (76570603285805) box27919_4_gram109 box27919_4_gram110
private theorem box27919_4_gram108_checked : box27919_4_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram107_left = true :=
  Tree.checkToFrom_split_eq box27919_4_gram108_run box27919_4_gram108_left_eq box27919_4_gram108_right_eq box27919_4_gram109_checked box27919_4_gram110_checked

private def box27919_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram107_right.bind (run row27919Orientation.signs 17 0x82712180b475b7858571847182714031218082703270817321738073b75343717031))).map Grid.toRows)
private def box27919_4_gram111_run0 : Option (Grid 12) := box27919_4_gram111_run0Rows.map Grid.ofRows
private theorem box27919_4_gram111_run0_eq : (box27919_4_gram107_right.bind (run row27919Orientation.signs 17 0x82712180b475b7858571847182714031218082703270817321738073b75343717031)) = box27919_4_gram111_run0 := by decide +kernel

private theorem box27919_4_gram111_run : box27919_4_gram107_right.bind (run row27919Orientation.signs 17 0x82712180b475b7858571847182714031218082703270817321738073b75343717031) = box27919_4_gram111_run0 :=
  box27919_4_gram111_run0_eq

private def box27919_4_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram111_run0 0 0 3 7 (100036868628963) false).map Grid.toRows)
private def box27919_4_gram111_left : Option (Grid 12) := box27919_4_gram111_leftRows.map Grid.ofRows
private theorem box27919_4_gram111_left_eq : splitChild? row27919Orientation.signs box27919_4_gram111_run0 0 0 3 7 (100036868628963) false = box27919_4_gram111_left := by decide +kernel

private def box27919_4_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_4_gram111_run0 0 0 3 7 (100036868628963) true).map Grid.toRows)
private def box27919_4_gram111_right : Option (Grid 12) := box27919_4_gram111_rightRows.map Grid.ofRows
private theorem box27919_4_gram111_right_eq : splitChild? row27919Orientation.signs box27919_4_gram111_run0 0 0 3 7 (100036868628963) true = box27919_4_gram111_right := by decide +kernel

private def box27919_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram111_left.bind (run row27919Orientation.signs 15 0x208660828271218060b5b084817380735043658260728271507170312180))).map Grid.toRows)
private def box27919_4_gram112_run0 : Option (Grid 12) := box27919_4_gram112_run0Rows.map Grid.ofRows
private theorem box27919_4_gram112_run0_eq : (box27919_4_gram111_left.bind (run row27919Orientation.signs 15 0x208660828271218060b5b084817380735043658260728271507170312180)) = box27919_4_gram112_run0 := by decide +kernel

private theorem box27919_4_gram112_run : box27919_4_gram111_left.bind (run row27919Orientation.signs 15 0x208660828271218060b5b084817380735043658260728271507170312180) = box27919_4_gram112_run0 :=
  box27919_4_gram112_run0_eq

def box27919_4_gram112 : Tree 12 := .close 15 0x208660828271218060b5b084817380735043658260728271507170312180
private theorem box27919_4_gram112_checked : box27919_4_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram111_left = true :=
  Tree.checkToFrom_close_eq box27919_4_gram112_run (by decide +kernel)

private def box27919_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_4_gram111_right.bind (run row27919Orientation.signs 17 0x80628271218060b5b084827381738073504365826072437182713271507170312180))).map Grid.toRows)
private def box27919_4_gram113_run0 : Option (Grid 12) := box27919_4_gram113_run0Rows.map Grid.ofRows
private theorem box27919_4_gram113_run0_eq : (box27919_4_gram111_right.bind (run row27919Orientation.signs 17 0x80628271218060b5b084827381738073504365826072437182713271507170312180)) = box27919_4_gram113_run0 := by decide +kernel

private theorem box27919_4_gram113_run : box27919_4_gram111_right.bind (run row27919Orientation.signs 17 0x80628271218060b5b084827381738073504365826072437182713271507170312180) = box27919_4_gram113_run0 :=
  box27919_4_gram113_run0_eq

def box27919_4_gram113 : Tree 12 := .close 17 0x80628271218060b5b084827381738073504365826072437182713271507170312180
private theorem box27919_4_gram113_checked : box27919_4_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram111_right = true :=
  Tree.checkToFrom_close_eq box27919_4_gram113_run (by decide +kernel)

def box27919_4_gram111 : Tree 12 := .split 17 0x82712180b475b7858571847182714031218082703270817321738073b75343717031 3 7 (100036868628963) box27919_4_gram112 box27919_4_gram113
private theorem box27919_4_gram111_checked : box27919_4_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram107_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram111_run box27919_4_gram111_left_eq box27919_4_gram111_right_eq box27919_4_gram112_checked box27919_4_gram113_checked

def box27919_4_gram107 : Tree 12 := .split 6 0x715454714375715454715371 3 7 (88303735957384) box27919_4_gram108 box27919_4_gram111
private theorem box27919_4_gram107_checked : box27919_4_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram103_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram107_run box27919_4_gram107_left_eq box27919_4_gram107_right_eq box27919_4_gram108_checked box27919_4_gram111_checked

def box27919_4_gram103 : Tree 12 := .split 7 0x7154547171545471854171545471 3 7 (64837470614226) box27919_4_gram104 box27919_4_gram107
theorem box27919_4_gram103_checked : box27919_4_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_4_gram103_run box27919_4_gram103_left_eq box27919_4_gram103_right_eq box27919_4_gram104_checked box27919_4_gram107_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

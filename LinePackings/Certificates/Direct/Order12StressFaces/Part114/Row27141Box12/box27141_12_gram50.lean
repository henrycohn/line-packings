module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box12.Bounds

/-! # Gram checks for row 27141 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27141_12_gram50_run : box27141_12_gram49_left.bind (run row27141Orientation.signs 0 0x0) = box27141_12_gram49_left :=
  run_from_zero row27141Orientation.signs 0 box27141_12_gram49_left

private def box27141_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram49_left 0 0 4 6 (-40220147551615) false).map Grid.toRows)
private def box27141_12_gram50_left : Option (Grid 12) := box27141_12_gram50_leftRows.map Grid.ofRows
private theorem box27141_12_gram50_left_eq : splitChild? row27141Orientation.signs box27141_12_gram49_left 0 0 4 6 (-40220147551615) false = box27141_12_gram50_left := by decide +kernel

private def box27141_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram49_left 0 0 4 6 (-40220147551615) true).map Grid.toRows)
private def box27141_12_gram50_right : Option (Grid 12) := box27141_12_gram50_rightRows.map Grid.ofRows
private theorem box27141_12_gram50_right_eq : splitChild? row27141Orientation.signs box27141_12_gram49_left 0 0 4 6 (-40220147551615) true = box27141_12_gram50_right := by decide +kernel

private def box27141_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram50_left.bind (run row27141Orientation.signs 2 0x84a363a4))).map Grid.toRows)
private def box27141_12_gram51_run0 : Option (Grid 12) := box27141_12_gram51_run0Rows.map Grid.ofRows
private theorem box27141_12_gram51_run0_eq : (box27141_12_gram50_left.bind (run row27141Orientation.signs 2 0x84a363a4)) = box27141_12_gram51_run0 := by decide +kernel

private theorem box27141_12_gram51_run : box27141_12_gram50_left.bind (run row27141Orientation.signs 2 0x84a363a4) = box27141_12_gram51_run0 :=
  box27141_12_gram51_run0_eq

private def box27141_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram51_run0 0 0 1 6 (130742704493633) false).map Grid.toRows)
private def box27141_12_gram51_left : Option (Grid 12) := box27141_12_gram51_leftRows.map Grid.ofRows
private theorem box27141_12_gram51_left_eq : splitChild? row27141Orientation.signs box27141_12_gram51_run0 0 0 1 6 (130742704493633) false = box27141_12_gram51_left := by decide +kernel

private def box27141_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram51_run0 0 0 1 6 (130742704493633) true).map Grid.toRows)
private def box27141_12_gram51_right : Option (Grid 12) := box27141_12_gram51_rightRows.map Grid.ofRows
private theorem box27141_12_gram51_right_eq : splitChild? row27141Orientation.signs box27141_12_gram51_run0 0 0 1 6 (130742704493633) true = box27141_12_gram51_right := by decide +kernel

private def box27141_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram51_left.bind (run row27141Orientation.signs 19 0xb186b165b68486b18641b1658164846386b1b6408640b410b065869484638653506163416041))).map Grid.toRows)
private def box27141_12_gram52_run0 : Option (Grid 12) := box27141_12_gram52_run0Rows.map Grid.ofRows
private theorem box27141_12_gram52_run0_eq : (box27141_12_gram51_left.bind (run row27141Orientation.signs 19 0xb186b165b68486b18641b1658164846386b1b6408640b410b065869484638653506163416041)) = box27141_12_gram52_run0 := by decide +kernel

private theorem box27141_12_gram52_run : box27141_12_gram51_left.bind (run row27141Orientation.signs 19 0xb186b165b68486b18641b1658164846386b1b6408640b410b065869484638653506163416041) = box27141_12_gram52_run0 :=
  box27141_12_gram52_run0_eq

def box27141_12_gram52 : Tree 12 := .close 19 0xb186b165b68486b18641b1658164846386b1b6408640b410b065869484638653506163416041
private theorem box27141_12_gram52_checked : box27141_12_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram52_run (by decide +kernel)

private def box27141_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram51_right.bind (run row27141Orientation.signs 32 0xb1659184846398b186b1b68132508640b16591848064846398b186b1b6818640b1659184846398b186b1b681b165b68186408064846386b152618640213054108694846398b16341504186313250634086b9b165b6915461526150616041))).map Grid.toRows)
private def box27141_12_gram53_run0 : Option (Grid 12) := box27141_12_gram53_run0Rows.map Grid.ofRows
private theorem box27141_12_gram53_run0_eq : (box27141_12_gram51_right.bind (run row27141Orientation.signs 32 0xb1659184846398b186b1b68132508640b16591848064846398b186b1b6818640b1659184846398b186b1b681b165b68186408064846386b152618640213054108694846398b16341504186313250634086b9b165b6915461526150616041)) = box27141_12_gram53_run0 := by decide +kernel

private def box27141_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram53_run0.bind (run row27141Orientation.signs 15 0xb1659184846398b186b1b68132508640b16591848064846398b186b1b681))).map Grid.toRows)
private def box27141_12_gram53_run32 : Option (Grid 12) := box27141_12_gram53_run32Rows.map Grid.ofRows
private theorem box27141_12_gram53_run32_eq : (box27141_12_gram53_run0.bind (run row27141Orientation.signs 15 0xb1659184846398b186b1b68132508640b16591848064846398b186b1b681)) = box27141_12_gram53_run32 := by decide +kernel

private theorem box27141_12_gram53_run : box27141_12_gram51_right.bind (run row27141Orientation.signs 47 0xb1659184846398b186b1b68132508640b16591848064846398b186b1b6818640b1659184846398b186b1b681b165b68186408064846386b152618640213054108694846398b16341504186313250634086b9b165b6915461526150616041) = box27141_12_gram53_run32 :=
  run_from_eq row27141Orientation.signs 32 15 0xb1659184846398b186b1b68132508640b16591848064846398b186b1b6818640b1659184846398b186b1b681b165b68186408064846386b152618640213054108694846398b16341504186313250634086b9b165b6915461526150616041 box27141_12_gram53_run0_eq (box27141_12_gram53_run32_eq)

private def box27141_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram53_run32 0 0 4 6 (-47036140585194) false).map Grid.toRows)
private def box27141_12_gram53_left : Option (Grid 12) := box27141_12_gram53_leftRows.map Grid.ofRows
private theorem box27141_12_gram53_left_eq : splitChild? row27141Orientation.signs box27141_12_gram53_run32 0 0 4 6 (-47036140585194) false = box27141_12_gram53_left := by decide +kernel

private def box27141_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_12_gram53_run32 0 0 4 6 (-47036140585194) true).map Grid.toRows)
private def box27141_12_gram53_right : Option (Grid 12) := box27141_12_gram53_rightRows.map Grid.ofRows
private theorem box27141_12_gram53_right_eq : splitChild? row27141Orientation.signs box27141_12_gram53_run32 0 0 4 6 (-47036140585194) true = box27141_12_gram53_right := by decide +kernel

private def box27141_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram53_left.bind (run row27141Orientation.signs 32 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b4818261526186415341325086402130b498a287b16586949184a86498647364816480648463546376a298b1b6818261534150413250864074a68694918484635463a26398b15461526163412130))).map Grid.toRows)
private def box27141_12_gram54_run0 : Option (Grid 12) := box27141_12_gram54_run0Rows.map Grid.ofRows
private theorem box27141_12_gram54_run0_eq : (box27141_12_gram53_left.bind (run row27141Orientation.signs 32 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b4818261526186415341325086402130b498a287b16586949184a86498647364816480648463546376a298b1b6818261534150413250864074a68694918484635463a26398b15461526163412130)) = box27141_12_gram54_run0 := by decide +kernel

private def box27141_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram54_run0.bind (run row27141Orientation.signs 32 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b481826152618641534132508640))).map Grid.toRows)
private def box27141_12_gram54_run32 : Option (Grid 12) := box27141_12_gram54_run32Rows.map Grid.ofRows
private theorem box27141_12_gram54_run32_eq : (box27141_12_gram54_run0.bind (run row27141Orientation.signs 32 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b481826152618641534132508640)) = box27141_12_gram54_run32 := by decide +kernel

private def box27141_12_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram54_run32.bind (run row27141Orientation.signs 8 0x216552a3a27353413250a38673862186))).map Grid.toRows)
private def box27141_12_gram54_run64 : Option (Grid 12) := box27141_12_gram54_run64Rows.map Grid.ofRows
private theorem box27141_12_gram54_run64_eq : (box27141_12_gram54_run32.bind (run row27141Orientation.signs 8 0x216552a3a27353413250a38673862186)) = box27141_12_gram54_run64 := by decide +kernel

private theorem box27141_12_gram54_run : box27141_12_gram53_left.bind (run row27141Orientation.signs 72 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b4818261526186415341325086402130b498a287b16586949184a86498647364816480648463546376a298b1b6818261534150413250864074a68694918484635463a26398b15461526163412130) = box27141_12_gram54_run64 :=
  run_from_eq row27141Orientation.signs 32 40 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b4818261526186415341325086402130b498a287b16586949184a86498647364816480648463546376a298b1b6818261534150413250864074a68694918484635463a26398b15461526163412130 box27141_12_gram54_run0_eq (run_from_eq row27141Orientation.signs 32 8 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b481826152618641534132508640 box27141_12_gram54_run32_eq (box27141_12_gram54_run64_eq))

def box27141_12_gram54 : Tree 12 := .close 72 0x216552a3a27353413250a38673862186a876869452a3846354635263763298b15341325082a7a2877386b1658694b6849184a86452a384635463a653a253763298b1b4818261526186415341325086402130b498a287b16586949184a86498647364816480648463546376a298b1b6818261534150413250864074a68694918484635463a26398b15461526163412130
private theorem box27141_12_gram54_checked : box27141_12_gram54.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box27141_12_gram54_run (by decide +kernel)

private def box27141_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram53_right.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b265b1652165b684a8648264816452a38463a2635263a653ba41864153413250213086b9a287b465a8649864a3648264a1648164846352634263546186416341))).map Grid.toRows)
private def box27141_12_gram55_run0 : Option (Grid 12) := box27141_12_gram55_run0Rows.map Grid.ofRows
private theorem box27141_12_gram55_run0_eq : (box27141_12_gram53_right.bind (run row27141Orientation.signs 32 0x21b8b2a882a7a287b265b1652165b684a8648264816452a38463a2635263a653ba41864153413250213086b9a287b465a8649864a3648264a1648164846352634263546186416341)) = box27141_12_gram55_run0 := by decide +kernel

private def box27141_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram55_run0.bind (run row27141Orientation.signs 4 0x21b8b2a882a7a287))).map Grid.toRows)
private def box27141_12_gram55_run32 : Option (Grid 12) := box27141_12_gram55_run32Rows.map Grid.ofRows
private theorem box27141_12_gram55_run32_eq : (box27141_12_gram55_run0.bind (run row27141Orientation.signs 4 0x21b8b2a882a7a287)) = box27141_12_gram55_run32 := by decide +kernel

private theorem box27141_12_gram55_run : box27141_12_gram53_right.bind (run row27141Orientation.signs 36 0x21b8b2a882a7a287b265b1652165b684a8648264816452a38463a2635263a653ba41864153413250213086b9a287b465a8649864a3648264a1648164846352634263546186416341) = box27141_12_gram55_run32 :=
  run_from_eq row27141Orientation.signs 32 4 0x21b8b2a882a7a287b265b1652165b684a8648264816452a38463a2635263a653ba41864153413250213086b9a287b465a8649864a3648264a1648164846352634263546186416341 box27141_12_gram55_run0_eq (box27141_12_gram55_run32_eq)

def box27141_12_gram55 : Tree 12 := .close 36 0x21b8b2a882a7a287b265b1652165b684a8648264816452a38463a2635263a653ba41864153413250213086b9a287b465a8649864a3648264a1648164846352634263546186416341
private theorem box27141_12_gram55_checked : box27141_12_gram55.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram55_run (by decide +kernel)

def box27141_12_gram53 : Tree 12 := .split 47 0xb1659184846398b186b1b68132508640b16591848064846398b186b1b6818640b1659184846398b186b1b681b165b68186408064846386b152618640213054108694846398b16341504186313250634086b9b165b6915461526150616041 4 6 (-47036140585194) box27141_12_gram54 box27141_12_gram55
private theorem box27141_12_gram53_checked : box27141_12_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box27141_12_gram53_run box27141_12_gram53_left_eq box27141_12_gram53_right_eq box27141_12_gram54_checked box27141_12_gram55_checked

def box27141_12_gram51 : Tree 12 := .split 2 0x84a363a4 1 6 (130742704493633) box27141_12_gram52 box27141_12_gram53
private theorem box27141_12_gram51_checked : box27141_12_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram51_run box27141_12_gram51_left_eq box27141_12_gram51_right_eq box27141_12_gram52_checked box27141_12_gram53_checked

private def box27141_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_12_gram50_right.bind (run row27141Orientation.signs 26 0xb186b165816486b1b6818641b165b68461848164846386b18640b16586b4806484638631b6406340b4106310b065506163416041))).map Grid.toRows)
private def box27141_12_gram56_run0 : Option (Grid 12) := box27141_12_gram56_run0Rows.map Grid.ofRows
private theorem box27141_12_gram56_run0_eq : (box27141_12_gram50_right.bind (run row27141Orientation.signs 26 0xb186b165816486b1b6818641b165b68461848164846386b18640b16586b4806484638631b6406340b4106310b065506163416041)) = box27141_12_gram56_run0 := by decide +kernel

private theorem box27141_12_gram56_run : box27141_12_gram50_right.bind (run row27141Orientation.signs 26 0xb186b165816486b1b6818641b165b68461848164846386b18640b16586b4806484638631b6406340b4106310b065506163416041) = box27141_12_gram56_run0 :=
  box27141_12_gram56_run0_eq

def box27141_12_gram56 : Tree 12 := .close 26 0xb186b165816486b1b6818641b165b68461848164846386b18640b16586b4806484638631b6406340b4106310b065506163416041
private theorem box27141_12_gram56_checked : box27141_12_gram56.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box27141_12_gram56_run (by decide +kernel)

def box27141_12_gram50 : Tree 12 := .split 0 0x0 4 6 (-40220147551615) box27141_12_gram51 box27141_12_gram56
theorem box27141_12_gram50_checked : box27141_12_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box27141_12_gram50_run box27141_12_gram50_left_eq box27141_12_gram50_right_eq box27141_12_gram51_checked box27141_12_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

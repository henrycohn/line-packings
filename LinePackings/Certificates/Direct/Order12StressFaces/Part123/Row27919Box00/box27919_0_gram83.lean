module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

/-! # Gram checks for row 27919 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram25_right.bind (run row27919Orientation.signs 3 0x854171545471))).map Grid.toRows)
private def box27919_0_gram83_run0 : Option (Grid 12) := box27919_0_gram83_run0Rows.map Grid.ofRows
private theorem box27919_0_gram83_run0_eq : (box27919_0_gram25_right.bind (run row27919Orientation.signs 3 0x854171545471)) = box27919_0_gram83_run0 := by decide +kernel

private theorem box27919_0_gram83_run : box27919_0_gram25_right.bind (run row27919Orientation.signs 3 0x854171545471) = box27919_0_gram83_run0 :=
  box27919_0_gram83_run0_eq

private def box27919_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram83_run0 0 0 3 7 (61246738316794) false).map Grid.toRows)
private def box27919_0_gram83_left : Option (Grid 12) := box27919_0_gram83_leftRows.map Grid.ofRows
private theorem box27919_0_gram83_left_eq : splitChild? row27919Orientation.signs box27919_0_gram83_run0 0 0 3 7 (61246738316794) false = box27919_0_gram83_left := by decide +kernel

private def box27919_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram83_run0 0 0 3 7 (61246738316794) true).map Grid.toRows)
private def box27919_0_gram83_right : Option (Grid 12) := box27919_0_gram83_rightRows.map Grid.ofRows
private theorem box27919_0_gram83_right_eq : splitChild? row27919Orientation.signs box27919_0_gram83_run0 0 0 3 7 (61246738316794) true = box27919_0_gram83_right := by decide +kernel

private def box27919_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram83_left.bind (run row27919Orientation.signs 21 0x945032502130715452739053547153413250715450414031974054714371945043757154547150717031))).map Grid.toRows)
private def box27919_0_gram84_run0 : Option (Grid 12) := box27919_0_gram84_run0Rows.map Grid.ofRows
private theorem box27919_0_gram84_run0_eq : (box27919_0_gram83_left.bind (run row27919Orientation.signs 21 0x945032502130715452739053547153413250715450414031974054714371945043757154547150717031)) = box27919_0_gram84_run0 := by decide +kernel

private theorem box27919_0_gram84_run : box27919_0_gram83_left.bind (run row27919Orientation.signs 21 0x945032502130715452739053547153413250715450414031974054714371945043757154547150717031) = box27919_0_gram84_run0 :=
  box27919_0_gram84_run0_eq

private def box27919_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram84_run0 0 0 3 7 (37428308195352) false).map Grid.toRows)
private def box27919_0_gram84_left : Option (Grid 12) := box27919_0_gram84_leftRows.map Grid.ofRows
private theorem box27919_0_gram84_left_eq : splitChild? row27919Orientation.signs box27919_0_gram84_run0 0 0 3 7 (37428308195352) false = box27919_0_gram84_left := by decide +kernel

private def box27919_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram84_run0 0 0 3 7 (37428308195352) true).map Grid.toRows)
private def box27919_0_gram84_right : Option (Grid 12) := box27919_0_gram84_rightRows.map Grid.ofRows
private theorem box27919_0_gram84_right_eq : splitChild? row27919Orientation.signs box27919_0_gram84_run0 0 0 3 7 (37428308195352) true = box27919_0_gram84_right := by decide +kernel

private def box27919_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram84_left.bind (run row27919Orientation.signs 23 0xa29592a4a574a27452739253a791427153414231945021303210a194527391732173507397539053537143717031))).map Grid.toRows)
private def box27919_0_gram85_run0 : Option (Grid 12) := box27919_0_gram85_run0Rows.map Grid.ofRows
private theorem box27919_0_gram85_run0_eq : (box27919_0_gram84_left.bind (run row27919Orientation.signs 23 0xa29592a4a574a27452739253a791427153414231945021303210a194527391732173507397539053537143717031)) = box27919_0_gram85_run0 := by decide +kernel

private theorem box27919_0_gram85_run : box27919_0_gram84_left.bind (run row27919Orientation.signs 23 0xa29592a4a574a27452739253a791427153414231945021303210a194527391732173507397539053537143717031) = box27919_0_gram85_run0 :=
  box27919_0_gram85_run0_eq

def box27919_0_gram85 : Tree 12 := .close 23 0xa29592a4a574a27452739253a791427153414231945021303210a194527391732173507397539053537143717031
private theorem box27919_0_gram85_checked : box27919_0_gram85.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram84_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram85_run (by decide +kernel)

private def box27919_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram84_right.bind (run row27919Orientation.signs 10 0x32a5a395a574a7915341a1949173975353714371))).map Grid.toRows)
private def box27919_0_gram86_run0 : Option (Grid 12) := box27919_0_gram86_run0Rows.map Grid.ofRows
private theorem box27919_0_gram86_run0_eq : (box27919_0_gram84_right.bind (run row27919Orientation.signs 10 0x32a5a395a574a7915341a1949173975353714371)) = box27919_0_gram86_run0 := by decide +kernel

private theorem box27919_0_gram86_run : box27919_0_gram84_right.bind (run row27919Orientation.signs 10 0x32a5a395a574a7915341a1949173975353714371) = box27919_0_gram86_run0 :=
  box27919_0_gram86_run0_eq

def box27919_0_gram86 : Tree 12 := .close 10 0x32a5a395a574a7915341a1949173975353714371
private theorem box27919_0_gram86_checked : box27919_0_gram86.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram84_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram86_run (by decide +kernel)

def box27919_0_gram84 : Tree 12 := .split 21 0x945032502130715452739053547153413250715450414031974054714371945043757154547150717031 3 7 (37428308195352) box27919_0_gram85 box27919_0_gram86
private theorem box27919_0_gram84_checked : box27919_0_gram84.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram83_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram84_run box27919_0_gram84_left_eq box27919_0_gram84_right_eq box27919_0_gram85_checked box27919_0_gram86_checked

private def box27919_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram83_right.bind (run row27919Orientation.signs 13 0x7154547171549783547170317154547171545471437571545471))).map Grid.toRows)
private def box27919_0_gram87_run0 : Option (Grid 12) := box27919_0_gram87_run0Rows.map Grid.ofRows
private theorem box27919_0_gram87_run0_eq : (box27919_0_gram83_right.bind (run row27919Orientation.signs 13 0x7154547171549783547170317154547171545471437571545471)) = box27919_0_gram87_run0 := by decide +kernel

private theorem box27919_0_gram87_run : box27919_0_gram83_right.bind (run row27919Orientation.signs 13 0x7154547171549783547170317154547171545471437571545471) = box27919_0_gram87_run0 :=
  box27919_0_gram87_run0_eq

private def box27919_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram87_run0 0 0 3 7 (85065168438236) false).map Grid.toRows)
private def box27919_0_gram87_left : Option (Grid 12) := box27919_0_gram87_leftRows.map Grid.ofRows
private theorem box27919_0_gram87_left_eq : splitChild? row27919Orientation.signs box27919_0_gram87_run0 0 0 3 7 (85065168438236) false = box27919_0_gram87_left := by decide +kernel

private def box27919_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram87_run0 0 0 3 7 (85065168438236) true).map Grid.toRows)
private def box27919_0_gram87_right : Option (Grid 12) := box27919_0_gram87_rightRows.map Grid.ofRows
private theorem box27919_0_gram87_right_eq : splitChild? row27919Orientation.signs box27919_0_gram87_run0 0 0 3 7 (85065168438236) true = box27919_0_gram87_right := by decide +kernel

private def box27919_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram87_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a593a352a574a791a19491739753945391535341327043717031))).map Grid.toRows)
private def box27919_0_gram88_run0 : Option (Grid 12) := box27919_0_gram88_run0Rows.map Grid.ofRows
private theorem box27919_0_gram88_run0_eq : (box27919_0_gram87_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a593a352a574a791a19491739753945391535341327043717031)) = box27919_0_gram88_run0 := by decide +kernel

private theorem box27919_0_gram88_run : box27919_0_gram87_left.bind (run row27919Orientation.signs 17 0x32a5a395a574a793a593a352a574a791a19491739753945391535341327043717031) = box27919_0_gram88_run0 :=
  box27919_0_gram88_run0_eq

def box27919_0_gram88 : Tree 12 := .close 17 0x32a5a395a574a793a593a352a574a791a19491739753945391535341327043717031
private theorem box27919_0_gram88_checked : box27919_0_gram88.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram87_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram88_run (by decide +kernel)

private def box27919_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram87_right.bind (run row27919Orientation.signs 28 0x70627681618061406082806260816041618261b5b1756582827164802180b785857182714031218082738173217380736072437170313270))).map Grid.toRows)
private def box27919_0_gram89_run0 : Option (Grid 12) := box27919_0_gram89_run0Rows.map Grid.ofRows
private theorem box27919_0_gram89_run0_eq : (box27919_0_gram87_right.bind (run row27919Orientation.signs 28 0x70627681618061406082806260816041618261b5b1756582827164802180b785857182714031218082738173217380736072437170313270)) = box27919_0_gram89_run0 := by decide +kernel

private theorem box27919_0_gram89_run : box27919_0_gram87_right.bind (run row27919Orientation.signs 28 0x70627681618061406082806260816041618261b5b1756582827164802180b785857182714031218082738173217380736072437170313270) = box27919_0_gram89_run0 :=
  box27919_0_gram89_run0_eq

def box27919_0_gram89 : Tree 12 := .close 28 0x70627681618061406082806260816041618261b5b1756582827164802180b785857182714031218082738173217380736072437170313270
private theorem box27919_0_gram89_checked : box27919_0_gram89.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram87_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram89_run (by decide +kernel)

def box27919_0_gram87 : Tree 12 := .split 13 0x7154547171549783547170317154547171545471437571545471 3 7 (85065168438236) box27919_0_gram88 box27919_0_gram89
private theorem box27919_0_gram87_checked : box27919_0_gram87.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram83_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram87_run box27919_0_gram87_left_eq box27919_0_gram87_right_eq box27919_0_gram88_checked box27919_0_gram89_checked

def box27919_0_gram83 : Tree 12 := .split 3 0x854171545471 3 7 (61246738316794) box27919_0_gram84 box27919_0_gram87
theorem box27919_0_gram83_checked : box27919_0_gram83.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram25_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram83_run box27919_0_gram83_left_eq box27919_0_gram83_right_eq box27919_0_gram84_checked box27919_0_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

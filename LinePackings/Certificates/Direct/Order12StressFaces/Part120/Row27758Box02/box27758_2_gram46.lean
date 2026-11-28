module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box02.Bounds

/-! # Gram checks for row 27758 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_2_gram46_run : box27758_2_gram20_right.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram20_right :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram20_right

private def box27758_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram20_right 0 0 4 6 (-66588335732533) false).map Grid.toRows)
private def box27758_2_gram46_left : Option (Grid 12) := box27758_2_gram46_leftRows.map Grid.ofRows
private theorem box27758_2_gram46_left_eq : splitChild? row27758Orientation.signs box27758_2_gram20_right 0 0 4 6 (-66588335732533) false = box27758_2_gram46_left := by decide +kernel

private def box27758_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram20_right 0 0 4 6 (-66588335732533) true).map Grid.toRows)
private def box27758_2_gram46_right : Option (Grid 12) := box27758_2_gram46_rightRows.map Grid.ofRows
private theorem box27758_2_gram46_right_eq : splitChild? row27758Orientation.signs box27758_2_gram20_right 0 0 4 6 (-66588335732533) true = box27758_2_gram46_right := by decide +kernel

private theorem box27758_2_gram47_run : box27758_2_gram46_left.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram46_left :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram46_left

private def box27758_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram46_left 0 0 1 9 (165228431409660) false).map Grid.toRows)
private def box27758_2_gram47_left : Option (Grid 12) := box27758_2_gram47_leftRows.map Grid.ofRows
private theorem box27758_2_gram47_left_eq : splitChild? row27758Orientation.signs box27758_2_gram46_left 0 0 1 9 (165228431409660) false = box27758_2_gram47_left := by decide +kernel

private def box27758_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram46_left 0 0 1 9 (165228431409660) true).map Grid.toRows)
private def box27758_2_gram47_right : Option (Grid 12) := box27758_2_gram47_rightRows.map Grid.ofRows
private theorem box27758_2_gram47_right_eq : splitChild? row27758Orientation.signs box27758_2_gram46_left 0 0 1 9 (165228431409660) true = box27758_2_gram47_right := by decide +kernel

private def box27758_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram47_left.bind (run row27758Orientation.signs 2 0x43818193))).map Grid.toRows)
private def box27758_2_gram48_run0 : Option (Grid 12) := box27758_2_gram48_run0Rows.map Grid.ofRows
private theorem box27758_2_gram48_run0_eq : (box27758_2_gram47_left.bind (run row27758Orientation.signs 2 0x43818193)) = box27758_2_gram48_run0 := by decide +kernel

private theorem box27758_2_gram48_run : box27758_2_gram47_left.bind (run row27758Orientation.signs 2 0x43818193) = box27758_2_gram48_run0 :=
  box27758_2_gram48_run0_eq

private def box27758_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram48_run0 0 0 4 6 (-89639644920330) false).map Grid.toRows)
private def box27758_2_gram48_left : Option (Grid 12) := box27758_2_gram48_leftRows.map Grid.ofRows
private theorem box27758_2_gram48_left_eq : splitChild? row27758Orientation.signs box27758_2_gram48_run0 0 0 4 6 (-89639644920330) false = box27758_2_gram48_left := by decide +kernel

private def box27758_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram48_run0 0 0 4 6 (-89639644920330) true).map Grid.toRows)
private def box27758_2_gram48_right : Option (Grid 12) := box27758_2_gram48_rightRows.map Grid.ofRows
private theorem box27758_2_gram48_right_eq : splitChild? row27758Orientation.signs box27758_2_gram48_run0 0 0 4 6 (-89639644920330) true = box27758_2_gram48_right := by decide +kernel

private theorem box27758_2_gram49_run : box27758_2_gram48_left.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram48_left :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram48_left

private def box27758_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram48_left 0 0 1 9 (145394551684834) false).map Grid.toRows)
private def box27758_2_gram49_left : Option (Grid 12) := box27758_2_gram49_leftRows.map Grid.ofRows
private theorem box27758_2_gram49_left_eq : splitChild? row27758Orientation.signs box27758_2_gram48_left 0 0 1 9 (145394551684834) false = box27758_2_gram49_left := by decide +kernel

private def box27758_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram48_left 0 0 1 9 (145394551684834) true).map Grid.toRows)
private def box27758_2_gram49_right : Option (Grid 12) := box27758_2_gram49_rightRows.map Grid.ofRows
private theorem box27758_2_gram49_right_eq : splitChild? row27758Orientation.signs box27758_2_gram48_left 0 0 1 9 (145394551684834) true = box27758_2_gram49_right := by decide +kernel

private def box27758_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram49_left.bind (run row27758Orientation.signs 27 0x7620b5847054706285418490759497644031762121608230762060948043438170818741803140316194819343918091509195419031))).map Grid.toRows)
private def box27758_2_gram50_run0 : Option (Grid 12) := box27758_2_gram50_run0Rows.map Grid.ofRows
private theorem box27758_2_gram50_run0_eq : (box27758_2_gram49_left.bind (run row27758Orientation.signs 27 0x7620b5847054706285418490759497644031762121608230762060948043438170818741803140316194819343918091509195419031)) = box27758_2_gram50_run0 := by decide +kernel

private theorem box27758_2_gram50_run : box27758_2_gram49_left.bind (run row27758Orientation.signs 27 0x7620b5847054706285418490759497644031762121608230762060948043438170818741803140316194819343918091509195419031) = box27758_2_gram50_run0 :=
  box27758_2_gram50_run0_eq

private def box27758_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram50_run0 0 0 4 6 (-101165299514228) false).map Grid.toRows)
private def box27758_2_gram50_left : Option (Grid 12) := box27758_2_gram50_leftRows.map Grid.ofRows
private theorem box27758_2_gram50_left_eq : splitChild? row27758Orientation.signs box27758_2_gram50_run0 0 0 4 6 (-101165299514228) false = box27758_2_gram50_left := by decide +kernel

private def box27758_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram50_run0 0 0 4 6 (-101165299514228) true).map Grid.toRows)
private def box27758_2_gram50_right : Option (Grid 12) := box27758_2_gram50_rightRows.map Grid.ofRows
private theorem box27758_2_gram50_right_eq : splitChild? row27758Orientation.signs box27758_2_gram50_run0 0 0 4 6 (-101165299514228) true = box27758_2_gram50_right := by decide +kernel

private def box27758_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram50_left.bind (run row27758Orientation.signs 20 0x61a565746174a1828271a26182617621216086407540a16565947194619460946574607270627641))).map Grid.toRows)
private def box27758_2_gram51_run0 : Option (Grid 12) := box27758_2_gram51_run0Rows.map Grid.ofRows
private theorem box27758_2_gram51_run0_eq : (box27758_2_gram50_left.bind (run row27758Orientation.signs 20 0x61a565746174a1828271a26182617621216086407540a16565947194619460946574607270627641)) = box27758_2_gram51_run0 := by decide +kernel

private theorem box27758_2_gram51_run : box27758_2_gram50_left.bind (run row27758Orientation.signs 20 0x61a565746174a1828271a26182617621216086407540a16565947194619460946574607270627641) = box27758_2_gram51_run0 :=
  box27758_2_gram51_run0_eq

def box27758_2_gram51 : Tree 12 := .close 20 0x61a565746174a1828271a26182617621216086407540a16565947194619460946574607270627641
private theorem box27758_2_gram51_checked : box27758_2_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram51_run (by decide +kernel)

private def box27758_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram50_right.bind (run row27758Orientation.signs 20 0x84934381845185baa861a8418695a1656574a46176212160a1657594659471946194609465749764))).map Grid.toRows)
private def box27758_2_gram52_run0 : Option (Grid 12) := box27758_2_gram52_run0Rows.map Grid.ofRows
private theorem box27758_2_gram52_run0_eq : (box27758_2_gram50_right.bind (run row27758Orientation.signs 20 0x84934381845185baa861a8418695a1656574a46176212160a1657594659471946194609465749764)) = box27758_2_gram52_run0 := by decide +kernel

private theorem box27758_2_gram52_run : box27758_2_gram50_right.bind (run row27758Orientation.signs 20 0x84934381845185baa861a8418695a1656574a46176212160a1657594659471946194609465749764) = box27758_2_gram52_run0 :=
  box27758_2_gram52_run0_eq

def box27758_2_gram52 : Tree 12 := .close 20 0x84934381845185baa861a8418695a1656574a46176212160a1657594659471946194609465749764
private theorem box27758_2_gram52_checked : box27758_2_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram52_run (by decide +kernel)

def box27758_2_gram50 : Tree 12 := .split 27 0x7620b5847054706285418490759497644031762121608230762060948043438170818741803140316194819343918091509195419031 4 6 (-101165299514228) box27758_2_gram51 box27758_2_gram52
private theorem box27758_2_gram50_checked : box27758_2_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram49_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram50_run box27758_2_gram50_left_eq box27758_2_gram50_right_eq box27758_2_gram51_checked box27758_2_gram52_checked

private def box27758_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram49_right.bind (run row27758Orientation.signs 32 0xb176b6a5b1956574b154b593b193758187217621b980b480218085bab398a895b09575949764b593b183b0838261854176218490b98021608640b3986094b98440818490b48082307620b083b07270814081874153418031619460948493819343918091509195419031))).map Grid.toRows)
private def box27758_2_gram53_run0 : Option (Grid 12) := box27758_2_gram53_run0Rows.map Grid.ofRows
private theorem box27758_2_gram53_run0_eq : (box27758_2_gram49_right.bind (run row27758Orientation.signs 32 0xb176b6a5b1956574b154b593b193758187217621b980b480218085bab398a895b09575949764b593b183b0838261854176218490b98021608640b3986094b98440818490b48082307620b083b07270814081874153418031619460948493819343918091509195419031)) = box27758_2_gram53_run0 := by decide +kernel

private def box27758_2_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram53_run0.bind (run row27758Orientation.signs 21 0xb176b6a5b1956574b154b593b193758187217621b980b480218085bab398a895b09575949764b593b183))).map Grid.toRows)
private def box27758_2_gram53_run32 : Option (Grid 12) := box27758_2_gram53_run32Rows.map Grid.ofRows
private theorem box27758_2_gram53_run32_eq : (box27758_2_gram53_run0.bind (run row27758Orientation.signs 21 0xb176b6a5b1956574b154b593b193758187217621b980b480218085bab398a895b09575949764b593b183)) = box27758_2_gram53_run32 := by decide +kernel

private theorem box27758_2_gram53_run : box27758_2_gram49_right.bind (run row27758Orientation.signs 53 0xb176b6a5b1956574b154b593b193758187217621b980b480218085bab398a895b09575949764b593b183b0838261854176218490b98021608640b3986094b98440818490b48082307620b083b07270814081874153418031619460948493819343918091509195419031) = box27758_2_gram53_run32 :=
  run_from_eq row27758Orientation.signs 32 21 0xb176b6a5b1956574b154b593b193758187217621b980b480218085bab398a895b09575949764b593b183b0838261854176218490b98021608640b3986094b98440818490b48082307620b083b07270814081874153418031619460948493819343918091509195419031 box27758_2_gram53_run0_eq (box27758_2_gram53_run32_eq)

def box27758_2_gram53 : Tree 12 := .close 53 0xb176b6a5b1956574b154b593b193758187217621b980b480218085bab398a895b09575949764b593b183b0838261854176218490b98021608640b3986094b98440818490b48082307620b083b07270814081874153418031619460948493819343918091509195419031
private theorem box27758_2_gram53_checked : box27758_2_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram53_run (by decide +kernel)

def box27758_2_gram49 : Tree 12 := .split 0 0x0 1 9 (145394551684834) box27758_2_gram50 box27758_2_gram53
private theorem box27758_2_gram49_checked : box27758_2_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram49_run box27758_2_gram49_left_eq box27758_2_gram49_right_eq box27758_2_gram50_checked box27758_2_gram53_checked

private theorem box27758_2_gram54_run : box27758_2_gram48_right.bind (run row27758Orientation.signs 0 0x0) = box27758_2_gram48_right :=
  run_from_zero row27758Orientation.signs 0 box27758_2_gram48_right

private def box27758_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram48_right 0 0 1 9 (145394551684834) false).map Grid.toRows)
private def box27758_2_gram54_left : Option (Grid 12) := box27758_2_gram54_leftRows.map Grid.ofRows
private theorem box27758_2_gram54_left_eq : splitChild? row27758Orientation.signs box27758_2_gram48_right 0 0 1 9 (145394551684834) false = box27758_2_gram54_left := by decide +kernel

private def box27758_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram48_right 0 0 1 9 (145394551684834) true).map Grid.toRows)
private def box27758_2_gram54_right : Option (Grid 12) := box27758_2_gram54_rightRows.map Grid.ofRows
private theorem box27758_2_gram54_right_eq : splitChild? row27758Orientation.signs box27758_2_gram48_right 0 0 1 9 (145394551684834) true = box27758_2_gram54_right := by decide +kernel

private def box27758_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram54_left.bind (run row27758Orientation.signs 18 0xb58485418490534140318230804343817081874180316194819343918091509195419031))).map Grid.toRows)
private def box27758_2_gram55_run0 : Option (Grid 12) := box27758_2_gram55_run0Rows.map Grid.ofRows
private theorem box27758_2_gram55_run0_eq : (box27758_2_gram54_left.bind (run row27758Orientation.signs 18 0xb58485418490534140318230804343817081874180316194819343918091509195419031)) = box27758_2_gram55_run0 := by decide +kernel

private theorem box27758_2_gram55_run : box27758_2_gram54_left.bind (run row27758Orientation.signs 18 0xb58485418490534140318230804343817081874180316194819343918091509195419031) = box27758_2_gram55_run0 :=
  box27758_2_gram55_run0_eq

private def box27758_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram55_run0 0 0 4 6 (-78113990326432) false).map Grid.toRows)
private def box27758_2_gram55_left : Option (Grid 12) := box27758_2_gram55_leftRows.map Grid.ofRows
private theorem box27758_2_gram55_left_eq : splitChild? row27758Orientation.signs box27758_2_gram55_run0 0 0 4 6 (-78113990326432) false = box27758_2_gram55_left := by decide +kernel

private def box27758_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram55_run0 0 0 4 6 (-78113990326432) true).map Grid.toRows)
private def box27758_2_gram55_right : Option (Grid 12) := box27758_2_gram55_rightRows.map Grid.ofRows
private theorem box27758_2_gram55_right_eq : splitChild? row27758Orientation.signs box27758_2_gram55_run0 0 0 4 6 (-78113990326432) true = box27758_2_gram55_right := by decide +kernel

private def box27758_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram55_left.bind (run row27758Orientation.signs 21 0x84934381845185baa861a821a16565748271a261a1657584876482618641654176212160762061946094))).map Grid.toRows)
private def box27758_2_gram56_run0 : Option (Grid 12) := box27758_2_gram56_run0Rows.map Grid.ofRows
private theorem box27758_2_gram56_run0_eq : (box27758_2_gram55_left.bind (run row27758Orientation.signs 21 0x84934381845185baa861a821a16565748271a261a1657584876482618641654176212160762061946094)) = box27758_2_gram56_run0 := by decide +kernel

private theorem box27758_2_gram56_run : box27758_2_gram55_left.bind (run row27758Orientation.signs 21 0x84934381845185baa861a821a16565748271a261a1657584876482618641654176212160762061946094) = box27758_2_gram56_run0 :=
  box27758_2_gram56_run0_eq

def box27758_2_gram56 : Tree 12 := .close 21 0x84934381845185baa861a821a16565748271a261a1657584876482618641654176212160762061946094
private theorem box27758_2_gram56_checked : box27758_2_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram55_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram56_run (by decide +kernel)

private def box27758_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram55_right.bind (run row27758Orientation.signs 25 0xa463a481a4518451a34185baa398a986a184a841a950a450a461a061a16561846593a0628641654163946194609461848641))).map Grid.toRows)
private def box27758_2_gram57_run0 : Option (Grid 12) := box27758_2_gram57_run0Rows.map Grid.ofRows
private theorem box27758_2_gram57_run0_eq : (box27758_2_gram55_right.bind (run row27758Orientation.signs 25 0xa463a481a4518451a34185baa398a986a184a841a950a450a461a061a16561846593a0628641654163946194609461848641)) = box27758_2_gram57_run0 := by decide +kernel

private theorem box27758_2_gram57_run : box27758_2_gram55_right.bind (run row27758Orientation.signs 25 0xa463a481a4518451a34185baa398a986a184a841a950a450a461a061a16561846593a0628641654163946194609461848641) = box27758_2_gram57_run0 :=
  box27758_2_gram57_run0_eq

def box27758_2_gram57 : Tree 12 := .close 25 0xa463a481a4518451a34185baa398a986a184a841a950a450a461a061a16561846593a0628641654163946194609461848641
private theorem box27758_2_gram57_checked : box27758_2_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram57_run (by decide +kernel)

def box27758_2_gram55 : Tree 12 := .split 18 0xb58485418490534140318230804343817081874180316194819343918091509195419031 4 6 (-78113990326432) box27758_2_gram56 box27758_2_gram57
private theorem box27758_2_gram55_checked : box27758_2_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram55_run box27758_2_gram55_left_eq box27758_2_gram55_right_eq box27758_2_gram56_checked box27758_2_gram57_checked

private def box27758_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram54_right.bind (run row27758Orientation.signs 32 0x85bab584a871a761a841854176218490b48021607620a1656094618460846593b0836543b07270814081874153418031a49563946194849381934391809195419031))).map Grid.toRows)
private def box27758_2_gram58_run0 : Option (Grid 12) := box27758_2_gram58_run0Rows.map Grid.ofRows
private theorem box27758_2_gram58_run0_eq : (box27758_2_gram54_right.bind (run row27758Orientation.signs 32 0x85bab584a871a761a841854176218490b48021607620a1656094618460846593b0836543b07270814081874153418031a49563946194849381934391809195419031)) = box27758_2_gram58_run0 := by decide +kernel

private def box27758_2_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram58_run0.bind (run row27758Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box27758_2_gram58_run32 : Option (Grid 12) := box27758_2_gram58_run32Rows.map Grid.ofRows
private theorem box27758_2_gram58_run32_eq : (box27758_2_gram58_run0.bind (run row27758Orientation.signs 1 0x85ba)) = box27758_2_gram58_run32 := by decide +kernel

private theorem box27758_2_gram58_run : box27758_2_gram54_right.bind (run row27758Orientation.signs 33 0x85bab584a871a761a841854176218490b48021607620a1656094618460846593b0836543b07270814081874153418031a49563946194849381934391809195419031) = box27758_2_gram58_run32 :=
  run_from_eq row27758Orientation.signs 32 1 0x85bab584a871a761a841854176218490b48021607620a1656094618460846593b0836543b07270814081874153418031a49563946194849381934391809195419031 box27758_2_gram58_run0_eq (box27758_2_gram58_run32_eq)

def box27758_2_gram58 : Tree 12 := .close 33 0x85bab584a871a761a841854176218490b48021607620a1656094618460846593b0836543b07270814081874153418031a49563946194849381934391809195419031
private theorem box27758_2_gram58_checked : box27758_2_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram58_run (by decide +kernel)

def box27758_2_gram54 : Tree 12 := .split 0 0x0 1 9 (145394551684834) box27758_2_gram55 box27758_2_gram58
private theorem box27758_2_gram54_checked : box27758_2_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram48_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram54_run box27758_2_gram54_left_eq box27758_2_gram54_right_eq box27758_2_gram55_checked box27758_2_gram58_checked

def box27758_2_gram48 : Tree 12 := .split 2 0x43818193 4 6 (-89639644920330) box27758_2_gram49 box27758_2_gram54
private theorem box27758_2_gram48_checked : box27758_2_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram47_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram48_run box27758_2_gram48_left_eq box27758_2_gram48_right_eq box27758_2_gram49_checked box27758_2_gram54_checked

private def box27758_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram47_right.bind (run row27758Orientation.signs 13 0xb072704184904081849082308031619481934391809195419031))).map Grid.toRows)
private def box27758_2_gram59_run0 : Option (Grid 12) := box27758_2_gram59_run0Rows.map Grid.ofRows
private theorem box27758_2_gram59_run0_eq : (box27758_2_gram47_right.bind (run row27758Orientation.signs 13 0xb072704184904081849082308031619481934391809195419031)) = box27758_2_gram59_run0 := by decide +kernel

private theorem box27758_2_gram59_run : box27758_2_gram47_right.bind (run row27758Orientation.signs 13 0xb072704184904081849082308031619481934391809195419031) = box27758_2_gram59_run0 :=
  box27758_2_gram59_run0_eq

private def box27758_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram59_run0 0 0 4 6 (-89639644920330) false).map Grid.toRows)
private def box27758_2_gram59_left : Option (Grid 12) := box27758_2_gram59_leftRows.map Grid.ofRows
private theorem box27758_2_gram59_left_eq : splitChild? row27758Orientation.signs box27758_2_gram59_run0 0 0 4 6 (-89639644920330) false = box27758_2_gram59_left := by decide +kernel

private def box27758_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram59_run0 0 0 4 6 (-89639644920330) true).map Grid.toRows)
private def box27758_2_gram59_right : Option (Grid 12) := box27758_2_gram59_rightRows.map Grid.ofRows
private theorem box27758_2_gram59_right_eq : splitChild? row27758Orientation.signs box27758_2_gram59_run0 0 0 4 6 (-89639644920330) true = box27758_2_gram59_right := by decide +kernel

private def box27758_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram59_left.bind (run row27758Orientation.signs 4 0xb083b3986194b984))).map Grid.toRows)
private def box27758_2_gram60_run0 : Option (Grid 12) := box27758_2_gram60_run0Rows.map Grid.ofRows
private theorem box27758_2_gram60_run0_eq : (box27758_2_gram59_left.bind (run row27758Orientation.signs 4 0xb083b3986194b984)) = box27758_2_gram60_run0 := by decide +kernel

private theorem box27758_2_gram60_run : box27758_2_gram59_left.bind (run row27758Orientation.signs 4 0xb083b3986194b984) = box27758_2_gram60_run0 :=
  box27758_2_gram60_run0_eq

private def box27758_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram60_run0 0 0 1 9 (185062311134486) false).map Grid.toRows)
private def box27758_2_gram60_left : Option (Grid 12) := box27758_2_gram60_leftRows.map Grid.ofRows
private theorem box27758_2_gram60_left_eq : splitChild? row27758Orientation.signs box27758_2_gram60_run0 0 0 1 9 (185062311134486) false = box27758_2_gram60_left := by decide +kernel

private def box27758_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram60_run0 0 0 1 9 (185062311134486) true).map Grid.toRows)
private def box27758_2_gram60_right : Option (Grid 12) := box27758_2_gram60_rightRows.map Grid.ofRows
private theorem box27758_2_gram60_right_eq : splitChild? row27758Orientation.signs box27758_2_gram60_run0 0 0 1 9 (185062311134486) true = box27758_2_gram60_right := by decide +kernel

private def box27758_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram60_left.bind (run row27758Orientation.signs 32 0xb182b172b281b271827182612180b1a5a165b184b274b593659365434381826153418490b980b4804260864021303210a186a8956094b9846184b083b0724381428170814081326187418641854180318490b4802160609461848193809395419031))).map Grid.toRows)
private def box27758_2_gram61_run0 : Option (Grid 12) := box27758_2_gram61_run0Rows.map Grid.ofRows
private theorem box27758_2_gram61_run0_eq : (box27758_2_gram60_left.bind (run row27758Orientation.signs 32 0xb182b172b281b271827182612180b1a5a165b184b274b593659365434381826153418490b980b4804260864021303210a186a8956094b9846184b083b0724381428170814081326187418641854180318490b4802160609461848193809395419031)) = box27758_2_gram61_run0 := by decide +kernel

private def box27758_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram61_run0.bind (run row27758Orientation.signs 17 0xb182b172b281b271827182612180b1a5a165b184b274b59365936543438182615341))).map Grid.toRows)
private def box27758_2_gram61_run32 : Option (Grid 12) := box27758_2_gram61_run32Rows.map Grid.ofRows
private theorem box27758_2_gram61_run32_eq : (box27758_2_gram61_run0.bind (run row27758Orientation.signs 17 0xb182b172b281b271827182612180b1a5a165b184b274b59365936543438182615341)) = box27758_2_gram61_run32 := by decide +kernel

private theorem box27758_2_gram61_run : box27758_2_gram60_left.bind (run row27758Orientation.signs 49 0xb182b172b281b271827182612180b1a5a165b184b274b593659365434381826153418490b980b4804260864021303210a186a8956094b9846184b083b0724381428170814081326187418641854180318490b4802160609461848193809395419031) = box27758_2_gram61_run32 :=
  run_from_eq row27758Orientation.signs 32 17 0xb182b172b281b271827182612180b1a5a165b184b274b593659365434381826153418490b980b4804260864021303210a186a8956094b9846184b083b0724381428170814081326187418641854180318490b4802160609461848193809395419031 box27758_2_gram61_run0_eq (box27758_2_gram61_run32_eq)

def box27758_2_gram61 : Tree 12 := .close 49 0xb182b172b281b271827182612180b1a5a165b184b274b593659365434381826153418490b980b4804260864021303210a186a8956094b9846184b083b0724381428170814081326187418641854180318490b4802160609461848193809395419031
private theorem box27758_2_gram61_checked : box27758_2_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram61_run (by decide +kernel)

private def box27758_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram60_right.bind (run row27758Orientation.signs 22 0x805150315398509885a650846593a8418541534186404396a465a16565946194609461848093439195419031))).map Grid.toRows)
private def box27758_2_gram62_run0 : Option (Grid 12) := box27758_2_gram62_run0Rows.map Grid.ofRows
private theorem box27758_2_gram62_run0_eq : (box27758_2_gram60_right.bind (run row27758Orientation.signs 22 0x805150315398509885a650846593a8418541534186404396a465a16565946194609461848093439195419031)) = box27758_2_gram62_run0 := by decide +kernel

private theorem box27758_2_gram62_run : box27758_2_gram60_right.bind (run row27758Orientation.signs 22 0x805150315398509885a650846593a8418541534186404396a465a16565946194609461848093439195419031) = box27758_2_gram62_run0 :=
  box27758_2_gram62_run0_eq

def box27758_2_gram62 : Tree 12 := .close 22 0x805150315398509885a650846593a8418541534186404396a465a16565946194609461848093439195419031
private theorem box27758_2_gram62_checked : box27758_2_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram62_run (by decide +kernel)

def box27758_2_gram60 : Tree 12 := .split 4 0xb083b3986194b984 1 9 (185062311134486) box27758_2_gram61 box27758_2_gram62
private theorem box27758_2_gram60_checked : box27758_2_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram59_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram60_run box27758_2_gram60_left_eq box27758_2_gram60_right_eq box27758_2_gram61_checked box27758_2_gram62_checked

private def box27758_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram59_right.bind (run row27758Orientation.signs 17 0x61a5a182a26182612180a16565938261654153412160864043966194609461846084))).map Grid.toRows)
private def box27758_2_gram63_run0 : Option (Grid 12) := box27758_2_gram63_run0Rows.map Grid.ofRows
private theorem box27758_2_gram63_run0_eq : (box27758_2_gram59_right.bind (run row27758Orientation.signs 17 0x61a5a182a26182612180a16565938261654153412160864043966194609461846084)) = box27758_2_gram63_run0 := by decide +kernel

private theorem box27758_2_gram63_run : box27758_2_gram59_right.bind (run row27758Orientation.signs 17 0x61a5a182a26182612180a16565938261654153412160864043966194609461846084) = box27758_2_gram63_run0 :=
  box27758_2_gram63_run0_eq

def box27758_2_gram63 : Tree 12 := .close 17 0x61a5a182a26182612180a16565938261654153412160864043966194609461846084
private theorem box27758_2_gram63_checked : box27758_2_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram59_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram63_run (by decide +kernel)

def box27758_2_gram59 : Tree 12 := .split 13 0xb072704184904081849082308031619481934391809195419031 4 6 (-89639644920330) box27758_2_gram60 box27758_2_gram63
private theorem box27758_2_gram59_checked : box27758_2_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram47_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram59_run box27758_2_gram59_left_eq box27758_2_gram59_right_eq box27758_2_gram60_checked box27758_2_gram63_checked

def box27758_2_gram47 : Tree 12 := .split 0 0x0 1 9 (165228431409660) box27758_2_gram48 box27758_2_gram59
private theorem box27758_2_gram47_checked : box27758_2_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram46_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram47_run box27758_2_gram47_left_eq box27758_2_gram47_right_eq box27758_2_gram48_checked box27758_2_gram59_checked

private def box27758_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram46_right.bind (run row27758Orientation.signs 1 0x4396))).map Grid.toRows)
private def box27758_2_gram64_run0 : Option (Grid 12) := box27758_2_gram64_run0Rows.map Grid.ofRows
private theorem box27758_2_gram64_run0_eq : (box27758_2_gram46_right.bind (run row27758Orientation.signs 1 0x4396)) = box27758_2_gram64_run0 := by decide +kernel

private theorem box27758_2_gram64_run : box27758_2_gram46_right.bind (run row27758Orientation.signs 1 0x4396) = box27758_2_gram64_run0 :=
  box27758_2_gram64_run0_eq

private def box27758_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram64_run0 0 0 1 9 (164870048447209) false).map Grid.toRows)
private def box27758_2_gram64_left : Option (Grid 12) := box27758_2_gram64_leftRows.map Grid.ofRows
private theorem box27758_2_gram64_left_eq : splitChild? row27758Orientation.signs box27758_2_gram64_run0 0 0 1 9 (164870048447209) false = box27758_2_gram64_left := by decide +kernel

private def box27758_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram64_run0 0 0 1 9 (164870048447209) true).map Grid.toRows)
private def box27758_2_gram64_right : Option (Grid 12) := box27758_2_gram64_rightRows.map Grid.ofRows
private theorem box27758_2_gram64_right_eq : splitChild? row27758Orientation.signs box27758_2_gram64_run0 0 0 1 9 (164870048447209) true = box27758_2_gram64_right := by decide +kernel

private def box27758_2_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram64_left.bind (run row27758Orientation.signs 2 0x81934391))).map Grid.toRows)
private def box27758_2_gram65_run0 : Option (Grid 12) := box27758_2_gram65_run0Rows.map Grid.ofRows
private theorem box27758_2_gram65_run0_eq : (box27758_2_gram64_left.bind (run row27758Orientation.signs 2 0x81934391)) = box27758_2_gram65_run0 := by decide +kernel

private theorem box27758_2_gram65_run : box27758_2_gram64_left.bind (run row27758Orientation.signs 2 0x81934391) = box27758_2_gram65_run0 :=
  box27758_2_gram65_run0_eq

private def box27758_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram65_run0 0 0 4 6 (-43537026544737) false).map Grid.toRows)
private def box27758_2_gram65_left : Option (Grid 12) := box27758_2_gram65_leftRows.map Grid.ofRows
private theorem box27758_2_gram65_left_eq : splitChild? row27758Orientation.signs box27758_2_gram65_run0 0 0 4 6 (-43537026544737) false = box27758_2_gram65_left := by decide +kernel

private def box27758_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram65_run0 0 0 4 6 (-43537026544737) true).map Grid.toRows)
private def box27758_2_gram65_right : Option (Grid 12) := box27758_2_gram65_rightRows.map Grid.ofRows
private theorem box27758_2_gram65_right_eq : splitChild? row27758Orientation.signs box27758_2_gram65_run0 0 0 4 6 (-43537026544737) true = box27758_2_gram65_right := by decide +kernel

private def box27758_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram65_left.bind (run row27758Orientation.signs 14 0xa2615261a16565416394609461849264659384935341403143966194))).map Grid.toRows)
private def box27758_2_gram66_run0 : Option (Grid 12) := box27758_2_gram66_run0Rows.map Grid.ofRows
private theorem box27758_2_gram66_run0_eq : (box27758_2_gram65_left.bind (run row27758Orientation.signs 14 0xa2615261a16565416394609461849264659384935341403143966194)) = box27758_2_gram66_run0 := by decide +kernel

private theorem box27758_2_gram66_run : box27758_2_gram65_left.bind (run row27758Orientation.signs 14 0xa2615261a16565416394609461849264659384935341403143966194) = box27758_2_gram66_run0 :=
  box27758_2_gram66_run0_eq

private def box27758_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram66_run0 0 0 1 9 (145215360203609) false).map Grid.toRows)
private def box27758_2_gram66_left : Option (Grid 12) := box27758_2_gram66_leftRows.map Grid.ofRows
private theorem box27758_2_gram66_left_eq : splitChild? row27758Orientation.signs box27758_2_gram66_run0 0 0 1 9 (145215360203609) false = box27758_2_gram66_left := by decide +kernel

private def box27758_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_2_gram66_run0 0 0 1 9 (145215360203609) true).map Grid.toRows)
private def box27758_2_gram66_right : Option (Grid 12) := box27758_2_gram66_rightRows.map Grid.ofRows
private theorem box27758_2_gram66_right_eq : splitChild? row27758Orientation.signs box27758_2_gram66_run0 0 0 1 9 (145215360203609) true = box27758_2_gram66_right := by decide +kernel

private def box27758_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram66_left.bind (run row27758Orientation.signs 31 0x85a686a5a861a8212180a1658264659365434281a261826153418031216043968296a1658694639461848593849381939253864365438043604343919541))).map Grid.toRows)
private def box27758_2_gram67_run0 : Option (Grid 12) := box27758_2_gram67_run0Rows.map Grid.ofRows
private theorem box27758_2_gram67_run0_eq : (box27758_2_gram66_left.bind (run row27758Orientation.signs 31 0x85a686a5a861a8212180a1658264659365434281a261826153418031216043968296a1658694639461848593849381939253864365438043604343919541)) = box27758_2_gram67_run0 := by decide +kernel

private theorem box27758_2_gram67_run : box27758_2_gram66_left.bind (run row27758Orientation.signs 31 0x85a686a5a861a8212180a1658264659365434281a261826153418031216043968296a1658694639461848593849381939253864365438043604343919541) = box27758_2_gram67_run0 :=
  box27758_2_gram67_run0_eq

def box27758_2_gram67 : Tree 12 := .close 31 0x85a686a5a861a8212180a1658264659365434281a261826153418031216043968296a1658694639461848593849381939253864365438043604343919541
private theorem box27758_2_gram67_checked : box27758_2_gram67.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram66_left = true :=
  Tree.checkToFrom_close_eq box27758_2_gram67_run (by decide +kernel)

private def box27758_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram66_right.bind (run row27758Orientation.signs 21 0xa8618641a82121608296a165869461946094618482646593849381939253654360438691439195419031))).map Grid.toRows)
private def box27758_2_gram68_run0 : Option (Grid 12) := box27758_2_gram68_run0Rows.map Grid.ofRows
private theorem box27758_2_gram68_run0_eq : (box27758_2_gram66_right.bind (run row27758Orientation.signs 21 0xa8618641a82121608296a165869461946094618482646593849381939253654360438691439195419031)) = box27758_2_gram68_run0 := by decide +kernel

private theorem box27758_2_gram68_run : box27758_2_gram66_right.bind (run row27758Orientation.signs 21 0xa8618641a82121608296a165869461946094618482646593849381939253654360438691439195419031) = box27758_2_gram68_run0 :=
  box27758_2_gram68_run0_eq

def box27758_2_gram68 : Tree 12 := .close 21 0xa8618641a82121608296a165869461946094618482646593849381939253654360438691439195419031
private theorem box27758_2_gram68_checked : box27758_2_gram68.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram68_run (by decide +kernel)

def box27758_2_gram66 : Tree 12 := .split 14 0xa2615261a16565416394609461849264659384935341403143966194 1 9 (145215360203609) box27758_2_gram67 box27758_2_gram68
private theorem box27758_2_gram66_checked : box27758_2_gram66.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram66_run box27758_2_gram66_left_eq box27758_2_gram66_right_eq box27758_2_gram67_checked box27758_2_gram68_checked

private def box27758_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram65_right.bind (run row27758Orientation.signs 2 0x94314396))).map Grid.toRows)
private def box27758_2_gram69_run0 : Option (Grid 12) := box27758_2_gram69_run0Rows.map Grid.ofRows
private theorem box27758_2_gram69_run0_eq : (box27758_2_gram65_right.bind (run row27758Orientation.signs 2 0x94314396)) = box27758_2_gram69_run0 := by decide +kernel

private theorem box27758_2_gram69_run : box27758_2_gram65_right.bind (run row27758Orientation.signs 2 0x94314396) = box27758_2_gram69_run0 :=
  box27758_2_gram69_run0_eq

def box27758_2_gram69 : Tree 12 := .close 2 0x94314396
private theorem box27758_2_gram69_checked : box27758_2_gram69.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram69_run (by decide +kernel)

def box27758_2_gram65 : Tree 12 := .split 2 0x81934391 4 6 (-43537026544737) box27758_2_gram66 box27758_2_gram69
private theorem box27758_2_gram65_checked : box27758_2_gram65.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box27758_2_gram65_run box27758_2_gram65_left_eq box27758_2_gram65_right_eq box27758_2_gram66_checked box27758_2_gram69_checked

private def box27758_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_2_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391))).map Grid.toRows)
private def box27758_2_gram70_run0 : Option (Grid 12) := box27758_2_gram70_run0Rows.map Grid.ofRows
private theorem box27758_2_gram70_run0_eq : (box27758_2_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391)) = box27758_2_gram70_run0 := by decide +kernel

private theorem box27758_2_gram70_run : box27758_2_gram64_right.bind (run row27758Orientation.signs 3 0x419391434391) = box27758_2_gram70_run0 :=
  box27758_2_gram70_run0_eq

def box27758_2_gram70 : Tree 12 := .close 3 0x419391434391
private theorem box27758_2_gram70_checked : box27758_2_gram70.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box27758_2_gram70_run (by decide +kernel)

def box27758_2_gram64 : Tree 12 := .split 1 0x4396 1 9 (164870048447209) box27758_2_gram65 box27758_2_gram70
private theorem box27758_2_gram64_checked : box27758_2_gram64.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram46_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram64_run box27758_2_gram64_left_eq box27758_2_gram64_right_eq box27758_2_gram65_checked box27758_2_gram70_checked

def box27758_2_gram46 : Tree 12 := .split 0 0x0 4 6 (-66588335732533) box27758_2_gram47 box27758_2_gram64
theorem box27758_2_gram46_checked : box27758_2_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box27758_2_gram46_run box27758_2_gram46_left_eq box27758_2_gram46_right_eq box27758_2_gram47_checked box27758_2_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

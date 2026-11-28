module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box13.Bounds

/-! # Gram checks for row 27919 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram83_right.bind (run row27919Orientation.signs 1 0x8541))).map Grid.toRows)
private def box27919_13_gram101_run0 : Option (Grid 12) := box27919_13_gram101_run0Rows.map Grid.ofRows
private theorem box27919_13_gram101_run0_eq : (box27919_13_gram83_right.bind (run row27919Orientation.signs 1 0x8541)) = box27919_13_gram101_run0 := by decide +kernel

private theorem box27919_13_gram101_run : box27919_13_gram83_right.bind (run row27919Orientation.signs 1 0x8541) = box27919_13_gram101_run0 :=
  box27919_13_gram101_run0_eq

private def box27919_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram101_run0 0 0 1 7 (-82387224324217) false).map Grid.toRows)
private def box27919_13_gram101_left : Option (Grid 12) := box27919_13_gram101_leftRows.map Grid.ofRows
private theorem box27919_13_gram101_left_eq : splitChild? row27919Orientation.signs box27919_13_gram101_run0 0 0 1 7 (-82387224324217) false = box27919_13_gram101_left := by decide +kernel

private def box27919_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram101_run0 0 0 1 7 (-82387224324217) true).map Grid.toRows)
private def box27919_13_gram101_right : Option (Grid 12) := box27919_13_gram101_rightRows.map Grid.ofRows
private theorem box27919_13_gram101_right_eq : splitChild? row27919Orientation.signs box27919_13_gram101_run0 0 0 1 7 (-82387224324217) true = box27919_13_gram101_right := by decide +kernel

private def box27919_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram101_left.bind (run row27919Orientation.signs 6 0x987090738073975353717031))).map Grid.toRows)
private def box27919_13_gram102_run0 : Option (Grid 12) := box27919_13_gram102_run0Rows.map Grid.ofRows
private theorem box27919_13_gram102_run0_eq : (box27919_13_gram101_left.bind (run row27919Orientation.signs 6 0x987090738073975353717031)) = box27919_13_gram102_run0 := by decide +kernel

private theorem box27919_13_gram102_run : box27919_13_gram101_left.bind (run row27919Orientation.signs 6 0x987090738073975353717031) = box27919_13_gram102_run0 :=
  box27919_13_gram102_run0_eq

private def box27919_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram102_run0 0 0 3 7 (66891742843796) false).map Grid.toRows)
private def box27919_13_gram102_left : Option (Grid 12) := box27919_13_gram102_leftRows.map Grid.ofRows
private theorem box27919_13_gram102_left_eq : splitChild? row27919Orientation.signs box27919_13_gram102_run0 0 0 3 7 (66891742843796) false = box27919_13_gram102_left := by decide +kernel

private def box27919_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram102_run0 0 0 3 7 (66891742843796) true).map Grid.toRows)
private def box27919_13_gram102_right : Option (Grid 12) := box27919_13_gram102_rightRows.map Grid.ofRows
private theorem box27919_13_gram102_right_eq : splitChild? row27919Orientation.signs box27919_13_gram102_run0 0 0 3 7 (66891742843796) true = box27919_13_gram102_right := by decide +kernel

private def box27919_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram102_left.bind (run row27919Orientation.signs 1 0x3270))).map Grid.toRows)
private def box27919_13_gram103_run0 : Option (Grid 12) := box27919_13_gram103_run0Rows.map Grid.ofRows
private theorem box27919_13_gram103_run0_eq : (box27919_13_gram102_left.bind (run row27919Orientation.signs 1 0x3270)) = box27919_13_gram103_run0 := by decide +kernel

private theorem box27919_13_gram103_run : box27919_13_gram102_left.bind (run row27919Orientation.signs 1 0x3270) = box27919_13_gram103_run0 :=
  box27919_13_gram103_run0_eq

private def box27919_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram103_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram103_left : Option (Grid 12) := box27919_13_gram103_leftRows.map Grid.ofRows
private theorem box27919_13_gram103_left_eq : splitChild? row27919Orientation.signs box27919_13_gram103_run0 0 0 1 7 (-87857717546406) false = box27919_13_gram103_left := by decide +kernel

private def box27919_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram103_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram103_right : Option (Grid 12) := box27919_13_gram103_rightRows.map Grid.ofRows
private theorem box27919_13_gram103_right_eq : splitChild? row27919Orientation.signs box27919_13_gram103_run0 0 0 1 7 (-87857717546406) true = box27919_13_gram103_right := by decide +kernel

private def box27919_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram103_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a793a593a352a5939253a543a352a2915287a574a274a174857382739173217397539253a7915341423132702130a194917397539453547153714371827132717031))).map Grid.toRows)
private def box27919_13_gram104_run0 : Option (Grid 12) := box27919_13_gram104_run0Rows.map Grid.ofRows
private theorem box27919_13_gram104_run0_eq : (box27919_13_gram103_left.bind (run row27919Orientation.signs 32 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a793a593a352a5939253a543a352a2915287a574a274a174857382739173217397539253a7915341423132702130a194917397539453547153714371827132717031)) = box27919_13_gram104_run0 := by decide +kernel

private def box27919_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram104_run0.bind (run row27919Orientation.signs 14 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a793))).map Grid.toRows)
private def box27919_13_gram104_run32 : Option (Grid 12) := box27919_13_gram104_run32Rows.map Grid.ofRows
private theorem box27919_13_gram104_run32_eq : (box27919_13_gram104_run0.bind (run row27919Orientation.signs 14 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a793)) = box27919_13_gram104_run32 := by decide +kernel

private theorem box27919_13_gram104_run : box27919_13_gram103_left.bind (run row27919Orientation.signs 46 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a793a593a352a5939253a543a352a2915287a574a274a174857382739173217397539253a7915341423132702130a194917397539453547153714371827132717031) = box27919_13_gram104_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a793a593a352a5939253a543a352a2915287a574a274a174857382739173217397539253a7915341423132702130a194917397539453547153714371827132717031 box27919_13_gram104_run0_eq (box27919_13_gram104_run32_eq)

def box27919_13_gram104 : Tree 12 := .close 46 0x32a5a395a574a274a754a793a593a753a543a352a395a295a574a793a593a352a5939253a543a352a2915287a574a274a174857382739173217397539253a7915341423132702130a194917397539453547153714371827132717031
private theorem box27919_13_gram104_checked : box27919_13_gram104.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram103_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram104_run (by decide +kernel)

private def box27919_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram103_right.bind (run row27919Orientation.signs 32 0xa354a593a352a574a793a593a753a253a543a352a395a295a574a793a593a352a291a574a174a253a791a574a17452739173217397539253a79153413270a19452739173975394535471537143717031))).map Grid.toRows)
private def box27919_13_gram105_run0 : Option (Grid 12) := box27919_13_gram105_run0Rows.map Grid.ofRows
private theorem box27919_13_gram105_run0_eq : (box27919_13_gram103_right.bind (run row27919Orientation.signs 32 0xa354a593a352a574a793a593a753a253a543a352a395a295a574a793a593a352a291a574a174a253a791a574a17452739173217397539253a79153413270a19452739173975394535471537143717031)) = box27919_13_gram105_run0 := by decide +kernel

private def box27919_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram105_run0.bind (run row27919Orientation.signs 8 0xa354a593a352a574a793a593a753a253))).map Grid.toRows)
private def box27919_13_gram105_run32 : Option (Grid 12) := box27919_13_gram105_run32Rows.map Grid.ofRows
private theorem box27919_13_gram105_run32_eq : (box27919_13_gram105_run0.bind (run row27919Orientation.signs 8 0xa354a593a352a574a793a593a753a253)) = box27919_13_gram105_run32 := by decide +kernel

private theorem box27919_13_gram105_run : box27919_13_gram103_right.bind (run row27919Orientation.signs 40 0xa354a593a352a574a793a593a753a253a543a352a395a295a574a793a593a352a291a574a174a253a791a574a17452739173217397539253a79153413270a19452739173975394535471537143717031) = box27919_13_gram105_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0xa354a593a352a574a793a593a753a253a543a352a395a295a574a793a593a352a291a574a174a253a791a574a17452739173217397539253a79153413270a19452739173975394535471537143717031 box27919_13_gram105_run0_eq (box27919_13_gram105_run32_eq)

def box27919_13_gram105 : Tree 12 := .close 40 0xa354a593a352a574a793a593a753a253a543a352a395a295a574a793a593a352a291a574a174a253a791a574a17452739173217397539253a79153413270a19452739173975394535471537143717031
private theorem box27919_13_gram105_checked : box27919_13_gram105.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram103_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram105_run (by decide +kernel)

def box27919_13_gram103 : Tree 12 := .split 1 0x3270 1 7 (-87857717546406) box27919_13_gram104 box27919_13_gram105
private theorem box27919_13_gram103_checked : box27919_13_gram103.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram102_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram103_run box27919_13_gram103_left_eq box27919_13_gram103_right_eq box27919_13_gram104_checked box27919_13_gram105_checked

private def box27919_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram102_right.bind (run row27919Orientation.signs 9 0x827340313270978342534371327170313270))).map Grid.toRows)
private def box27919_13_gram106_run0 : Option (Grid 12) := box27919_13_gram106_run0Rows.map Grid.ofRows
private theorem box27919_13_gram106_run0_eq : (box27919_13_gram102_right.bind (run row27919Orientation.signs 9 0x827340313270978342534371327170313270)) = box27919_13_gram106_run0 := by decide +kernel

private theorem box27919_13_gram106_run : box27919_13_gram102_right.bind (run row27919Orientation.signs 9 0x827340313270978342534371327170313270) = box27919_13_gram106_run0 :=
  box27919_13_gram106_run0_eq

private def box27919_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram106_run0 0 0 1 7 (-87857717546406) false).map Grid.toRows)
private def box27919_13_gram106_left : Option (Grid 12) := box27919_13_gram106_leftRows.map Grid.ofRows
private theorem box27919_13_gram106_left_eq : splitChild? row27919Orientation.signs box27919_13_gram106_run0 0 0 1 7 (-87857717546406) false = box27919_13_gram106_left := by decide +kernel

private def box27919_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram106_run0 0 0 1 7 (-87857717546406) true).map Grid.toRows)
private def box27919_13_gram106_right : Option (Grid 12) := box27919_13_gram106_rightRows.map Grid.ofRows
private theorem box27919_13_gram106_right_eq : splitChild? row27919Orientation.signs box27919_13_gram106_run0 0 0 1 7 (-87857717546406) true = box27919_13_gram106_right := by decide +kernel

private def box27919_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram106_left.bind (run row27919Orientation.signs 32 0xa354a593a3523271213032a5a395a593a543a352a395a295a593a543a352a391a295a574a174a593a352a791a291a1749253a543a352a7915287a574a1748573a791534132702130a194917397539453547153714371827132717031))).map Grid.toRows)
private def box27919_13_gram107_run0 : Option (Grid 12) := box27919_13_gram107_run0Rows.map Grid.ofRows
private theorem box27919_13_gram107_run0_eq : (box27919_13_gram106_left.bind (run row27919Orientation.signs 32 0xa354a593a3523271213032a5a395a593a543a352a395a295a593a543a352a391a295a574a174a593a352a791a291a1749253a543a352a7915287a574a1748573a791534132702130a194917397539453547153714371827132717031)) = box27919_13_gram107_run0 := by decide +kernel

private def box27919_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram107_run0.bind (run row27919Orientation.signs 14 0xa354a593a3523271213032a5a395a593a543a352a395a295a593a543))).map Grid.toRows)
private def box27919_13_gram107_run32 : Option (Grid 12) := box27919_13_gram107_run32Rows.map Grid.ofRows
private theorem box27919_13_gram107_run32_eq : (box27919_13_gram107_run0.bind (run row27919Orientation.signs 14 0xa354a593a3523271213032a5a395a593a543a352a395a295a593a543)) = box27919_13_gram107_run32 := by decide +kernel

private theorem box27919_13_gram107_run : box27919_13_gram106_left.bind (run row27919Orientation.signs 46 0xa354a593a3523271213032a5a395a593a543a352a395a295a593a543a352a391a295a574a174a593a352a791a291a1749253a543a352a7915287a574a1748573a791534132702130a194917397539453547153714371827132717031) = box27919_13_gram107_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0xa354a593a3523271213032a5a395a593a543a352a395a295a593a543a352a391a295a574a174a593a352a791a291a1749253a543a352a7915287a574a1748573a791534132702130a194917397539453547153714371827132717031 box27919_13_gram107_run0_eq (box27919_13_gram107_run32_eq)

def box27919_13_gram107 : Tree 12 := .close 46 0xa354a593a3523271213032a5a395a593a543a352a395a295a593a543a352a391a295a574a174a593a352a791a291a1749253a543a352a7915287a574a1748573a791534132702130a194917397539453547153714371827132717031
private theorem box27919_13_gram107_checked : box27919_13_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram107_run (by decide +kernel)

private def box27919_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram106_right.bind (run row27919Orientation.signs 32 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253a352a791a29121805287a574a274a174987385738273917397539253a791847182715341427032705287a1948573917381738073975394535471537143717031))).map Grid.toRows)
private def box27919_13_gram108_run0 : Option (Grid 12) := box27919_13_gram108_run0Rows.map Grid.ofRows
private theorem box27919_13_gram108_run0_eq : (box27919_13_gram106_right.bind (run row27919Orientation.signs 32 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253a352a791a29121805287a574a274a174987385738273917397539253a791847182715341427032705287a1948573917381738073975394535471537143717031)) = box27919_13_gram108_run0 := by decide +kernel

private def box27919_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram108_run0.bind (run row27919Orientation.signs 32 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253))).map Grid.toRows)
private def box27919_13_gram108_run32 : Option (Grid 12) := box27919_13_gram108_run32Rows.map Grid.ofRows
private theorem box27919_13_gram108_run32_eq : (box27919_13_gram108_run0.bind (run row27919Orientation.signs 32 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253)) = box27919_13_gram108_run32 := by decide +kernel

private def box27919_13_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram108_run32.bind (run row27919Orientation.signs 13 0xa593a573a352a732a281a571827152713271a721213032a5a395))).map Grid.toRows)
private def box27919_13_gram108_run64 : Option (Grid 12) := box27919_13_gram108_run64Rows.map Grid.ofRows
private theorem box27919_13_gram108_run64_eq : (box27919_13_gram108_run32.bind (run row27919Orientation.signs 13 0xa593a573a352a732a281a571827152713271a721213032a5a395)) = box27919_13_gram108_run64 := by decide +kernel

private theorem box27919_13_gram108_run : box27919_13_gram106_right.bind (run row27919Orientation.signs 77 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253a352a791a29121805287a574a274a174987385738273917397539253a791847182715341427032705287a1948573917381738073975394535471537143717031) = box27919_13_gram108_run64 :=
  run_from_eq row27919Orientation.signs 32 45 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253a352a791a29121805287a574a274a174987385738273917397539253a791847182715341427032705287a1948573917381738073975394535471537143717031 box27919_13_gram108_run0_eq (run_from_eq row27919Orientation.signs 32 13 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253 box27919_13_gram108_run32_eq (box27919_13_gram108_run64_eq))

def box27919_13_gram108 : Tree 12 := .close 77 0xa593a573a352a732a281a571827152713271a721213032a5a395a574a174a893a793a593a193a753a253a543a352a281a395a184a574a793a593a352a891a391a295a184a574a593a852a352a891a791a291a574a174a8939253a352a791a29121805287a574a274a174987385738273917397539253a791847182715341427032705287a1948573917381738073975394535471537143717031
private theorem box27919_13_gram108_checked : box27919_13_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram108_run (by decide +kernel)

def box27919_13_gram106 : Tree 12 := .split 9 0x827340313270978342534371327170313270 1 7 (-87857717546406) box27919_13_gram107 box27919_13_gram108
private theorem box27919_13_gram106_checked : box27919_13_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram102_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram106_run box27919_13_gram106_left_eq box27919_13_gram106_right_eq box27919_13_gram107_checked box27919_13_gram108_checked

def box27919_13_gram102 : Tree 12 := .split 6 0x987090738073975353717031 3 7 (66891742843796) box27919_13_gram103 box27919_13_gram106
private theorem box27919_13_gram102_checked : box27919_13_gram102.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram102_run box27919_13_gram102_left_eq box27919_13_gram102_right_eq box27919_13_gram103_checked box27919_13_gram106_checked

private def box27919_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram101_right.bind (run row27919Orientation.signs 6 0x987191738173975353717031))).map Grid.toRows)
private def box27919_13_gram109_run0 : Option (Grid 12) := box27919_13_gram109_run0Rows.map Grid.ofRows
private theorem box27919_13_gram109_run0_eq : (box27919_13_gram101_right.bind (run row27919Orientation.signs 6 0x987191738173975353717031)) = box27919_13_gram109_run0 := by decide +kernel

private theorem box27919_13_gram109_run : box27919_13_gram101_right.bind (run row27919Orientation.signs 6 0x987191738173975353717031) = box27919_13_gram109_run0 :=
  box27919_13_gram109_run0_eq

private def box27919_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram109_run0 0 0 3 7 (66891742843796) false).map Grid.toRows)
private def box27919_13_gram109_left : Option (Grid 12) := box27919_13_gram109_leftRows.map Grid.ofRows
private theorem box27919_13_gram109_left_eq : splitChild? row27919Orientation.signs box27919_13_gram109_run0 0 0 3 7 (66891742843796) false = box27919_13_gram109_left := by decide +kernel

private def box27919_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram109_run0 0 0 3 7 (66891742843796) true).map Grid.toRows)
private def box27919_13_gram109_right : Option (Grid 12) := box27919_13_gram109_rightRows.map Grid.ofRows
private theorem box27919_13_gram109_right_eq : splitChild? row27919Orientation.signs box27919_13_gram109_run0 0 0 3 7 (66891742843796) true = box27919_13_gram109_right := by decide +kernel

private def box27919_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram109_left.bind (run row27919Orientation.signs 19 0xb7819681b375b1756152b7856184987385735341423140319783527391738173217343713270))).map Grid.toRows)
private def box27919_13_gram110_run0 : Option (Grid 12) := box27919_13_gram110_run0Rows.map Grid.ofRows
private theorem box27919_13_gram110_run0_eq : (box27919_13_gram109_left.bind (run row27919Orientation.signs 19 0xb7819681b375b1756152b7856184987385735341423140319783527391738173217343713270)) = box27919_13_gram110_run0 := by decide +kernel

private theorem box27919_13_gram110_run : box27919_13_gram109_left.bind (run row27919Orientation.signs 19 0xb7819681b375b1756152b7856184987385735341423140319783527391738173217343713270) = box27919_13_gram110_run0 :=
  box27919_13_gram110_run0_eq

private def box27919_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram110_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram110_left : Option (Grid 12) := box27919_13_gram110_leftRows.map Grid.ofRows
private theorem box27919_13_gram110_left_eq : splitChild? row27919Orientation.signs box27919_13_gram110_run0 0 0 1 7 (-76916731102028) false = box27919_13_gram110_left := by decide +kernel

private def box27919_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram110_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram110_right : Option (Grid 12) := box27919_13_gram110_rightRows.map Grid.ofRows
private theorem box27919_13_gram110_right_eq : splitChild? row27919Orientation.signs box27919_13_gram110_run0 0 0 1 7 (-76916731102028) true = box27919_13_gram110_right := by decide +kernel

private def box27919_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram110_left.bind (run row27919Orientation.signs 10 0x63b9b387b785b475857363727681547153717031))).map Grid.toRows)
private def box27919_13_gram111_run0 : Option (Grid 12) := box27919_13_gram111_run0Rows.map Grid.ofRows
private theorem box27919_13_gram111_run0_eq : (box27919_13_gram110_left.bind (run row27919Orientation.signs 10 0x63b9b387b785b475857363727681547153717031)) = box27919_13_gram111_run0 := by decide +kernel

private theorem box27919_13_gram111_run : box27919_13_gram110_left.bind (run row27919Orientation.signs 10 0x63b9b387b785b475857363727681547153717031) = box27919_13_gram111_run0 :=
  box27919_13_gram111_run0_eq

private def box27919_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram111_run0 0 0 3 7 (64091067790834) false).map Grid.toRows)
private def box27919_13_gram111_left : Option (Grid 12) := box27919_13_gram111_leftRows.map Grid.ofRows
private theorem box27919_13_gram111_left_eq : splitChild? row27919Orientation.signs box27919_13_gram111_run0 0 0 3 7 (64091067790834) false = box27919_13_gram111_left := by decide +kernel

private def box27919_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram111_run0 0 0 3 7 (64091067790834) true).map Grid.toRows)
private def box27919_13_gram111_right : Option (Grid 12) := box27919_13_gram111_rightRows.map Grid.ofRows
private theorem box27919_13_gram111_right_eq : splitChild? row27919Orientation.signs box27919_13_gram111_run0 0 0 3 7 (64091067790834) true = box27919_13_gram111_right := by decide +kernel

private def box27919_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram111_left.bind (run row27919Orientation.signs 32 0xa354a593a352a540a395a295a095a574a793a593908398739253a062a352a29160b992a6b084a574a274a174527321739253a79184714231403196703270a19490835273917321738073507397539453607276325371437170313270))).map Grid.toRows)
private def box27919_13_gram112_run0 : Option (Grid 12) := box27919_13_gram112_run0Rows.map Grid.ofRows
private theorem box27919_13_gram112_run0_eq : (box27919_13_gram111_left.bind (run row27919Orientation.signs 32 0xa354a593a352a540a395a295a095a574a793a593908398739253a062a352a29160b992a6b084a574a274a174527321739253a79184714231403196703270a19490835273917321738073507397539453607276325371437170313270)) = box27919_13_gram112_run0 := by decide +kernel

private def box27919_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram112_run0.bind (run row27919Orientation.signs 14 0xa354a593a352a540a395a295a095a574a793a593908398739253a062))).map Grid.toRows)
private def box27919_13_gram112_run32 : Option (Grid 12) := box27919_13_gram112_run32Rows.map Grid.ofRows
private theorem box27919_13_gram112_run32_eq : (box27919_13_gram112_run0.bind (run row27919Orientation.signs 14 0xa354a593a352a540a395a295a095a574a793a593908398739253a062)) = box27919_13_gram112_run32 := by decide +kernel

private theorem box27919_13_gram112_run : box27919_13_gram111_left.bind (run row27919Orientation.signs 46 0xa354a593a352a540a395a295a095a574a793a593908398739253a062a352a29160b992a6b084a574a274a174527321739253a79184714231403196703270a19490835273917321738073507397539453607276325371437170313270) = box27919_13_gram112_run32 :=
  run_from_eq row27919Orientation.signs 32 14 0xa354a593a352a540a395a295a095a574a793a593908398739253a062a352a29160b992a6b084a574a274a174527321739253a79184714231403196703270a19490835273917321738073507397539453607276325371437170313270 box27919_13_gram112_run0_eq (box27919_13_gram112_run32_eq)

def box27919_13_gram112 : Tree 12 := .close 46 0xa354a593a352a540a395a295a095a574a793a593908398739253a062a352a29160b992a6b084a574a274a174527321739253a79184714231403196703270a19490835273917321738073507397539453607276325371437170313270
private theorem box27919_13_gram112_checked : box27919_13_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram111_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram112_run (by decide +kernel)

private def box27919_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram111_right.bind (run row27919Orientation.signs 32 0x50a4a593a072a352a281a890a790a840a740a540a395a095a574a174a793a593a062a352a891a291a84160b992a6b084a574a274a1748273527321739253a79184714231403196703270a194978390839873527391738173217380735073975394536072763253714371327170313270))).map Grid.toRows)
private def box27919_13_gram113_run0 : Option (Grid 12) := box27919_13_gram113_run0Rows.map Grid.ofRows
private theorem box27919_13_gram113_run0_eq : (box27919_13_gram111_right.bind (run row27919Orientation.signs 32 0x50a4a593a072a352a281a890a790a840a740a540a395a095a574a174a793a593a062a352a891a291a84160b992a6b084a574a274a1748273527321739253a79184714231403196703270a194978390839873527391738173217380735073975394536072763253714371327170313270)) = box27919_13_gram113_run0 := by decide +kernel

private def box27919_13_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram113_run0.bind (run row27919Orientation.signs 24 0x50a4a593a072a352a281a890a790a840a740a540a395a095a574a174a793a593a062a352a891a291a84160b992a6b084))).map Grid.toRows)
private def box27919_13_gram113_run32 : Option (Grid 12) := box27919_13_gram113_run32Rows.map Grid.ofRows
private theorem box27919_13_gram113_run32_eq : (box27919_13_gram113_run0.bind (run row27919Orientation.signs 24 0x50a4a593a072a352a281a890a790a840a740a540a395a095a574a174a793a593a062a352a891a291a84160b992a6b084)) = box27919_13_gram113_run32 := by decide +kernel

private theorem box27919_13_gram113_run : box27919_13_gram111_right.bind (run row27919Orientation.signs 56 0x50a4a593a072a352a281a890a790a840a740a540a395a095a574a174a793a593a062a352a891a291a84160b992a6b084a574a274a1748273527321739253a79184714231403196703270a194978390839873527391738173217380735073975394536072763253714371327170313270) = box27919_13_gram113_run32 :=
  run_from_eq row27919Orientation.signs 32 24 0x50a4a593a072a352a281a890a790a840a740a540a395a095a574a174a793a593a062a352a891a291a84160b992a6b084a574a274a1748273527321739253a79184714231403196703270a194978390839873527391738173217380735073975394536072763253714371327170313270 box27919_13_gram113_run0_eq (box27919_13_gram113_run32_eq)

def box27919_13_gram113 : Tree 12 := .close 56 0x50a4a593a072a352a281a890a790a840a740a540a395a095a574a174a793a593a062a352a891a291a84160b992a6b084a574a274a1748273527321739253a79184714231403196703270a194978390839873527391738173217380735073975394536072763253714371327170313270
private theorem box27919_13_gram113_checked : box27919_13_gram113.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram111_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram113_run (by decide +kernel)

def box27919_13_gram111 : Tree 12 := .split 10 0x63b9b387b785b475857363727681547153717031 3 7 (64091067790834) box27919_13_gram112 box27919_13_gram113
private theorem box27919_13_gram111_checked : box27919_13_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram110_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram111_run box27919_13_gram111_left_eq box27919_13_gram111_right_eq box27919_13_gram112_checked box27919_13_gram113_checked

private def box27919_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram110_right.bind (run row27919Orientation.signs 32 0xa592a5323271213092a532a5a395a574a793a593a753a253a543a592a352972092a6a395a295a574a274a7939253a3524271967060b9b084a574a274967352732173975363727632a7917681847153414270327063b961b8b387b785b475b175a19490838573917381738073975394536372607276815471537143717031))).map Grid.toRows)
private def box27919_13_gram114_run0 : Option (Grid 12) := box27919_13_gram114_run0Rows.map Grid.ofRows
private theorem box27919_13_gram114_run0_eq : (box27919_13_gram110_right.bind (run row27919Orientation.signs 32 0xa592a5323271213092a532a5a395a574a793a593a753a253a543a592a352972092a6a395a295a574a274a7939253a3524271967060b9b084a574a274967352732173975363727632a7917681847153414270327063b961b8b387b785b475b175a19490838573917381738073975394536372607276815471537143717031)) = box27919_13_gram114_run0 := by decide +kernel

private def box27919_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram114_run0.bind (run row27919Orientation.signs 31 0xa592a5323271213092a532a5a395a574a793a593a753a253a543a592a352972092a6a395a295a574a274a7939253a3524271967060b9b084a574a2749673))).map Grid.toRows)
private def box27919_13_gram114_run32 : Option (Grid 12) := box27919_13_gram114_run32Rows.map Grid.ofRows
private theorem box27919_13_gram114_run32_eq : (box27919_13_gram114_run0.bind (run row27919Orientation.signs 31 0xa592a5323271213092a532a5a395a574a793a593a753a253a543a592a352972092a6a395a295a574a274a7939253a3524271967060b9b084a574a2749673)) = box27919_13_gram114_run32 := by decide +kernel

private theorem box27919_13_gram114_run : box27919_13_gram110_right.bind (run row27919Orientation.signs 63 0xa592a5323271213092a532a5a395a574a793a593a753a253a543a592a352972092a6a395a295a574a274a7939253a3524271967060b9b084a574a274967352732173975363727632a7917681847153414270327063b961b8b387b785b475b175a19490838573917381738073975394536372607276815471537143717031) = box27919_13_gram114_run32 :=
  run_from_eq row27919Orientation.signs 32 31 0xa592a5323271213092a532a5a395a574a793a593a753a253a543a592a352972092a6a395a295a574a274a7939253a3524271967060b9b084a574a274967352732173975363727632a7917681847153414270327063b961b8b387b785b475b175a19490838573917381738073975394536372607276815471537143717031 box27919_13_gram114_run0_eq (box27919_13_gram114_run32_eq)

def box27919_13_gram114 : Tree 12 := .close 63 0xa592a5323271213092a532a5a395a574a793a593a753a253a543a592a352972092a6a395a295a574a274a7939253a3524271967060b9b084a574a274967352732173975363727632a7917681847153414270327063b961b8b387b785b475b175a19490838573917381738073975394536372607276815471537143717031
private theorem box27919_13_gram114_checked : box27919_13_gram114.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram114_run (by decide +kernel)

def box27919_13_gram110 : Tree 12 := .split 19 0xb7819681b375b1756152b7856184987385735341423140319783527391738173217343713270 1 7 (-76916731102028) box27919_13_gram111 box27919_13_gram114
private theorem box27919_13_gram110_checked : box27919_13_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram109_left = true :=
  Tree.checkToFrom_split_eq box27919_13_gram110_run box27919_13_gram110_left_eq box27919_13_gram110_right_eq box27919_13_gram111_checked box27919_13_gram114_checked

private def box27919_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram109_right.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_13_gram115_run0 : Option (Grid 12) := box27919_13_gram115_run0Rows.map Grid.ofRows
private theorem box27919_13_gram115_run0_eq : (box27919_13_gram109_right.bind (run row27919Orientation.signs 1 0x9783)) = box27919_13_gram115_run0 := by decide +kernel

private theorem box27919_13_gram115_run : box27919_13_gram109_right.bind (run row27919Orientation.signs 1 0x9783) = box27919_13_gram115_run0 :=
  box27919_13_gram115_run0_eq

private def box27919_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram115_run0 0 0 1 7 (-76916731102028) false).map Grid.toRows)
private def box27919_13_gram115_left : Option (Grid 12) := box27919_13_gram115_leftRows.map Grid.ofRows
private theorem box27919_13_gram115_left_eq : splitChild? row27919Orientation.signs box27919_13_gram115_run0 0 0 1 7 (-76916731102028) false = box27919_13_gram115_left := by decide +kernel

private def box27919_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_13_gram115_run0 0 0 1 7 (-76916731102028) true).map Grid.toRows)
private def box27919_13_gram115_right : Option (Grid 12) := box27919_13_gram115_rightRows.map Grid.ofRows
private theorem box27919_13_gram115_right_eq : splitChild? row27919Orientation.signs box27919_13_gram115_run0 0 0 1 7 (-76916731102028) true = box27919_13_gram115_right := by decide +kernel

private def box27919_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram115_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a3526052b7819681768161b8b475b375b1756184a57452732173a79140313270b785a194908398738573917381738073507397539453847154715371437132717031))).map Grid.toRows)
private def box27919_13_gram116_run0 : Option (Grid 12) := box27919_13_gram116_run0Rows.map Grid.ofRows
private theorem box27919_13_gram116_run0_eq : (box27919_13_gram115_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a3526052b7819681768161b8b475b375b1756184a57452732173a79140313270b785a194908398738573917381738073507397539453847154715371437132717031)) = box27919_13_gram116_run0 := by decide +kernel

private def box27919_13_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram116_run0.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a352))).map Grid.toRows)
private def box27919_13_gram116_run32 : Option (Grid 12) := box27919_13_gram116_run32Rows.map Grid.ofRows
private theorem box27919_13_gram116_run32_eq : (box27919_13_gram116_run0.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a352)) = box27919_13_gram116_run32 := by decide +kernel

private def box27919_13_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram116_run32.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593))).map Grid.toRows)
private def box27919_13_gram116_run64 : Option (Grid 12) := box27919_13_gram116_run64Rows.map Grid.ofRows
private theorem box27919_13_gram116_run64_eq : (box27919_13_gram116_run32.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593)) = box27919_13_gram116_run64 := by decide +kernel

private theorem box27919_13_gram116_run : box27919_13_gram115_left.bind (run row27919Orientation.signs 96 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a3526052b7819681768161b8b475b375b1756184a57452732173a79140313270b785a194908398738573917381738073507397539453847154715371437132717031) = box27919_13_gram116_run64 :=
  run_from_eq row27919Orientation.signs 32 64 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a3526052b7819681768161b8b475b375b1756184a57452732173a79140313270b785a194908398738573917381738073507397539453847154715371437132717031 box27919_13_gram116_run0_eq (run_from_eq row27919Orientation.signs 32 32 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a352 box27919_13_gram116_run32_eq (box27919_13_gram116_run64_eq))

def box27919_13_gram116 : Tree 12 := .close 96 0x321021a992a532a5a395a574a174a793a593a19392739173a253a352a740972092a5a395a084a574a893a793a593a753a253a543a062a352a395a295a574a593a352a791a29192a6a574a174a791a291a174a791a174a793a35260b9a574a793a253a543a3529670a253a543a352763263b9b387b084a2539253a5436372a3526052b7819681768161b8b475b375b1756184a57452732173a79140313270b785a194908398738573917381738073507397539453847154715371437132717031
private theorem box27919_13_gram116_checked : box27919_13_gram116.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box27919_13_gram116_run (by decide +kernel)

private def box27919_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram115_right.bind (run row27919Orientation.signs 32 0xa953a352a5323271213032a5a395a574a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a274a17492735273217392534253a791534142703270a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_13_gram117_run0 : Option (Grid 12) := box27919_13_gram117_run0Rows.map Grid.ofRows
private theorem box27919_13_gram117_run0_eq : (box27919_13_gram115_right.bind (run row27919Orientation.signs 32 0xa953a352a5323271213032a5a395a574a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a274a17492735273217392534253a791534142703270a1949173975394535471537143717031)) = box27919_13_gram117_run0 := by decide +kernel

private def box27919_13_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_13_gram117_run0.bind (run row27919Orientation.signs 10 0xa953a352a5323271213032a5a395a574a793a593))).map Grid.toRows)
private def box27919_13_gram117_run32 : Option (Grid 12) := box27919_13_gram117_run32Rows.map Grid.ofRows
private theorem box27919_13_gram117_run32_eq : (box27919_13_gram117_run0.bind (run row27919Orientation.signs 10 0xa953a352a5323271213032a5a395a574a793a593)) = box27919_13_gram117_run32 := by decide +kernel

private theorem box27919_13_gram117_run : box27919_13_gram115_right.bind (run row27919Orientation.signs 42 0xa953a352a5323271213032a5a395a574a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a274a17492735273217392534253a791534142703270a1949173975394535471537143717031) = box27919_13_gram117_run32 :=
  run_from_eq row27919Orientation.signs 32 10 0xa953a352a5323271213032a5a395a574a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a274a17492735273217392534253a791534142703270a1949173975394535471537143717031 box27919_13_gram117_run0_eq (box27919_13_gram117_run32_eq)

def box27919_13_gram117 : Tree 12 := .close 42 0xa953a352a5323271213032a5a395a574a793a593a753a253a543a352a395a295a574a274a793a593a352a291a574a274a17492735273217392534253a791534142703270a1949173975394535471537143717031
private theorem box27919_13_gram117_checked : box27919_13_gram117.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram115_right = true :=
  Tree.checkToFrom_close_eq box27919_13_gram117_run (by decide +kernel)

def box27919_13_gram115 : Tree 12 := .split 1 0x9783 1 7 (-76916731102028) box27919_13_gram116 box27919_13_gram117
private theorem box27919_13_gram115_checked : box27919_13_gram115.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram109_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram115_run box27919_13_gram115_left_eq box27919_13_gram115_right_eq box27919_13_gram116_checked box27919_13_gram117_checked

def box27919_13_gram109 : Tree 12 := .split 6 0x987191738173975353717031 3 7 (66891742843796) box27919_13_gram110 box27919_13_gram115
private theorem box27919_13_gram109_checked : box27919_13_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram109_run box27919_13_gram109_left_eq box27919_13_gram109_right_eq box27919_13_gram110_checked box27919_13_gram115_checked

def box27919_13_gram101 : Tree 12 := .split 1 0x8541 1 7 (-82387224324217) box27919_13_gram102 box27919_13_gram109
theorem box27919_13_gram101_checked : box27919_13_gram101.checkToFrom row27919Orientation.signs (fun _ => false) box27919_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box27919_13_gram101_run box27919_13_gram101_left_eq box27919_13_gram101_right_eq box27919_13_gram102_checked box27919_13_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

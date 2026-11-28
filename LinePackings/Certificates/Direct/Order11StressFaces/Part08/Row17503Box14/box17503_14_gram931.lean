module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram930_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_14_gram931_run0 : Option (Grid 11) := box17503_14_gram931_run0Rows.map Grid.ofRows
private theorem box17503_14_gram931_run0_eq : (box17503_14_gram930_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_14_gram931_run0 := by decide +kernel

private theorem box17503_14_gram931_run : box17503_14_gram930_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_14_gram931_run0 :=
  box17503_14_gram931_run0_eq

private def box17503_14_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram931_run0 0 0 8 10 (-176009099206376) false).map Grid.toRows)
private def box17503_14_gram931_left : Option (Grid 11) := box17503_14_gram931_leftRows.map Grid.ofRows
private theorem box17503_14_gram931_left_eq : splitChild? row17503Orientation.signs box17503_14_gram931_run0 0 0 8 10 (-176009099206376) false = box17503_14_gram931_left := by decide +kernel

private def box17503_14_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram931_run0 0 0 8 10 (-176009099206376) true).map Grid.toRows)
private def box17503_14_gram931_right : Option (Grid 11) := box17503_14_gram931_rightRows.map Grid.ofRows
private theorem box17503_14_gram931_right_eq : splitChild? row17503Orientation.signs box17503_14_gram931_run0 0 0 8 10 (-176009099206376) true = box17503_14_gram931_right := by decide +kernel

private def box17503_14_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram931_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1))).map Grid.toRows)
private def box17503_14_gram932_run0 : Option (Grid 11) := box17503_14_gram932_run0Rows.map Grid.ofRows
private theorem box17503_14_gram932_run0_eq : (box17503_14_gram931_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1)) = box17503_14_gram932_run0 := by decide +kernel

private theorem box17503_14_gram932_run : box17503_14_gram931_left.bind (run row17503Orientation.signs 4 0x903191a8718387a1) = box17503_14_gram932_run0 :=
  box17503_14_gram932_run0_eq

private def box17503_14_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram932_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram932_left : Option (Grid 11) := box17503_14_gram932_leftRows.map Grid.ofRows
private theorem box17503_14_gram932_left_eq : splitChild? row17503Orientation.signs box17503_14_gram932_run0 0 0 1 8 (128795131357800) false = box17503_14_gram932_left := by decide +kernel

private def box17503_14_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram932_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram932_right : Option (Grid 11) := box17503_14_gram932_rightRows.map Grid.ofRows
private theorem box17503_14_gram932_right_eq : splitChild? row17503Orientation.signs box17503_14_gram932_run0 0 0 1 8 (128795131357800) true = box17503_14_gram932_right := by decide +kernel

private def box17503_14_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram932_left.bind (run row17503Orientation.signs 8 0x619464a9a980a098a69742a0a98061a9a098a980a398a09897819381a081908140818031))).map Grid.toRows)
private def box17503_14_gram933_run0 : Option (Grid 11) := box17503_14_gram933_run0Rows.map Grid.ofRows
private theorem box17503_14_gram933_run0_eq : (box17503_14_gram932_left.bind (run row17503Orientation.signs 8 0x619464a9a980a098a69742a0a98061a9a098a980a398a09897819381a081908140818031)) = box17503_14_gram933_run0 := by decide +kernel

private def box17503_14_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram933_run0.bind (run row17503Orientation.signs 8 0x619464a9a980a098a69742a0a98061a9a098a980))).map Grid.toRows)
private def box17503_14_gram933_run8 : Option (Grid 11) := box17503_14_gram933_run8Rows.map Grid.ofRows
private theorem box17503_14_gram933_run8_eq : (box17503_14_gram933_run0.bind (run row17503Orientation.signs 8 0x619464a9a980a098a69742a0a98061a9a098a980)) = box17503_14_gram933_run8 := by decide +kernel

private def box17503_14_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram933_run8.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_14_gram933_run16 : Option (Grid 11) := box17503_14_gram933_run16Rows.map Grid.ofRows
private theorem box17503_14_gram933_run16_eq : (box17503_14_gram933_run8.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_14_gram933_run16 := by decide +kernel

private theorem box17503_14_gram933_run : box17503_14_gram932_left.bind (run row17503Orientation.signs 18 0x619464a9a980a098a69742a0a98061a9a098a980a398a09897819381a081908140818031) = box17503_14_gram933_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x619464a9a980a098a69742a0a98061a9a098a980a398a09897819381a081908140818031 box17503_14_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x619464a9a980a098a69742a0a98061a9a098a980 box17503_14_gram933_run8_eq (box17503_14_gram933_run16_eq))

private def box17503_14_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram933_run16 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram933_left : Option (Grid 11) := box17503_14_gram933_leftRows.map Grid.ofRows
private theorem box17503_14_gram933_left_eq : splitChild? row17503Orientation.signs box17503_14_gram933_run16 0 0 1 10 (114367572421611) false = box17503_14_gram933_left := by decide +kernel

private def box17503_14_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram933_run16 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram933_right : Option (Grid 11) := box17503_14_gram933_rightRows.map Grid.ofRows
private theorem box17503_14_gram933_right_eq : splitChild? row17503Orientation.signs box17503_14_gram933_run16 0 0 1 10 (114367572421611) true = box17503_14_gram933_right := by decide +kernel

private def box17503_14_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram933_left.bind (run row17503Orientation.signs 8 0xa285a27172612180824061a9429692a14281a671218061a984a1a67121a0))).map Grid.toRows)
private def box17503_14_gram934_run0 : Option (Grid 11) := box17503_14_gram934_run0Rows.map Grid.ofRows
private theorem box17503_14_gram934_run0_eq : (box17503_14_gram933_left.bind (run row17503Orientation.signs 8 0xa285a27172612180824061a9429692a14281a671218061a984a1a67121a0)) = box17503_14_gram934_run0 := by decide +kernel

private def box17503_14_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram934_run0.bind (run row17503Orientation.signs 7 0xa285a27172612180824061a94296))).map Grid.toRows)
private def box17503_14_gram934_run8 : Option (Grid 11) := box17503_14_gram934_run8Rows.map Grid.ofRows
private theorem box17503_14_gram934_run8_eq : (box17503_14_gram934_run0.bind (run row17503Orientation.signs 7 0xa285a27172612180824061a94296)) = box17503_14_gram934_run8 := by decide +kernel

private theorem box17503_14_gram934_run : box17503_14_gram933_left.bind (run row17503Orientation.signs 15 0xa285a27172612180824061a9429692a14281a671218061a984a1a67121a0) = box17503_14_gram934_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa285a27172612180824061a9429692a14281a671218061a984a1a67121a0 box17503_14_gram934_run0_eq (box17503_14_gram934_run8_eq)

def box17503_14_gram934 : Tree 11 := .close 15 0xa285a27172612180824061a9429692a14281a671218061a984a1a67121a0
private theorem box17503_14_gram934_checked : box17503_14_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram933_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram934_run (by decide +kernel)

private def box17503_14_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram933_right.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8a09891a4718387a140a1a081a371a941))).map Grid.toRows)
private def box17503_14_gram935_run0 : Option (Grid 11) := box17503_14_gram935_run0Rows.map Grid.ofRows
private theorem box17503_14_gram935_run0_eq : (box17503_14_gram933_right.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8a09891a4718387a140a1a081a371a941)) = box17503_14_gram935_run0 := by decide +kernel

private def box17503_14_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram935_run0.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8))).map Grid.toRows)
private def box17503_14_gram935_run8 : Option (Grid 11) := box17503_14_gram935_run8Rows.map Grid.ofRows
private theorem box17503_14_gram935_run8_eq : (box17503_14_gram935_run0.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8)) = box17503_14_gram935_run8 := by decide +kernel

private def box17503_14_gram935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram935_run8.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671))).map Grid.toRows)
private def box17503_14_gram935_run16 : Option (Grid 11) := box17503_14_gram935_run16Rows.map Grid.ofRows
private theorem box17503_14_gram935_run16_eq : (box17503_14_gram935_run8.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671)) = box17503_14_gram935_run16 := by decide +kernel

private def box17503_14_gram935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram935_run16.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a1))).map Grid.toRows)
private def box17503_14_gram935_run24 : Option (Grid 11) := box17503_14_gram935_run24Rows.map Grid.ofRows
private theorem box17503_14_gram935_run24_eq : (box17503_14_gram935_run16.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a1)) = box17503_14_gram935_run24 := by decide +kernel

private def box17503_14_gram935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram935_run24.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a098))).map Grid.toRows)
private def box17503_14_gram935_run32 : Option (Grid 11) := box17503_14_gram935_run32Rows.map Grid.ofRows
private theorem box17503_14_gram935_run32_eq : (box17503_14_gram935_run24.bind (run row17503Orientation.signs 8 0xa052a271726172512180824084a981a95198a098)) = box17503_14_gram935_run32 := by decide +kernel

private def box17503_14_gram935_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram935_run32.bind (run row17503Orientation.signs 2 0xa052a271))).map Grid.toRows)
private def box17503_14_gram935_run40 : Option (Grid 11) := box17503_14_gram935_run40Rows.map Grid.ofRows
private theorem box17503_14_gram935_run40_eq : (box17503_14_gram935_run32.bind (run row17503Orientation.signs 2 0xa052a271)) = box17503_14_gram935_run40 := by decide +kernel

private theorem box17503_14_gram935_run : box17503_14_gram933_right.bind (run row17503Orientation.signs 42 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8a09891a4718387a140a1a081a371a941) = box17503_14_gram935_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8a09891a4718387a140a1a081a371a941 box17503_14_gram935_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8 box17503_14_gram935_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671 box17503_14_gram935_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a1 box17503_14_gram935_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa052a271726172512180824084a981a95198a098 box17503_14_gram935_run32_eq (box17503_14_gram935_run40_eq)))))

def box17503_14_gram935 : Tree 11 := .close 42 0xa052a271726172512180824084a981a95198a0984296a1946194508495a354a364a154a192a142a190a18491a39143919381a671a94142a021a061a975a853a891a851a8a09891a4718387a140a1a081a371a941
private theorem box17503_14_gram935_checked : box17503_14_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram933_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram935_run (by decide +kernel)

def box17503_14_gram933 : Tree 11 := .split 18 0x619464a9a980a098a69742a0a98061a9a098a980a398a09897819381a081908140818031 1 10 (114367572421611) box17503_14_gram934 box17503_14_gram935
private theorem box17503_14_gram933_checked : box17503_14_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram932_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram933_run box17503_14_gram933_left_eq box17503_14_gram933_right_eq box17503_14_gram934_checked box17503_14_gram935_checked

private def box17503_14_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram932_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram936_run0 : Option (Grid 11) := box17503_14_gram936_run0Rows.map Grid.ofRows
private theorem box17503_14_gram936_run0_eq : (box17503_14_gram932_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram936_run0 := by decide +kernel

private theorem box17503_14_gram936_run : box17503_14_gram932_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram936_run0 :=
  box17503_14_gram936_run0_eq

def box17503_14_gram936 : Tree 11 := .close 1 0x91a8
private theorem box17503_14_gram936_checked : box17503_14_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram932_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram936_run (by decide +kernel)

def box17503_14_gram932 : Tree 11 := .split 4 0x903191a8718387a1 1 8 (128795131357800) box17503_14_gram933 box17503_14_gram936
private theorem box17503_14_gram932_checked : box17503_14_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram931_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram932_run box17503_14_gram932_left_eq box17503_14_gram932_right_eq box17503_14_gram933_checked box17503_14_gram936_checked

private def box17503_14_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram931_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram937_run0 : Option (Grid 11) := box17503_14_gram937_run0Rows.map Grid.ofRows
private theorem box17503_14_gram937_run0_eq : (box17503_14_gram931_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram937_run0 := by decide +kernel

private theorem box17503_14_gram937_run : box17503_14_gram931_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram937_run0 :=
  box17503_14_gram937_run0_eq

private def box17503_14_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram937_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram937_left : Option (Grid 11) := box17503_14_gram937_leftRows.map Grid.ofRows
private theorem box17503_14_gram937_left_eq : splitChild? row17503Orientation.signs box17503_14_gram937_run0 0 0 1 8 (128795131357800) false = box17503_14_gram937_left := by decide +kernel

private def box17503_14_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram937_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram937_right : Option (Grid 11) := box17503_14_gram937_rightRows.map Grid.ofRows
private theorem box17503_14_gram937_right_eq : splitChild? row17503Orientation.signs box17503_14_gram937_run0 0 0 1 8 (128795131357800) true = box17503_14_gram937_right := by decide +kernel

private def box17503_14_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram937_left.bind (run row17503Orientation.signs 8 0x90a14381a041908384a1a9819381a08140818031))).map Grid.toRows)
private def box17503_14_gram938_run0 : Option (Grid 11) := box17503_14_gram938_run0Rows.map Grid.ofRows
private theorem box17503_14_gram938_run0_eq : (box17503_14_gram937_left.bind (run row17503Orientation.signs 8 0x90a14381a041908384a1a9819381a08140818031)) = box17503_14_gram938_run0 := by decide +kernel

private def box17503_14_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram938_run0.bind (run row17503Orientation.signs 2 0x90a14381))).map Grid.toRows)
private def box17503_14_gram938_run8 : Option (Grid 11) := box17503_14_gram938_run8Rows.map Grid.ofRows
private theorem box17503_14_gram938_run8_eq : (box17503_14_gram938_run0.bind (run row17503Orientation.signs 2 0x90a14381)) = box17503_14_gram938_run8 := by decide +kernel

private theorem box17503_14_gram938_run : box17503_14_gram937_left.bind (run row17503Orientation.signs 10 0x90a14381a041908384a1a9819381a08140818031) = box17503_14_gram938_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90a14381a041908384a1a9819381a08140818031 box17503_14_gram938_run0_eq (box17503_14_gram938_run8_eq)

private def box17503_14_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram938_run8 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram938_left : Option (Grid 11) := box17503_14_gram938_leftRows.map Grid.ofRows
private theorem box17503_14_gram938_left_eq : splitChild? row17503Orientation.signs box17503_14_gram938_run8 0 0 1 10 (114367572421611) false = box17503_14_gram938_left := by decide +kernel

private def box17503_14_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram938_run8 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram938_right : Option (Grid 11) := box17503_14_gram938_rightRows.map Grid.ofRows
private theorem box17503_14_gram938_right_eq : splitChild? row17503Orientation.signs box17503_14_gram938_run8 0 0 1 10 (114367572421611) true = box17503_14_gram938_right := by decide +kernel

private def box17503_14_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram938_left.bind (run row17503Orientation.signs 4 0xa38553a884a1a041))).map Grid.toRows)
private def box17503_14_gram939_run0 : Option (Grid 11) := box17503_14_gram939_run0Rows.map Grid.ofRows
private theorem box17503_14_gram939_run0_eq : (box17503_14_gram938_left.bind (run row17503Orientation.signs 4 0xa38553a884a1a041)) = box17503_14_gram939_run0 := by decide +kernel

private theorem box17503_14_gram939_run : box17503_14_gram938_left.bind (run row17503Orientation.signs 4 0xa38553a884a1a041) = box17503_14_gram939_run0 :=
  box17503_14_gram939_run0_eq

private def box17503_14_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram939_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram939_left : Option (Grid 11) := box17503_14_gram939_leftRows.map Grid.ofRows
private theorem box17503_14_gram939_left_eq : splitChild? row17503Orientation.signs box17503_14_gram939_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram939_left := by decide +kernel

private def box17503_14_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram939_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram939_right : Option (Grid 11) := box17503_14_gram939_rightRows.map Grid.ofRows
private theorem box17503_14_gram939_right_eq : splitChild? row17503Orientation.signs box17503_14_gram939_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram939_right := by decide +kernel

private def box17503_14_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram939_left.bind (run row17503Orientation.signs 8 0x53a8a38574a195a87483718387a1a381))).map Grid.toRows)
private def box17503_14_gram940_run0 : Option (Grid 11) := box17503_14_gram940_run0Rows.map Grid.ofRows
private theorem box17503_14_gram940_run0_eq : (box17503_14_gram939_left.bind (run row17503Orientation.signs 8 0x53a8a38574a195a87483718387a1a381)) = box17503_14_gram940_run0 := by decide +kernel

private theorem box17503_14_gram940_run : box17503_14_gram939_left.bind (run row17503Orientation.signs 8 0x53a8a38574a195a87483718387a1a381) = box17503_14_gram940_run0 :=
  box17503_14_gram940_run0_eq

private def box17503_14_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram940_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram940_left : Option (Grid 11) := box17503_14_gram940_leftRows.map Grid.ofRows
private theorem box17503_14_gram940_left_eq : splitChild? row17503Orientation.signs box17503_14_gram940_run0 0 0 1 8 (116816701597386) false = box17503_14_gram940_left := by decide +kernel

private def box17503_14_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram940_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram940_right : Option (Grid 11) := box17503_14_gram940_rightRows.map Grid.ofRows
private theorem box17503_14_gram940_right_eq : splitChild? row17503Orientation.signs box17503_14_gram940_run0 0 0 1 8 (116816701597386) true = box17503_14_gram940_right := by decide +kernel

private def box17503_14_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram940_left.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580218051a850a85183a081908140818031))).map Grid.toRows)
private def box17503_14_gram941_run0 : Option (Grid 11) := box17503_14_gram941_run0Rows.map Grid.ofRows
private theorem box17503_14_gram941_run0_eq : (box17503_14_gram940_left.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580218051a850a85183a081908140818031)) = box17503_14_gram941_run0 := by decide +kernel

private def box17503_14_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram941_run0.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580))).map Grid.toRows)
private def box17503_14_gram941_run8 : Option (Grid 11) := box17503_14_gram941_run8Rows.map Grid.ofRows
private theorem box17503_14_gram941_run8_eq : (box17503_14_gram941_run0.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580)) = box17503_14_gram941_run8 := by decide +kernel

private def box17503_14_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram941_run8.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a285))).map Grid.toRows)
private def box17503_14_gram941_run16 : Option (Grid 11) := box17503_14_gram941_run16Rows.map Grid.ofRows
private theorem box17503_14_gram941_run16_eq : (box17503_14_gram941_run8.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a285)) = box17503_14_gram941_run16 := by decide +kernel

private def box17503_14_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram941_run16.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a1))).map Grid.toRows)
private def box17503_14_gram941_run24 : Option (Grid 11) := box17503_14_gram941_run24Rows.map Grid.ofRows
private theorem box17503_14_gram941_run24_eq : (box17503_14_gram941_run16.bind (run row17503Orientation.signs 8 0x86428690428082408420427682a5a28590a28692605292a1)) = box17503_14_gram941_run24 := by decide +kernel

private def box17503_14_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram941_run24.bind (run row17503Orientation.signs 4 0x8642869042808240))).map Grid.toRows)
private def box17503_14_gram941_run32 : Option (Grid 11) := box17503_14_gram941_run32Rows.map Grid.ofRows
private theorem box17503_14_gram941_run32_eq : (box17503_14_gram941_run24.bind (run row17503Orientation.signs 4 0x8642869042808240)) = box17503_14_gram941_run32 := by decide +kernel

private theorem box17503_14_gram941_run : box17503_14_gram940_left.bind (run row17503Orientation.signs 36 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580218051a850a85183a081908140818031) = box17503_14_gram941_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580218051a850a85183a081908140818031 box17503_14_gram941_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580 box17503_14_gram941_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a285 box17503_14_gram941_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x86428690428082408420427682a5a28590a28692605292a1 box17503_14_gram941_run24_eq (box17503_14_gram941_run32_eq))))

def box17503_14_gram941 : Tree 11 := .close 36 0x86428690428082408420427682a5a28590a28692605292a172a182a04280218064a9729682a5a2856592905292a1a25182a042a0a9809580218051a850a85183a081908140818031
private theorem box17503_14_gram941_checked : box17503_14_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram940_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram941_run (by decide +kernel)

private def box17503_14_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram940_right.bind (run row17503Orientation.signs 8 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184718387a184a140a1a081908140818031))).map Grid.toRows)
private def box17503_14_gram942_run0 : Option (Grid 11) := box17503_14_gram942_run0Rows.map Grid.ofRows
private theorem box17503_14_gram942_run0_eq : (box17503_14_gram940_right.bind (run row17503Orientation.signs 8 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184718387a184a140a1a081908140818031)) = box17503_14_gram942_run0 := by decide +kernel

private def box17503_14_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram942_run0.bind (run row17503Orientation.signs 8 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184))).map Grid.toRows)
private def box17503_14_gram942_run8 : Option (Grid 11) := box17503_14_gram942_run8Rows.map Grid.ofRows
private theorem box17503_14_gram942_run8_eq : (box17503_14_gram942_run0.bind (run row17503Orientation.signs 8 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184)) = box17503_14_gram942_run8 := by decide +kernel

private def box17503_14_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram942_run8.bind (run row17503Orientation.signs 8 0x82a5a285a2717261218082406120729642966194605292a14280))).map Grid.toRows)
private def box17503_14_gram942_run16 : Option (Grid 11) := box17503_14_gram942_run16Rows.map Grid.ofRows
private theorem box17503_14_gram942_run16_eq : (box17503_14_gram942_run8.bind (run row17503Orientation.signs 8 0x82a5a285a2717261218082406120729642966194605292a14280)) = box17503_14_gram942_run16 := by decide +kernel

private def box17503_14_gram942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram942_run16.bind (run row17503Orientation.signs 5 0x82a5a285a27172612180))).map Grid.toRows)
private def box17503_14_gram942_run24 : Option (Grid 11) := box17503_14_gram942_run24Rows.map Grid.ofRows
private theorem box17503_14_gram942_run24_eq : (box17503_14_gram942_run16.bind (run row17503Orientation.signs 5 0x82a5a285a27172612180)) = box17503_14_gram942_run24 := by decide +kernel

private theorem box17503_14_gram942_run : box17503_14_gram940_right.bind (run row17503Orientation.signs 29 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184718387a184a140a1a081908140818031) = box17503_14_gram942_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184718387a184a140a1a081908140818031 box17503_14_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184 box17503_14_gram942_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x82a5a285a2717261218082406120729642966194605292a14280 box17503_14_gram942_run16_eq (box17503_14_gram942_run24_eq)))

def box17503_14_gram942 : Tree 11 := .close 29 0x82a5a285a2717261218082406120729642966194605292a14280218064a950a8408142a021a0a9809184718387a184a140a1a081908140818031
private theorem box17503_14_gram942_checked : box17503_14_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram940_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram942_run (by decide +kernel)

def box17503_14_gram940 : Tree 11 := .split 8 0x53a8a38574a195a87483718387a1a381 1 8 (116816701597386) box17503_14_gram941 box17503_14_gram942
private theorem box17503_14_gram940_checked : box17503_14_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram939_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram940_run box17503_14_gram940_left_eq box17503_14_gram940_right_eq box17503_14_gram941_checked box17503_14_gram942_checked

private def box17503_14_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram939_right.bind (run row17503Orientation.signs 3 0x518353a8a381))).map Grid.toRows)
private def box17503_14_gram943_run0 : Option (Grid 11) := box17503_14_gram943_run0Rows.map Grid.ofRows
private theorem box17503_14_gram943_run0_eq : (box17503_14_gram939_right.bind (run row17503Orientation.signs 3 0x518353a8a381)) = box17503_14_gram943_run0 := by decide +kernel

private theorem box17503_14_gram943_run : box17503_14_gram939_right.bind (run row17503Orientation.signs 3 0x518353a8a381) = box17503_14_gram943_run0 :=
  box17503_14_gram943_run0_eq

private def box17503_14_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram943_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram943_left : Option (Grid 11) := box17503_14_gram943_leftRows.map Grid.ofRows
private theorem box17503_14_gram943_left_eq : splitChild? row17503Orientation.signs box17503_14_gram943_run0 0 0 1 8 (116816701597386) false = box17503_14_gram943_left := by decide +kernel

private def box17503_14_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram943_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram943_right : Option (Grid 11) := box17503_14_gram943_rightRows.map Grid.ofRows
private theorem box17503_14_gram943_right_eq : splitChild? row17503Orientation.signs box17503_14_gram943_run0 0 0 1 8 (116816701597386) true = box17503_14_gram943_right := by decide +kernel

private def box17503_14_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram943_left.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a980218051a850a884a174a17481a08190818031))).map Grid.toRows)
private def box17503_14_gram944_run0 : Option (Grid 11) := box17503_14_gram944_run0Rows.map Grid.ofRows
private theorem box17503_14_gram944_run0_eq : (box17503_14_gram943_left.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a980218051a850a884a174a17481a08190818031)) = box17503_14_gram944_run0 := by decide +kernel

private def box17503_14_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram944_run0.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a9802180))).map Grid.toRows)
private def box17503_14_gram944_run8 : Option (Grid 11) := box17503_14_gram944_run8Rows.map Grid.ofRows
private theorem box17503_14_gram944_run8_eq : (box17503_14_gram944_run0.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a9802180)) = box17503_14_gram944_run8 := by decide +kernel

private def box17503_14_gram944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram944_run8.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285))).map Grid.toRows)
private def box17503_14_gram944_run16 : Option (Grid 11) := box17503_14_gram944_run16Rows.map Grid.ofRows
private theorem box17503_14_gram944_run16_eq : (box17503_14_gram944_run8.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285)) = box17503_14_gram944_run16 := by decide +kernel

private def box17503_14_gram944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram944_run16.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a1))).map Grid.toRows)
private def box17503_14_gram944_run24 : Option (Grid 11) := box17503_14_gram944_run24Rows.map Grid.ofRows
private theorem box17503_14_gram944_run24_eq : (box17503_14_gram944_run16.bind (run row17503Orientation.signs 8 0xa2717261218082406130427682a5a2856194608491a2869292a1)) = box17503_14_gram944_run24 := by decide +kernel

private def box17503_14_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram944_run24.bind (run row17503Orientation.signs 5 0xa2717261218082406130))).map Grid.toRows)
private def box17503_14_gram944_run32 : Option (Grid 11) := box17503_14_gram944_run32Rows.map Grid.ofRows
private theorem box17503_14_gram944_run32_eq : (box17503_14_gram944_run24.bind (run row17503Orientation.signs 5 0xa2717261218082406130)) = box17503_14_gram944_run32 := by decide +kernel

private theorem box17503_14_gram944_run : box17503_14_gram943_left.bind (run row17503Orientation.signs 37 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a980218051a850a884a174a17481a08190818031) = box17503_14_gram944_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a980218051a850a884a174a17481a08190818031 box17503_14_gram944_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a9802180 box17503_14_gram944_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285 box17503_14_gram944_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa2717261218082406130427682a5a2856194608491a2869292a1 box17503_14_gram944_run24_eq (box17503_14_gram944_run32_eq))))

def box17503_14_gram944 : Tree 11 := .close 37 0xa2717261218082406130427682a5a2856194608491a2869292a172a142a182a064802180729682a5a285605292a14081a25182a042a0a980218051a850a884a174a17481a08190818031
private theorem box17503_14_gram944_checked : box17503_14_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram943_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram944_run (by decide +kernel)

private def box17503_14_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram943_right.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8718387a184a174a17481a08190818031))).map Grid.toRows)
private def box17503_14_gram945_run0 : Option (Grid 11) := box17503_14_gram945_run0Rows.map Grid.ofRows
private theorem box17503_14_gram945_run0_eq : (box17503_14_gram943_right.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8718387a184a174a17481a08190818031)) = box17503_14_gram945_run0 := by decide +kernel

private def box17503_14_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram945_run0.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8))).map Grid.toRows)
private def box17503_14_gram945_run8 : Option (Grid 11) := box17503_14_gram945_run8Rows.map Grid.ofRows
private theorem box17503_14_gram945_run8_eq : (box17503_14_gram945_run0.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8)) = box17503_14_gram945_run8 := by decide +kernel

private def box17503_14_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram945_run8.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a251))).map Grid.toRows)
private def box17503_14_gram945_run16 : Option (Grid 11) := box17503_14_gram945_run16Rows.map Grid.ofRows
private theorem box17503_14_gram945_run16_eq : (box17503_14_gram945_run8.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a251)) = box17503_14_gram945_run16 := by decide +kernel

private def box17503_14_gram945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram945_run16.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a06480))).map Grid.toRows)
private def box17503_14_gram945_run24 : Option (Grid 11) := box17503_14_gram945_run24Rows.map Grid.ofRows
private theorem box17503_14_gram945_run24_eq : (box17503_14_gram945_run16.bind (run row17503Orientation.signs 8 0x217661946482615272a16480428021804276a285869292a172a182a06480)) = box17503_14_gram945_run24 := by decide +kernel

private def box17503_14_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram945_run24.bind (run row17503Orientation.signs 7 0x217661946482615272a164804280))).map Grid.toRows)
private def box17503_14_gram945_run32 : Option (Grid 11) := box17503_14_gram945_run32Rows.map Grid.ofRows
private theorem box17503_14_gram945_run32_eq : (box17503_14_gram945_run24.bind (run row17503Orientation.signs 7 0x217661946482615272a164804280)) = box17503_14_gram945_run32 := by decide +kernel

private theorem box17503_14_gram945_run : box17503_14_gram943_right.bind (run row17503Orientation.signs 39 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8718387a184a174a17481a08190818031) = box17503_14_gram945_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8718387a184a174a17481a08190818031 box17503_14_gram945_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8 box17503_14_gram945_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a251 box17503_14_gram945_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x217661946482615272a16480428021804276a285869292a172a182a06480 box17503_14_gram945_run24_eq (box17503_14_gram945_run32_eq))))

def box17503_14_gram945 : Tree 11 := .close 39 0x217661946482615272a16480428021804276a285869292a172a182a064802180729682a5a285605292a14081a25182a042a0a9802180215091a851a850a8718387a184a174a17481a08190818031
private theorem box17503_14_gram945_checked : box17503_14_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram943_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram945_run (by decide +kernel)

def box17503_14_gram943 : Tree 11 := .split 3 0x518353a8a381 1 8 (116816701597386) box17503_14_gram944 box17503_14_gram945
private theorem box17503_14_gram943_checked : box17503_14_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram939_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram943_run box17503_14_gram943_left_eq box17503_14_gram943_right_eq box17503_14_gram944_checked box17503_14_gram945_checked

def box17503_14_gram939 : Tree 11 := .split 4 0xa38553a884a1a041 8 10 (-163680793849423) box17503_14_gram940 box17503_14_gram943
private theorem box17503_14_gram939_checked : box17503_14_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram938_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram939_run box17503_14_gram939_left_eq box17503_14_gram939_right_eq box17503_14_gram940_checked box17503_14_gram943_checked

private def box17503_14_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram938_right.bind (run row17503Orientation.signs 8 0x74a1908191a891a47483718387a184a1))).map Grid.toRows)
private def box17503_14_gram946_run0 : Option (Grid 11) := box17503_14_gram946_run0Rows.map Grid.ofRows
private theorem box17503_14_gram946_run0_eq : (box17503_14_gram938_right.bind (run row17503Orientation.signs 8 0x74a1908191a891a47483718387a184a1)) = box17503_14_gram946_run0 := by decide +kernel

private theorem box17503_14_gram946_run : box17503_14_gram938_right.bind (run row17503Orientation.signs 8 0x74a1908191a891a47483718387a184a1) = box17503_14_gram946_run0 :=
  box17503_14_gram946_run0_eq

private def box17503_14_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram946_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram946_left : Option (Grid 11) := box17503_14_gram946_leftRows.map Grid.ofRows
private theorem box17503_14_gram946_left_eq : splitChild? row17503Orientation.signs box17503_14_gram946_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram946_left := by decide +kernel

private def box17503_14_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram946_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram946_right : Option (Grid 11) := box17503_14_gram946_rightRows.map Grid.ofRows
private theorem box17503_14_gram946_right_eq : splitChild? row17503Orientation.signs box17503_14_gram946_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram946_right := by decide +kernel

private def box17503_14_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram946_left.bind (run row17503Orientation.signs 8 0xa385619442a021a064a961a9a098a94195a853a891a8718387a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram947_run0 : Option (Grid 11) := box17503_14_gram947_run0Rows.map Grid.ofRows
private theorem box17503_14_gram947_run0_eq : (box17503_14_gram946_left.bind (run row17503Orientation.signs 8 0xa385619442a021a064a961a9a098a94195a853a891a8718387a184a1a381a081)) = box17503_14_gram947_run0 := by decide +kernel

private def box17503_14_gram947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram947_run0.bind (run row17503Orientation.signs 8 0xa385619442a021a064a961a9a098a941))).map Grid.toRows)
private def box17503_14_gram947_run8 : Option (Grid 11) := box17503_14_gram947_run8Rows.map Grid.ofRows
private theorem box17503_14_gram947_run8_eq : (box17503_14_gram947_run0.bind (run row17503Orientation.signs 8 0xa385619442a021a064a961a9a098a941)) = box17503_14_gram947_run8 := by decide +kernel

private theorem box17503_14_gram947_run : box17503_14_gram946_left.bind (run row17503Orientation.signs 16 0xa385619442a021a064a961a9a098a94195a853a891a8718387a184a1a381a081) = box17503_14_gram947_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa385619442a021a064a961a9a098a94195a853a891a8718387a184a1a381a081 box17503_14_gram947_run0_eq (box17503_14_gram947_run8_eq)

private def box17503_14_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram947_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram947_left : Option (Grid 11) := box17503_14_gram947_leftRows.map Grid.ofRows
private theorem box17503_14_gram947_left_eq : splitChild? row17503Orientation.signs box17503_14_gram947_run8 0 0 1 8 (116816701597386) false = box17503_14_gram947_left := by decide +kernel

private def box17503_14_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram947_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram947_right : Option (Grid 11) := box17503_14_gram947_rightRows.map Grid.ofRows
private theorem box17503_14_gram947_right_eq : splitChild? row17503Orientation.signs box17503_14_gram947_run8 0 0 1 8 (116816701597386) true = box17503_14_gram947_right := by decide +kernel

private def box17503_14_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram947_left.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824051a85198429695a392a1a38193814281408180312180))).map Grid.toRows)
private def box17503_14_gram948_run0 : Option (Grid 11) := box17503_14_gram948_run0Rows.map Grid.ofRows
private theorem box17503_14_gram948_run0_eq : (box17503_14_gram947_left.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824051a85198429695a392a1a38193814281408180312180)) = box17503_14_gram948_run0 := by decide +kernel

private def box17503_14_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram948_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824051a851984296))).map Grid.toRows)
private def box17503_14_gram948_run8 : Option (Grid 11) := box17503_14_gram948_run8Rows.map Grid.ofRows
private theorem box17503_14_gram948_run8_eq : (box17503_14_gram948_run0.bind (run row17503Orientation.signs 8 0xa852a2717261a2512180824051a851984296)) = box17503_14_gram948_run8 := by decide +kernel

private def box17503_14_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram948_run8.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_14_gram948_run16 : Option (Grid 11) := box17503_14_gram948_run16Rows.map Grid.ofRows
private theorem box17503_14_gram948_run16_eq : (box17503_14_gram948_run8.bind (run row17503Orientation.signs 1 0xa852)) = box17503_14_gram948_run16 := by decide +kernel

private theorem box17503_14_gram948_run : box17503_14_gram947_left.bind (run row17503Orientation.signs 17 0xa852a2717261a2512180824051a85198429695a392a1a38193814281408180312180) = box17503_14_gram948_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa852a2717261a2512180824051a85198429695a392a1a38193814281408180312180 box17503_14_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a2717261a2512180824051a851984296 box17503_14_gram948_run8_eq (box17503_14_gram948_run16_eq))

def box17503_14_gram948 : Tree 11 := .close 17 0xa852a2717261a2512180824051a85198429695a392a1a38193814281408180312180
private theorem box17503_14_gram948_checked : box17503_14_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram947_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram948_run (by decide +kernel)

private def box17503_14_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram947_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180215061a991a851a850a85198a09895a3718387a1a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram949_run0 : Option (Grid 11) := box17503_14_gram949_run0Rows.map Grid.ofRows
private theorem box17503_14_gram949_run0_eq : (box17503_14_gram947_right.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180215061a991a851a850a85198a09895a3718387a1a3819381a08190818031)) = box17503_14_gram949_run0 := by decide +kernel

private def box17503_14_gram949_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram949_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180215061a991a851a850a85198a098))).map Grid.toRows)
private def box17503_14_gram949_run8 : Option (Grid 11) := box17503_14_gram949_run8Rows.map Grid.ofRows
private theorem box17503_14_gram949_run8_eq : (box17503_14_gram949_run0.bind (run row17503Orientation.signs 8 0x21a5517275a1a27172612180215061a991a851a850a85198a098)) = box17503_14_gram949_run8 := by decide +kernel

private def box17503_14_gram949_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram949_run8.bind (run row17503Orientation.signs 5 0x21a5517275a1a2717261))).map Grid.toRows)
private def box17503_14_gram949_run16 : Option (Grid 11) := box17503_14_gram949_run16Rows.map Grid.ofRows
private theorem box17503_14_gram949_run16_eq : (box17503_14_gram949_run8.bind (run row17503Orientation.signs 5 0x21a5517275a1a2717261)) = box17503_14_gram949_run16 := by decide +kernel

private theorem box17503_14_gram949_run : box17503_14_gram947_right.bind (run row17503Orientation.signs 21 0x21a5517275a1a27172612180215061a991a851a850a85198a09895a3718387a1a3819381a08190818031) = box17503_14_gram949_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a5517275a1a27172612180215061a991a851a850a85198a09895a3718387a1a3819381a08190818031 box17503_14_gram949_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a5517275a1a27172612180215061a991a851a850a85198a098 box17503_14_gram949_run8_eq (box17503_14_gram949_run16_eq))

def box17503_14_gram949 : Tree 11 := .close 21 0x21a5517275a1a27172612180215061a991a851a850a85198a09895a3718387a1a3819381a08190818031
private theorem box17503_14_gram949_checked : box17503_14_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram949_run (by decide +kernel)

def box17503_14_gram947 : Tree 11 := .split 16 0xa385619442a021a064a961a9a098a94195a853a891a8718387a184a1a381a081 1 8 (116816701597386) box17503_14_gram948 box17503_14_gram949
private theorem box17503_14_gram947_checked : box17503_14_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram946_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram947_run box17503_14_gram947_left_eq box17503_14_gram947_right_eq box17503_14_gram948_checked box17503_14_gram949_checked

private def box17503_14_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram946_right.bind (run row17503Orientation.signs 7 0x53a882a5a38595a853a8a285a381))).map Grid.toRows)
private def box17503_14_gram950_run0 : Option (Grid 11) := box17503_14_gram950_run0Rows.map Grid.ofRows
private theorem box17503_14_gram950_run0_eq : (box17503_14_gram946_right.bind (run row17503Orientation.signs 7 0x53a882a5a38595a853a8a285a381)) = box17503_14_gram950_run0 := by decide +kernel

private theorem box17503_14_gram950_run : box17503_14_gram946_right.bind (run row17503Orientation.signs 7 0x53a882a5a38595a853a8a285a381) = box17503_14_gram950_run0 :=
  box17503_14_gram950_run0_eq

private def box17503_14_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram950_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram950_left : Option (Grid 11) := box17503_14_gram950_leftRows.map Grid.ofRows
private theorem box17503_14_gram950_left_eq : splitChild? row17503Orientation.signs box17503_14_gram950_run0 0 0 1 8 (116816701597386) false = box17503_14_gram950_left := by decide +kernel

private def box17503_14_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram950_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram950_right : Option (Grid 11) := box17503_14_gram950_rightRows.map Grid.ofRows
private theorem box17503_14_gram950_right_eq : splitChild? row17503Orientation.signs box17503_14_gram950_run0 0 0 1 8 (116816701597386) true = box17503_14_gram950_right := by decide +kernel

private def box17503_14_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram950_left.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980218051a850a851839781a08190818031))).map Grid.toRows)
private def box17503_14_gram951_run0 : Option (Grid 11) := box17503_14_gram951_run0Rows.map Grid.ofRows
private theorem box17503_14_gram951_run0_eq : (box17503_14_gram950_left.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980218051a850a851839781a08190818031)) = box17503_14_gram951_run0 := by decide +kernel

private def box17503_14_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram951_run0.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980))).map Grid.toRows)
private def box17503_14_gram951_run8 : Option (Grid 11) := box17503_14_gram951_run8Rows.map Grid.ofRows
private theorem box17503_14_gram951_run8_eq : (box17503_14_gram951_run0.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980)) = box17503_14_gram951_run8 := by decide +kernel

private def box17503_14_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram951_run8.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285))).map Grid.toRows)
private def box17503_14_gram951_run16 : Option (Grid 11) := box17503_14_gram951_run16Rows.map Grid.ofRows
private theorem box17503_14_gram951_run16_eq : (box17503_14_gram951_run8.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285)) = box17503_14_gram951_run16 := by decide +kernel

private def box17503_14_gram951_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram951_run16.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a1))).map Grid.toRows)
private def box17503_14_gram951_run24 : Option (Grid 11) := box17503_14_gram951_run24Rows.map Grid.ofRows
private theorem box17503_14_gram951_run24_eq : (box17503_14_gram951_run16.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a1)) = box17503_14_gram951_run24 := by decide +kernel

private def box17503_14_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram951_run24.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120))).map Grid.toRows)
private def box17503_14_gram951_run32 : Option (Grid 11) := box17503_14_gram951_run32Rows.map Grid.ofRows
private theorem box17503_14_gram951_run32_eq : (box17503_14_gram951_run24.bind (run row17503Orientation.signs 8 0x864242a1a271726184902180824084206120)) = box17503_14_gram951_run32 := by decide +kernel

private def box17503_14_gram951_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram951_run32.bind (run row17503Orientation.signs 1 0x8642))).map Grid.toRows)
private def box17503_14_gram951_run40 : Option (Grid 11) := box17503_14_gram951_run40Rows.map Grid.ofRows
private theorem box17503_14_gram951_run40_eq : (box17503_14_gram951_run32.bind (run row17503Orientation.signs 1 0x8642)) = box17503_14_gram951_run40 := by decide +kernel

private theorem box17503_14_gram951_run : box17503_14_gram950_left.bind (run row17503Orientation.signs 41 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980218051a850a851839781a08190818031) = box17503_14_gram951_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980218051a850a851839781a08190818031 box17503_14_gram951_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980 box17503_14_gram951_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285 box17503_14_gram951_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a1 box17503_14_gram951_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x864242a1a271726184902180824084206120 box17503_14_gram951_run32_eq (box17503_14_gram951_run40_eq)))))

def box17503_14_gram951 : Tree 11 := .close 41 0x864242a1a271726184902180824084206120427682a5a285619491a290a2869292a172a182a0648042802180729682a5a285605292a14081a25182a042a08490a980218051a850a851839781a08190818031
private theorem box17503_14_gram951_checked : box17503_14_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram950_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram951_run (by decide +kernel)

private def box17503_14_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram950_right.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8718387a1a3819381a081908140818031))).map Grid.toRows)
private def box17503_14_gram952_run0 : Option (Grid 11) := box17503_14_gram952_run0Rows.map Grid.ofRows
private theorem box17503_14_gram952_run0_eq : (box17503_14_gram950_right.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8718387a1a3819381a081908140818031)) = box17503_14_gram952_run0 := by decide +kernel

private def box17503_14_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram952_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8))).map Grid.toRows)
private def box17503_14_gram952_run8 : Option (Grid 11) := box17503_14_gram952_run8Rows.map Grid.ofRows
private theorem box17503_14_gram952_run8_eq : (box17503_14_gram952_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8)) = box17503_14_gram952_run8 := by decide +kernel

private def box17503_14_gram952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram952_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a3))).map Grid.toRows)
private def box17503_14_gram952_run16 : Option (Grid 11) := box17503_14_gram952_run16Rows.map Grid.ofRows
private theorem box17503_14_gram952_run16_eq : (box17503_14_gram952_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a3)) = box17503_14_gram952_run16 := by decide +kernel

private def box17503_14_gram952_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram952_run16.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a1))).map Grid.toRows)
private def box17503_14_gram952_run24 : Option (Grid 11) := box17503_14_gram952_run24Rows.map Grid.ofRows
private theorem box17503_14_gram952_run24_eq : (box17503_14_gram952_run16.bind (run row17503Orientation.signs 8 0x8420427682a5a285a271725182313210729675a192a1)) = box17503_14_gram952_run24 := by decide +kernel

private def box17503_14_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram952_run24.bind (run row17503Orientation.signs 3 0x8420427682a5))).map Grid.toRows)
private def box17503_14_gram952_run32 : Option (Grid 11) := box17503_14_gram952_run32Rows.map Grid.ofRows
private theorem box17503_14_gram952_run32_eq : (box17503_14_gram952_run24.bind (run row17503Orientation.signs 3 0x8420427682a5)) = box17503_14_gram952_run32 := by decide +kernel

private theorem box17503_14_gram952_run : box17503_14_gram950_right.bind (run row17503Orientation.signs 35 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8718387a1a3819381a081908140818031) = box17503_14_gram952_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8718387a1a3819381a081908140818031 box17503_14_gram952_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8 box17503_14_gram952_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a3 box17503_14_gram952_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8420427682a5a285a271725182313210729675a192a1 box17503_14_gram952_run24_eq (box17503_14_gram952_run32_eq))))

def box17503_14_gram952 : Tree 11 := .close 35 0x8420427682a5a285a271725182313210729675a192a142a1a25142a08490218064a9519895a397a174a1a04121a0a98075a891a851a8718387a1a3819381a081908140818031
private theorem box17503_14_gram952_checked : box17503_14_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram950_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram952_run (by decide +kernel)

def box17503_14_gram950 : Tree 11 := .split 7 0x53a882a5a38595a853a8a285a381 1 8 (116816701597386) box17503_14_gram951 box17503_14_gram952
private theorem box17503_14_gram950_checked : box17503_14_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram946_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram950_run box17503_14_gram950_left_eq box17503_14_gram950_right_eq box17503_14_gram951_checked box17503_14_gram952_checked

def box17503_14_gram946 : Tree 11 := .split 8 0x74a1908191a891a47483718387a184a1 8 10 (-163680793849423) box17503_14_gram947 box17503_14_gram950
private theorem box17503_14_gram946_checked : box17503_14_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram938_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram946_run box17503_14_gram946_left_eq box17503_14_gram946_right_eq box17503_14_gram947_checked box17503_14_gram950_checked

def box17503_14_gram938 : Tree 11 := .split 10 0x90a14381a041908384a1a9819381a08140818031 1 10 (114367572421611) box17503_14_gram939 box17503_14_gram946
private theorem box17503_14_gram938_checked : box17503_14_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram937_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram938_run box17503_14_gram938_left_eq box17503_14_gram938_right_eq box17503_14_gram939_checked box17503_14_gram946_checked

private def box17503_14_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram937_right.bind (run row17503Orientation.signs 8 0x91a874837183908387a1938143818031))).map Grid.toRows)
private def box17503_14_gram953_run0 : Option (Grid 11) := box17503_14_gram953_run0Rows.map Grid.ofRows
private theorem box17503_14_gram953_run0_eq : (box17503_14_gram937_right.bind (run row17503Orientation.signs 8 0x91a874837183908387a1938143818031)) = box17503_14_gram953_run0 := by decide +kernel

private theorem box17503_14_gram953_run : box17503_14_gram937_right.bind (run row17503Orientation.signs 8 0x91a874837183908387a1938143818031) = box17503_14_gram953_run0 :=
  box17503_14_gram953_run0_eq

private def box17503_14_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram953_run0 0 0 1 10 (114367572421611) false).map Grid.toRows)
private def box17503_14_gram953_left : Option (Grid 11) := box17503_14_gram953_leftRows.map Grid.ofRows
private theorem box17503_14_gram953_left_eq : splitChild? row17503Orientation.signs box17503_14_gram953_run0 0 0 1 10 (114367572421611) false = box17503_14_gram953_left := by decide +kernel

private def box17503_14_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram953_run0 0 0 1 10 (114367572421611) true).map Grid.toRows)
private def box17503_14_gram953_right : Option (Grid 11) := box17503_14_gram953_rightRows.map Grid.ofRows
private theorem box17503_14_gram953_right_eq : splitChild? row17503Orientation.signs box17503_14_gram953_run0 0 0 1 10 (114367572421611) true = box17503_14_gram953_right := by decide +kernel

private def box17503_14_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram953_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_14_gram954_run0 : Option (Grid 11) := box17503_14_gram954_run0Rows.map Grid.ofRows
private theorem box17503_14_gram954_run0_eq : (box17503_14_gram953_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_14_gram954_run0 := by decide +kernel

private theorem box17503_14_gram954_run : box17503_14_gram953_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_14_gram954_run0 :=
  box17503_14_gram954_run0_eq

private def box17503_14_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram954_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram954_left : Option (Grid 11) := box17503_14_gram954_leftRows.map Grid.ofRows
private theorem box17503_14_gram954_left_eq : splitChild? row17503Orientation.signs box17503_14_gram954_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram954_left := by decide +kernel

private def box17503_14_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram954_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram954_right : Option (Grid 11) := box17503_14_gram954_rightRows.map Grid.ofRows
private theorem box17503_14_gram954_right_eq : splitChild? row17503Orientation.signs box17503_14_gram954_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram954_right := by decide +kernel

private def box17503_14_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram954_left.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a995a853a891a851a8718387a184a1a981))).map Grid.toRows)
private def box17503_14_gram955_run0 : Option (Grid 11) := box17503_14_gram955_run0Rows.map Grid.ofRows
private theorem box17503_14_gram955_run0_eq : (box17503_14_gram954_left.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a995a853a891a851a8718387a184a1a981)) = box17503_14_gram955_run0 := by decide +kernel

private def box17503_14_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram955_run0.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a9))).map Grid.toRows)
private def box17503_14_gram955_run8 : Option (Grid 11) := box17503_14_gram955_run8Rows.map Grid.ofRows
private theorem box17503_14_gram955_run8_eq : (box17503_14_gram955_run0.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a9)) = box17503_14_gram955_run8 := by decide +kernel

private def box17503_14_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram955_run8.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a6976194))).map Grid.toRows)
private def box17503_14_gram955_run16 : Option (Grid 11) := box17503_14_gram955_run16Rows.map Grid.ofRows
private theorem box17503_14_gram955_run16_eq : (box17503_14_gram955_run8.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a6976194)) = box17503_14_gram955_run16 := by decide +kernel

private def box17503_14_gram955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram955_run16.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031))).map Grid.toRows)
private def box17503_14_gram955_run24 : Option (Grid 11) := box17503_14_gram955_run24Rows.map Grid.ofRows
private theorem box17503_14_gram955_run24_eq : (box17503_14_gram955_run16.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031)) = box17503_14_gram955_run24 := by decide +kernel

private def box17503_14_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram955_run24.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a671))).map Grid.toRows)
private def box17503_14_gram955_run32 : Option (Grid 11) := box17503_14_gram955_run32Rows.map Grid.ofRows
private theorem box17503_14_gram955_run32_eq : (box17503_14_gram955_run24.bind (run row17503Orientation.signs 8 0x40854053506240a160816571869061a9a096907660846052a671)) = box17503_14_gram955_run32 := by decide +kernel

private def box17503_14_gram955_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram955_run32.bind (run row17503Orientation.signs 5 0x40854053506240a16081))).map Grid.toRows)
private def box17503_14_gram955_run40 : Option (Grid 11) := box17503_14_gram955_run40Rows.map Grid.ofRows
private theorem box17503_14_gram955_run40_eq : (box17503_14_gram955_run32.bind (run row17503Orientation.signs 5 0x40854053506240a16081)) = box17503_14_gram955_run40 := by decide +kernel

private theorem box17503_14_gram955_run : box17503_14_gram954_left.bind (run row17503Orientation.signs 45 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a995a853a891a851a8718387a184a1a981) = box17503_14_gram955_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a995a853a891a851a8718387a184a1a981 box17503_14_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a9 box17503_14_gram955_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a6976194 box17503_14_gram955_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031 box17503_14_gram955_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x40854053506240a160816571869061a9a096907660846052a671 box17503_14_gram955_run32_eq (box17503_14_gram955_run40_eq)))))

def box17503_14_gram955 : Tree 11 := .close 45 0x40854053506240a160816571869061a9a096907660846052a6718671657161a9508475a154a1a6719031403161a993a853a8a3985198a697619495a397a193814381a371a941703164a995a853a891a851a8718387a184a1a981
private theorem box17503_14_gram955_checked : box17503_14_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram954_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram955_run (by decide +kernel)

private def box17503_14_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram954_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_14_gram956_run0 : Option (Grid 11) := box17503_14_gram956_run0Rows.map Grid.ofRows
private theorem box17503_14_gram956_run0_eq : (box17503_14_gram954_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_14_gram956_run0 := by decide +kernel

private theorem box17503_14_gram956_run : box17503_14_gram954_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_14_gram956_run0 :=
  box17503_14_gram956_run0_eq

private def box17503_14_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram956_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram956_left : Option (Grid 11) := box17503_14_gram956_leftRows.map Grid.ofRows
private theorem box17503_14_gram956_left_eq : splitChild? row17503Orientation.signs box17503_14_gram956_run0 0 0 1 8 (140773561118213) false = box17503_14_gram956_left := by decide +kernel

private def box17503_14_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram956_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram956_right : Option (Grid 11) := box17503_14_gram956_rightRows.map Grid.ofRows
private theorem box17503_14_gram956_right_eq : splitChild? row17503Orientation.signs box17503_14_gram956_run0 0 0 1 8 (140773561118213) true = box17503_14_gram956_right := by decide +kernel

private def box17503_14_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram956_left.bind (run row17503Orientation.signs 8 0x518353a8a385a04151a89381a08140818031))).map Grid.toRows)
private def box17503_14_gram957_run0 : Option (Grid 11) := box17503_14_gram957_run0Rows.map Grid.ofRows
private theorem box17503_14_gram957_run0_eq : (box17503_14_gram956_left.bind (run row17503Orientation.signs 8 0x518353a8a385a04151a89381a08140818031)) = box17503_14_gram957_run0 := by decide +kernel

private def box17503_14_gram957_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram957_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_14_gram957_run8 : Option (Grid 11) := box17503_14_gram957_run8Rows.map Grid.ofRows
private theorem box17503_14_gram957_run8_eq : (box17503_14_gram957_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_14_gram957_run8 := by decide +kernel

private theorem box17503_14_gram957_run : box17503_14_gram956_left.bind (run row17503Orientation.signs 9 0x518353a8a385a04151a89381a08140818031) = box17503_14_gram957_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x518353a8a385a04151a89381a08140818031 box17503_14_gram957_run0_eq (box17503_14_gram957_run8_eq)

private def box17503_14_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram957_run8 0 0 1 10 (108203419743134) false).map Grid.toRows)
private def box17503_14_gram957_left : Option (Grid 11) := box17503_14_gram957_leftRows.map Grid.ofRows
private theorem box17503_14_gram957_left_eq : splitChild? row17503Orientation.signs box17503_14_gram957_run8 0 0 1 10 (108203419743134) false = box17503_14_gram957_left := by decide +kernel

private def box17503_14_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram957_run8 0 0 1 10 (108203419743134) true).map Grid.toRows)
private def box17503_14_gram957_right : Option (Grid 11) := box17503_14_gram957_rightRows.map Grid.ofRows
private theorem box17503_14_gram957_right_eq : splitChild? row17503Orientation.signs box17503_14_gram957_run8 0 0 1 10 (108203419743134) true = box17503_14_gram957_right := by decide +kernel

private def box17503_14_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram957_left.bind (run row17503Orientation.signs 8 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8729697a175a192a1a381a081a94121a0))).map Grid.toRows)
private def box17503_14_gram958_run0 : Option (Grid 11) := box17503_14_gram958_run0Rows.map Grid.ofRows
private theorem box17503_14_gram958_run0_eq : (box17503_14_gram957_left.bind (run row17503Orientation.signs 8 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8729697a175a192a1a381a081a94121a0)) = box17503_14_gram958_run0 := by decide +kernel

private def box17503_14_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram958_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8))).map Grid.toRows)
private def box17503_14_gram958_run8 : Option (Grid 11) := box17503_14_gram958_run8Rows.map Grid.ofRows
private theorem box17503_14_gram958_run8_eq : (box17503_14_gram958_run0.bind (run row17503Orientation.signs 8 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8)) = box17503_14_gram958_run8 := by decide +kernel

private def box17503_14_gram958_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram958_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512130321032a851a87296927682a5a28592a1))).map Grid.toRows)
private def box17503_14_gram958_run16 : Option (Grid 11) := box17503_14_gram958_run16Rows.map Grid.ofRows
private theorem box17503_14_gram958_run16_eq : (box17503_14_gram958_run8.bind (run row17503Orientation.signs 8 0x52a1a271a2512130321032a851a87296927682a5a28592a1)) = box17503_14_gram958_run16 := by decide +kernel

private def box17503_14_gram958_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram958_run16.bind (run row17503Orientation.signs 4 0x52a1a271a2512130))).map Grid.toRows)
private def box17503_14_gram958_run24 : Option (Grid 11) := box17503_14_gram958_run24Rows.map Grid.ofRows
private theorem box17503_14_gram958_run24_eq : (box17503_14_gram958_run16.bind (run row17503Orientation.signs 4 0x52a1a271a2512130)) = box17503_14_gram958_run24 := by decide +kernel

private theorem box17503_14_gram958_run : box17503_14_gram957_left.bind (run row17503Orientation.signs 28 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8729697a175a192a1a381a081a94121a0) = box17503_14_gram958_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8729697a175a192a1a381a081a94121a0 box17503_14_gram958_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8 box17503_14_gram958_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x52a1a271a2512130321032a851a87296927682a5a28592a1 box17503_14_gram958_run16_eq (box17503_14_gram958_run24_eq)))

def box17503_14_gram958 : Tree 11 := .close 28 0x52a1a271a2512130321032a851a87296927682a5a28592a1a271a251725182a02180512051a850a8729697a175a192a1a381a081a94121a0
private theorem box17503_14_gram958_checked : box17503_14_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram957_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram958_run (by decide +kernel)

private def box17503_14_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram957_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a8519891a495a3718387a184a1a381a081a941))).map Grid.toRows)
private def box17503_14_gram959_run0 : Option (Grid 11) := box17503_14_gram959_run0Rows.map Grid.ofRows
private theorem box17503_14_gram959_run0_eq : (box17503_14_gram957_right.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a8519891a495a3718387a184a1a381a081a941)) = box17503_14_gram959_run0 := by decide +kernel

private def box17503_14_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram959_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a85198))).map Grid.toRows)
private def box17503_14_gram959_run8 : Option (Grid 11) := box17503_14_gram959_run8Rows.map Grid.ofRows
private theorem box17503_14_gram959_run8_eq : (box17503_14_gram959_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a85198)) = box17503_14_gram959_run8 := by decide +kernel

private def box17503_14_gram959_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram959_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a1))).map Grid.toRows)
private def box17503_14_gram959_run16 : Option (Grid 11) := box17503_14_gram959_run16Rows.map Grid.ofRows
private theorem box17503_14_gram959_run16_eq : (box17503_14_gram959_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a1)) = box17503_14_gram959_run16 := by decide +kernel

private def box17503_14_gram959_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram959_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a251))).map Grid.toRows)
private def box17503_14_gram959_run24 : Option (Grid 11) := box17503_14_gram959_run24Rows.map Grid.ofRows
private theorem box17503_14_gram959_run24_eq : (box17503_14_gram959_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976292a1a271a251)) = box17503_14_gram959_run24 := by decide +kernel

private theorem box17503_14_gram959_run : box17503_14_gram957_right.bind (run row17503Orientation.signs 32 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a8519891a495a3718387a184a1a381a081a941) = box17503_14_gram959_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a8519891a495a3718387a184a1a381a081a941 box17503_14_gram959_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a85198 box17503_14_gram959_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a1 box17503_14_gram959_run16_eq (box17503_14_gram959_run24_eq)))

def box17503_14_gram959 : Tree 11 := .close 32 0x21a7219772969276976292a1a271a2517251218051a851987296954397a175a154a192a19381438121a091a851a8519891a495a3718387a184a1a381a081a941
private theorem box17503_14_gram959_checked : box17503_14_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram957_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram959_run (by decide +kernel)

def box17503_14_gram957 : Tree 11 := .split 9 0x518353a8a385a04151a89381a08140818031 1 10 (108203419743134) box17503_14_gram958 box17503_14_gram959
private theorem box17503_14_gram957_checked : box17503_14_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram956_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram957_run box17503_14_gram957_left_eq box17503_14_gram957_right_eq box17503_14_gram958_checked box17503_14_gram959_checked

private def box17503_14_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram956_right.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8a098718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_14_gram960_run0 : Option (Grid 11) := box17503_14_gram960_run0Rows.map Grid.ofRows
private theorem box17503_14_gram960_run0_eq : (box17503_14_gram956_right.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8a098718387a184a1a381a08190818031)) = box17503_14_gram960_run0 := by decide +kernel

private def box17503_14_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram960_run0.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8))).map Grid.toRows)
private def box17503_14_gram960_run8 : Option (Grid 11) := box17503_14_gram960_run8Rows.map Grid.ofRows
private theorem box17503_14_gram960_run8_eq : (box17503_14_gram960_run0.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8)) = box17503_14_gram960_run8 := by decide +kernel

private def box17503_14_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram960_run8.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a1))).map Grid.toRows)
private def box17503_14_gram960_run16 : Option (Grid 11) := box17503_14_gram960_run16Rows.map Grid.ofRows
private theorem box17503_14_gram960_run16_eq : (box17503_14_gram960_run8.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a1)) = box17503_14_gram960_run16 := by decide +kernel

private def box17503_14_gram960_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram960_run16.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a172513210))).map Grid.toRows)
private def box17503_14_gram960_run24 : Option (Grid 11) := box17503_14_gram960_run24Rows.map Grid.ofRows
private theorem box17503_14_gram960_run24_eq : (box17503_14_gram960_run16.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a172513210)) = box17503_14_gram960_run24 := by decide +kernel

private def box17503_14_gram960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram960_run24.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251))).map Grid.toRows)
private def box17503_14_gram960_run32 : Option (Grid 11) := box17503_14_gram960_run32Rows.map Grid.ofRows
private theorem box17503_14_gram960_run32_eq : (box17503_14_gram960_run24.bind (run row17503Orientation.signs 8 0x321032a921a992a69276a285824342a1a67172514251)) = box17503_14_gram960_run32 := by decide +kernel

private def box17503_14_gram960_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram960_run32.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_14_gram960_run40 : Option (Grid 11) := box17503_14_gram960_run40Rows.map Grid.ofRows
private theorem box17503_14_gram960_run40_eq : (box17503_14_gram960_run32.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_14_gram960_run40 := by decide +kernel

private theorem box17503_14_gram960_run : box17503_14_gram956_right.bind (run row17503Orientation.signs 43 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8a098718387a184a1a381a08190818031) = box17503_14_gram960_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8a098718387a184a1a381a08190818031 box17503_14_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8 box17503_14_gram960_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a1 box17503_14_gram960_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a172513210 box17503_14_gram960_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a992a69276a285824342a1a67172514251 box17503_14_gram960_run32_eq (box17503_14_gram960_run40_eq)))))

def box17503_14_gram960 : Tree 11 := .close 43 0x321032a921a992a69276a285824342a1a67172514251519842766194954375a154a17251321064a95198a697729695a397a175a174a192a193814381a94121a053a891a851a8a098718387a184a1a381a08190818031
private theorem box17503_14_gram960_checked : box17503_14_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram956_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram960_run (by decide +kernel)

def box17503_14_gram956 : Tree 11 := .split 1 0x95a8 1 8 (140773561118213) box17503_14_gram957 box17503_14_gram960
private theorem box17503_14_gram956_checked : box17503_14_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram954_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram956_run box17503_14_gram956_left_eq box17503_14_gram956_right_eq box17503_14_gram957_checked box17503_14_gram960_checked

def box17503_14_gram954 : Tree 11 := .split 1 0xa371 8 10 (-163680793849423) box17503_14_gram955 box17503_14_gram956
private theorem box17503_14_gram954_checked : box17503_14_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram953_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram954_run box17503_14_gram954_left_eq box17503_14_gram954_right_eq box17503_14_gram955_checked box17503_14_gram956_checked

private def box17503_14_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram953_right.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram961_run0 : Option (Grid 11) := box17503_14_gram961_run0Rows.map Grid.ofRows
private theorem box17503_14_gram961_run0_eq : (box17503_14_gram953_right.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081)) = box17503_14_gram961_run0 := by decide +kernel

private def box17503_14_gram961_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram961_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a9417031))).map Grid.toRows)
private def box17503_14_gram961_run8 : Option (Grid 11) := box17503_14_gram961_run8Rows.map Grid.ofRows
private theorem box17503_14_gram961_run8_eq : (box17503_14_gram961_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a9417031)) = box17503_14_gram961_run8 := by decide +kernel

private def box17503_14_gram961_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram961_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a697))).map Grid.toRows)
private def box17503_14_gram961_run16 : Option (Grid 11) := box17503_14_gram961_run16Rows.map Grid.ofRows
private theorem box17503_14_gram961_run16_eq : (box17503_14_gram961_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a697)) = box17503_14_gram961_run16 := by decide +kernel

private def box17503_14_gram961_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram961_run16.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a671519861945084))).map Grid.toRows)
private def box17503_14_gram961_run24 : Option (Grid 11) := box17503_14_gram961_run24Rows.map Grid.ofRows
private theorem box17503_14_gram961_run24_eq : (box17503_14_gram961_run16.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a975a1a671519861945084)) = box17503_14_gram961_run24 := by decide +kernel

private def box17503_14_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram961_run24.bind (run row17503Orientation.signs 2 0x61a9a671))).map Grid.toRows)
private def box17503_14_gram961_run32 : Option (Grid 11) := box17503_14_gram961_run32Rows.map Grid.ofRows
private theorem box17503_14_gram961_run32_eq : (box17503_14_gram961_run24.bind (run row17503Orientation.signs 2 0x61a9a671)) = box17503_14_gram961_run32 := by decide +kernel

private theorem box17503_14_gram961_run : box17503_14_gram953_right.bind (run row17503Orientation.signs 34 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081) = box17503_14_gram961_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081 box17503_14_gram961_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a9417031 box17503_14_gram961_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a697 box17503_14_gram961_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x61a9a67161a9a67161a975a1a671519861945084 box17503_14_gram961_run24_eq (box17503_14_gram961_run32_eq))))

private def box17503_14_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram961_run32 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram961_left : Option (Grid 11) := box17503_14_gram961_leftRows.map Grid.ofRows
private theorem box17503_14_gram961_left_eq : splitChild? row17503Orientation.signs box17503_14_gram961_run32 0 0 8 10 (-163680793849423) false = box17503_14_gram961_left := by decide +kernel

private def box17503_14_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram961_run32 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram961_right : Option (Grid 11) := box17503_14_gram961_rightRows.map Grid.ofRows
private theorem box17503_14_gram961_right_eq : splitChild? row17503Orientation.signs box17503_14_gram961_run32 0 0 8 10 (-163680793849423) true = box17503_14_gram961_right := by decide +kernel

private def box17503_14_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram961_left.bind (run row17503Orientation.signs 8 0x6052657161a960a991a851a890a850a8a098a981a081a671))).map Grid.toRows)
private def box17503_14_gram962_run0 : Option (Grid 11) := box17503_14_gram962_run0Rows.map Grid.ofRows
private theorem box17503_14_gram962_run0_eq : (box17503_14_gram961_left.bind (run row17503Orientation.signs 8 0x6052657161a960a991a851a890a850a8a098a981a081a671)) = box17503_14_gram962_run0 := by decide +kernel

private def box17503_14_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram962_run0.bind (run row17503Orientation.signs 4 0x6052657161a960a9))).map Grid.toRows)
private def box17503_14_gram962_run8 : Option (Grid 11) := box17503_14_gram962_run8Rows.map Grid.ofRows
private theorem box17503_14_gram962_run8_eq : (box17503_14_gram962_run0.bind (run row17503Orientation.signs 4 0x6052657161a960a9)) = box17503_14_gram962_run8 := by decide +kernel

private theorem box17503_14_gram962_run : box17503_14_gram961_left.bind (run row17503Orientation.signs 12 0x6052657161a960a991a851a890a850a8a098a981a081a671) = box17503_14_gram962_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x6052657161a960a991a851a890a850a8a098a981a081a671 box17503_14_gram962_run0_eq (box17503_14_gram962_run8_eq)

def box17503_14_gram962 : Tree 11 := .close 12 0x6052657161a960a991a851a890a850a8a098a981a081a671
private theorem box17503_14_gram962_checked : box17503_14_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram961_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram962_run (by decide +kernel)

private def box17503_14_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram961_right.bind (run row17503Orientation.signs 8 0x7651652121a061805160613065206310a21060a990a851985098a096907650626052657161a995a851a850a8a0986084a6718671))).map Grid.toRows)
private def box17503_14_gram963_run0 : Option (Grid 11) := box17503_14_gram963_run0Rows.map Grid.ofRows
private theorem box17503_14_gram963_run0_eq : (box17503_14_gram961_right.bind (run row17503Orientation.signs 8 0x7651652121a061805160613065206310a21060a990a851985098a096907650626052657161a995a851a850a8a0986084a6718671)) = box17503_14_gram963_run0 := by decide +kernel

private def box17503_14_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram963_run0.bind (run row17503Orientation.signs 8 0x7651652121a061805160613065206310a21060a990a851985098a0969076506260526571))).map Grid.toRows)
private def box17503_14_gram963_run8 : Option (Grid 11) := box17503_14_gram963_run8Rows.map Grid.ofRows
private theorem box17503_14_gram963_run8_eq : (box17503_14_gram963_run0.bind (run row17503Orientation.signs 8 0x7651652121a061805160613065206310a21060a990a851985098a0969076506260526571)) = box17503_14_gram963_run8 := by decide +kernel

private def box17503_14_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram963_run8.bind (run row17503Orientation.signs 8 0x7651652121a061805160613065206310a21060a9))).map Grid.toRows)
private def box17503_14_gram963_run16 : Option (Grid 11) := box17503_14_gram963_run16Rows.map Grid.ofRows
private theorem box17503_14_gram963_run16_eq : (box17503_14_gram963_run8.bind (run row17503Orientation.signs 8 0x7651652121a061805160613065206310a21060a9)) = box17503_14_gram963_run16 := by decide +kernel

private def box17503_14_gram963_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram963_run16.bind (run row17503Orientation.signs 2 0x76516521))).map Grid.toRows)
private def box17503_14_gram963_run24 : Option (Grid 11) := box17503_14_gram963_run24Rows.map Grid.ofRows
private theorem box17503_14_gram963_run24_eq : (box17503_14_gram963_run16.bind (run row17503Orientation.signs 2 0x76516521)) = box17503_14_gram963_run24 := by decide +kernel

private theorem box17503_14_gram963_run : box17503_14_gram961_right.bind (run row17503Orientation.signs 26 0x7651652121a061805160613065206310a21060a990a851985098a096907650626052657161a995a851a850a8a0986084a6718671) = box17503_14_gram963_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x7651652121a061805160613065206310a21060a990a851985098a096907650626052657161a995a851a850a8a0986084a6718671 box17503_14_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x7651652121a061805160613065206310a21060a990a851985098a0969076506260526571 box17503_14_gram963_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x7651652121a061805160613065206310a21060a9 box17503_14_gram963_run16_eq (box17503_14_gram963_run24_eq)))

def box17503_14_gram963 : Tree 11 := .close 26 0x7651652121a061805160613065206310a21060a990a851985098a096907650626052657161a995a851a850a8a0986084a6718671
private theorem box17503_14_gram963_checked : box17503_14_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram961_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram963_run (by decide +kernel)

def box17503_14_gram961 : Tree 11 := .split 34 0x61a9a67161a9a67161a975a1a67151986194508495a354a3403164a961a953a8a398a69797a154a1938143819081a371a941703175a891a851a891a4718387a184a1a081 8 10 (-163680793849423) box17503_14_gram962 box17503_14_gram963
private theorem box17503_14_gram961_checked : box17503_14_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram953_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram961_run box17503_14_gram961_left_eq box17503_14_gram961_right_eq box17503_14_gram962_checked box17503_14_gram963_checked

def box17503_14_gram953 : Tree 11 := .split 8 0x91a874837183908387a1938143818031 1 10 (114367572421611) box17503_14_gram954 box17503_14_gram961
private theorem box17503_14_gram953_checked : box17503_14_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram937_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram953_run box17503_14_gram953_left_eq box17503_14_gram953_right_eq box17503_14_gram954_checked box17503_14_gram961_checked

def box17503_14_gram937 : Tree 11 := .split 1 0x91a8 1 8 (128795131357800) box17503_14_gram938 box17503_14_gram953
private theorem box17503_14_gram937_checked : box17503_14_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram931_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram937_run box17503_14_gram937_left_eq box17503_14_gram937_right_eq box17503_14_gram938_checked box17503_14_gram953_checked

def box17503_14_gram931 : Tree 11 := .split 1 0x84a1 8 10 (-176009099206376) box17503_14_gram932 box17503_14_gram937
theorem box17503_14_gram931_checked : box17503_14_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram930_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram931_run box17503_14_gram931_left_eq box17503_14_gram931_right_eq box17503_14_gram932_checked box17503_14_gram937_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

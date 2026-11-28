module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box13.Bounds

/-! # Gram checks for row 27658 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram55_right.bind (run row27658Orientation.signs 2 0x43505071))).map Grid.toRows)
private def box27658_13_gram95_run0 : Option (Grid 12) := box27658_13_gram95_run0Rows.map Grid.ofRows
private theorem box27658_13_gram95_run0_eq : (box27658_13_gram55_right.bind (run row27658Orientation.signs 2 0x43505071)) = box27658_13_gram95_run0 := by decide +kernel

private theorem box27658_13_gram95_run : box27658_13_gram55_right.bind (run row27658Orientation.signs 2 0x43505071) = box27658_13_gram95_run0 :=
  box27658_13_gram95_run0_eq

private def box27658_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram95_run0 0 0 1 7 (-104269197212973) false).map Grid.toRows)
private def box27658_13_gram95_left : Option (Grid 12) := box27658_13_gram95_leftRows.map Grid.ofRows
private theorem box27658_13_gram95_left_eq : splitChild? row27658Orientation.signs box27658_13_gram95_run0 0 0 1 7 (-104269197212973) false = box27658_13_gram95_left := by decide +kernel

private def box27658_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram95_run0 0 0 1 7 (-104269197212973) true).map Grid.toRows)
private def box27658_13_gram95_right : Option (Grid 12) := box27658_13_gram95_rightRows.map Grid.ofRows
private theorem box27658_13_gram95_right_eq : splitChild? row27658Orientation.signs box27658_13_gram95_run0 0 0 1 7 (-104269197212973) true = box27658_13_gram95_right := by decide +kernel

private def box27658_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram95_left.bind (run row27658Orientation.signs 32 0x827352732173905340313270954043715341504170314031b290927097407310b193b083975390539143437153417031403195407310b3849573917354714371827132718071507170317310))).map Grid.toRows)
private def box27658_13_gram96_run0 : Option (Grid 12) := box27658_13_gram96_run0Rows.map Grid.ofRows
private theorem box27658_13_gram96_run0_eq : (box27658_13_gram95_left.bind (run row27658Orientation.signs 32 0x827352732173905340313270954043715341504170314031b290927097407310b193b083975390539143437153417031403195407310b3849573917354714371827132718071507170317310)) = box27658_13_gram96_run0 := by decide +kernel

private def box27658_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram96_run0.bind (run row27658Orientation.signs 6 0x827352732173905340313270))).map Grid.toRows)
private def box27658_13_gram96_run32 : Option (Grid 12) := box27658_13_gram96_run32Rows.map Grid.ofRows
private theorem box27658_13_gram96_run32_eq : (box27658_13_gram96_run0.bind (run row27658Orientation.signs 6 0x827352732173905340313270)) = box27658_13_gram96_run32 := by decide +kernel

private theorem box27658_13_gram96_run : box27658_13_gram95_left.bind (run row27658Orientation.signs 38 0x827352732173905340313270954043715341504170314031b290927097407310b193b083975390539143437153417031403195407310b3849573917354714371827132718071507170317310) = box27658_13_gram96_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0x827352732173905340313270954043715341504170314031b290927097407310b193b083975390539143437153417031403195407310b3849573917354714371827132718071507170317310 box27658_13_gram96_run0_eq (box27658_13_gram96_run32_eq)

private def box27658_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram96_run32 0 0 0 7 (100636545573615) false).map Grid.toRows)
private def box27658_13_gram96_left : Option (Grid 12) := box27658_13_gram96_leftRows.map Grid.ofRows
private theorem box27658_13_gram96_left_eq : splitChild? row27658Orientation.signs box27658_13_gram96_run32 0 0 0 7 (100636545573615) false = box27658_13_gram96_left := by decide +kernel

private def box27658_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram96_run32 0 0 0 7 (100636545573615) true).map Grid.toRows)
private def box27658_13_gram96_right : Option (Grid 12) := box27658_13_gram96_rightRows.map Grid.ofRows
private theorem box27658_13_gram96_right_eq : splitChild? row27658Orientation.signs box27658_13_gram96_run32 0 0 0 7 (100636545573615) true = box27658_13_gram96_right := by decide +kernel

private def box27658_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram96_left.bind (run row27658Orientation.signs 32 0x95636352954065ba6397b59395739053b62197409540b296b6a5b593b1936573527391735073925390536132b28153414031b62197409540b296b6a5b593b1939573657382735273917361732173507392539053763265326132b2815471437150714071534132709740954071307310))).map Grid.toRows)
private def box27658_13_gram97_run0 : Option (Grid 12) := box27658_13_gram97_run0Rows.map Grid.ofRows
private theorem box27658_13_gram97_run0_eq : (box27658_13_gram96_left.bind (run row27658Orientation.signs 32 0x95636352954065ba6397b59395739053b62197409540b296b6a5b593b1936573527391735073925390536132b28153414031b62197409540b296b6a5b593b1939573657382735273917361732173507392539053763265326132b2815471437150714071534132709740954071307310)) = box27658_13_gram97_run0 := by decide +kernel

private def box27658_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram97_run0.bind (run row27658Orientation.signs 24 0x95636352954065ba6397b59395739053b62197409540b296b6a5b593b1936573527391735073925390536132b2815341))).map Grid.toRows)
private def box27658_13_gram97_run32 : Option (Grid 12) := box27658_13_gram97_run32Rows.map Grid.ofRows
private theorem box27658_13_gram97_run32_eq : (box27658_13_gram97_run0.bind (run row27658Orientation.signs 24 0x95636352954065ba6397b59395739053b62197409540b296b6a5b593b1936573527391735073925390536132b2815341)) = box27658_13_gram97_run32 := by decide +kernel

private theorem box27658_13_gram97_run : box27658_13_gram96_left.bind (run row27658Orientation.signs 56 0x95636352954065ba6397b59395739053b62197409540b296b6a5b593b1936573527391735073925390536132b28153414031b62197409540b296b6a5b593b1939573657382735273917361732173507392539053763265326132b2815471437150714071534132709740954071307310) = box27658_13_gram97_run32 :=
  run_from_eq row27658Orientation.signs 32 24 0x95636352954065ba6397b59395739053b62197409540b296b6a5b593b1936573527391735073925390536132b28153414031b62197409540b296b6a5b593b1939573657382735273917361732173507392539053763265326132b2815471437150714071534132709740954071307310 box27658_13_gram97_run0_eq (box27658_13_gram97_run32_eq)

def box27658_13_gram97 : Tree 12 := .close 56 0x95636352954065ba6397b59395739053b62197409540b296b6a5b593b1936573527391735073925390536132b28153414031b62197409540b296b6a5b593b1939573657382735273917361732173507392539053763265326132b2815471437150714071534132709740954071307310
private theorem box27658_13_gram97_checked : box27658_13_gram97.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram97_run (by decide +kernel)

private def box27658_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram96_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_13_gram98_run0 : Option (Grid 12) := box27658_13_gram98_run0Rows.map Grid.ofRows
private theorem box27658_13_gram98_run0_eq : (box27658_13_gram96_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_13_gram98_run0 := by decide +kernel

private theorem box27658_13_gram98_run : box27658_13_gram96_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_13_gram98_run0 :=
  box27658_13_gram98_run0_eq

def box27658_13_gram98 : Tree 12 := .close 1 0x7210
private theorem box27658_13_gram98_checked : box27658_13_gram98.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram98_run (by decide +kernel)

def box27658_13_gram96 : Tree 12 := .split 38 0x827352732173905340313270954043715341504170314031b290927097407310b193b083975390539143437153417031403195407310b3849573917354714371827132718071507170317310 0 7 (100636545573615) box27658_13_gram97 box27658_13_gram98
private theorem box27658_13_gram96_checked : box27658_13_gram96.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram96_run box27658_13_gram96_left_eq box27658_13_gram96_right_eq box27658_13_gram97_checked box27658_13_gram98_checked

private def box27658_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram95_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27658_13_gram99_run0 : Option (Grid 12) := box27658_13_gram99_run0Rows.map Grid.ofRows
private theorem box27658_13_gram99_run0_eq : (box27658_13_gram95_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_13_gram99_run0 := by decide +kernel

private theorem box27658_13_gram99_run : box27658_13_gram95_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_13_gram99_run0 :=
  box27658_13_gram99_run0_eq

private def box27658_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram99_run0 0 0 0 7 (103042240583208) false).map Grid.toRows)
private def box27658_13_gram99_left : Option (Grid 12) := box27658_13_gram99_leftRows.map Grid.ofRows
private theorem box27658_13_gram99_left_eq : splitChild? row27658Orientation.signs box27658_13_gram99_run0 0 0 0 7 (103042240583208) false = box27658_13_gram99_left := by decide +kernel

private def box27658_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram99_run0 0 0 0 7 (103042240583208) true).map Grid.toRows)
private def box27658_13_gram99_right : Option (Grid 12) := box27658_13_gram99_rightRows.map Grid.ofRows
private theorem box27658_13_gram99_right_eq : splitChild? row27658Orientation.signs box27658_13_gram99_run0 0 0 0 7 (103042240583208) true = box27658_13_gram99_right := by decide +kernel

private def box27658_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram99_left.bind (run row27658Orientation.signs 4 0x4253437132707310))).map Grid.toRows)
private def box27658_13_gram100_run0 : Option (Grid 12) := box27658_13_gram100_run0Rows.map Grid.ofRows
private theorem box27658_13_gram100_run0_eq : (box27658_13_gram99_left.bind (run row27658Orientation.signs 4 0x4253437132707310)) = box27658_13_gram100_run0 := by decide +kernel

private theorem box27658_13_gram100_run : box27658_13_gram99_left.bind (run row27658Orientation.signs 4 0x4253437132707310) = box27658_13_gram100_run0 :=
  box27658_13_gram100_run0_eq

private def box27658_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram100_run0 0 0 1 7 (-98798703990784) false).map Grid.toRows)
private def box27658_13_gram100_left : Option (Grid 12) := box27658_13_gram100_leftRows.map Grid.ofRows
private theorem box27658_13_gram100_left_eq : splitChild? row27658Orientation.signs box27658_13_gram100_run0 0 0 1 7 (-98798703990784) false = box27658_13_gram100_left := by decide +kernel

private def box27658_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram100_run0 0 0 1 7 (-98798703990784) true).map Grid.toRows)
private def box27658_13_gram100_right : Option (Grid 12) := box27658_13_gram100_rightRows.map Grid.ofRows
private theorem box27658_13_gram100_right_eq : splitChild? row27658Orientation.signs box27658_13_gram100_run0 0 0 1 7 (-98798703990784) true = box27658_13_gram100_right := by decide +kernel

private def box27658_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram100_left.bind (run row27658Orientation.signs 22 0x9540905395409053b2909540b08392539053857185415341504140319540b384547143718071507132707310))).map Grid.toRows)
private def box27658_13_gram101_run0 : Option (Grid 12) := box27658_13_gram101_run0Rows.map Grid.ofRows
private theorem box27658_13_gram101_run0_eq : (box27658_13_gram100_left.bind (run row27658Orientation.signs 22 0x9540905395409053b2909540b08392539053857185415341504140319540b384547143718071507132707310)) = box27658_13_gram101_run0 := by decide +kernel

private theorem box27658_13_gram101_run : box27658_13_gram100_left.bind (run row27658Orientation.signs 22 0x9540905395409053b2909540b08392539053857185415341504140319540b384547143718071507132707310) = box27658_13_gram101_run0 :=
  box27658_13_gram101_run0_eq

private def box27658_13_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram101_run0 0 0 0 7 (97659387120288) false).map Grid.toRows)
private def box27658_13_gram101_left : Option (Grid 12) := box27658_13_gram101_leftRows.map Grid.ofRows
private theorem box27658_13_gram101_left_eq : splitChild? row27658Orientation.signs box27658_13_gram101_run0 0 0 0 7 (97659387120288) false = box27658_13_gram101_left := by decide +kernel

private def box27658_13_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram101_run0 0 0 0 7 (97659387120288) true).map Grid.toRows)
private def box27658_13_gram101_right : Option (Grid 12) := box27658_13_gram101_rightRows.map Grid.ofRows
private theorem box27658_13_gram101_right_eq : splitChild? row27658Orientation.signs box27658_13_gram101_run0 0 0 0 7 (97659387120288) true = box27658_13_gram101_right := by decide +kernel

private def box27658_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram101_left.bind (run row27658Orientation.signs 32 0xb593b1939173954065bab6959174b5939053653292709740954065bab695b5936573527350739253905365325341403195402130b384617350737632437132707310))).map Grid.toRows)
private def box27658_13_gram102_run0 : Option (Grid 12) := box27658_13_gram102_run0Rows.map Grid.ofRows
private theorem box27658_13_gram102_run0_eq : (box27658_13_gram101_left.bind (run row27658Orientation.signs 32 0xb593b1939173954065bab6959174b5939053653292709740954065bab695b5936573527350739253905365325341403195402130b384617350737632437132707310)) = box27658_13_gram102_run0 := by decide +kernel

private def box27658_13_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram102_run0.bind (run row27658Orientation.signs 1 0xb593))).map Grid.toRows)
private def box27658_13_gram102_run32 : Option (Grid 12) := box27658_13_gram102_run32Rows.map Grid.ofRows
private theorem box27658_13_gram102_run32_eq : (box27658_13_gram102_run0.bind (run row27658Orientation.signs 1 0xb593)) = box27658_13_gram102_run32 := by decide +kernel

private theorem box27658_13_gram102_run : box27658_13_gram101_left.bind (run row27658Orientation.signs 33 0xb593b1939173954065bab6959174b5939053653292709740954065bab695b5936573527350739253905365325341403195402130b384617350737632437132707310) = box27658_13_gram102_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0xb593b1939173954065bab6959174b5939053653292709740954065bab695b5936573527350739253905365325341403195402130b384617350737632437132707310 box27658_13_gram102_run0_eq (box27658_13_gram102_run32_eq)

private def box27658_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram102_run32 0 0 1 7 (-101533950601879) false).map Grid.toRows)
private def box27658_13_gram102_left : Option (Grid 12) := box27658_13_gram102_leftRows.map Grid.ofRows
private theorem box27658_13_gram102_left_eq : splitChild? row27658Orientation.signs box27658_13_gram102_run32 0 0 1 7 (-101533950601879) false = box27658_13_gram102_left := by decide +kernel

private def box27658_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram102_run32 0 0 1 7 (-101533950601879) true).map Grid.toRows)
private def box27658_13_gram102_right : Option (Grid 12) := box27658_13_gram102_rightRows.map Grid.ofRows
private theorem box27658_13_gram102_right_eq : splitChild? row27658Orientation.signs box27658_13_gram102_run32 0 0 1 7 (-101533950601879) true = box27658_13_gram102_right := by decide +kernel

private def box27658_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram102_left.bind (run row27658Orientation.signs 27 0x9562954065bab5a6b6a5b695b593657352735073925390535341954065bab6a5b6956573527390537632547143715071407132707310))).map Grid.toRows)
private def box27658_13_gram103_run0 : Option (Grid 12) := box27658_13_gram103_run0Rows.map Grid.ofRows
private theorem box27658_13_gram103_run0_eq : (box27658_13_gram102_left.bind (run row27658Orientation.signs 27 0x9562954065bab5a6b6a5b695b593657352735073925390535341954065bab6a5b6956573527390537632547143715071407132707310)) = box27658_13_gram103_run0 := by decide +kernel

private theorem box27658_13_gram103_run : box27658_13_gram102_left.bind (run row27658Orientation.signs 27 0x9562954065bab5a6b6a5b695b593657352735073925390535341954065bab6a5b6956573527390537632547143715071407132707310) = box27658_13_gram103_run0 :=
  box27658_13_gram103_run0_eq

def box27658_13_gram103 : Tree 12 := .close 27 0x9562954065bab5a6b6a5b695b593657352735073925390535341954065bab6a5b6956573527390537632547143715071407132707310
private theorem box27658_13_gram103_checked : box27658_13_gram103.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram103_run (by decide +kernel)

private def box27658_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram102_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a265b5936593956263526152b79092709740954065bab593b083905353414031b6219540b296b6a5b695b384b184b1939173905365326132b28184715471437182715271507140712170))).map Grid.toRows)
private def box27658_13_gram104_run0 : Option (Grid 12) := box27658_13_gram104_run0Rows.map Grid.ofRows
private theorem box27658_13_gram104_run0_eq : (box27658_13_gram102_right.bind (run row27658Orientation.signs 32 0x21b8b176b6a5b2a5a265b5936593956263526152b79092709740954065bab593b083905353414031b6219540b296b6a5b695b384b184b1939173905365326132b28184715471437182715271507140712170)) = box27658_13_gram104_run0 := by decide +kernel

private def box27658_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram104_run0.bind (run row27658Orientation.signs 9 0x21b8b176b6a5b2a5a265b593659395626352))).map Grid.toRows)
private def box27658_13_gram104_run32 : Option (Grid 12) := box27658_13_gram104_run32Rows.map Grid.ofRows
private theorem box27658_13_gram104_run32_eq : (box27658_13_gram104_run0.bind (run row27658Orientation.signs 9 0x21b8b176b6a5b2a5a265b593659395626352)) = box27658_13_gram104_run32 := by decide +kernel

private theorem box27658_13_gram104_run : box27658_13_gram102_right.bind (run row27658Orientation.signs 41 0x21b8b176b6a5b2a5a265b5936593956263526152b79092709740954065bab593b083905353414031b6219540b296b6a5b695b384b184b1939173905365326132b28184715471437182715271507140712170) = box27658_13_gram104_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0x21b8b176b6a5b2a5a265b5936593956263526152b79092709740954065bab593b083905353414031b6219540b296b6a5b695b384b184b1939173905365326132b28184715471437182715271507140712170 box27658_13_gram104_run0_eq (box27658_13_gram104_run32_eq)

def box27658_13_gram104 : Tree 12 := .close 41 0x21b8b176b6a5b2a5a265b5936593956263526152b79092709740954065bab593b083905353414031b6219540b296b6a5b695b384b184b1939173905365326132b28184715471437182715271507140712170
private theorem box27658_13_gram104_checked : box27658_13_gram104.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram104_run (by decide +kernel)

def box27658_13_gram102 : Tree 12 := .split 33 0xb593b1939173954065bab6959174b5939053653292709740954065bab695b5936573527350739253905365325341403195402130b384617350737632437132707310 1 7 (-101533950601879) box27658_13_gram103 box27658_13_gram104
private theorem box27658_13_gram102_checked : box27658_13_gram102.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram101_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram102_run box27658_13_gram102_left_eq box27658_13_gram102_right_eq box27658_13_gram103_checked box27658_13_gram104_checked

private def box27658_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram101_right.bind (run row27658Orientation.signs 32 0x705252b8b5a6b6a5b2a5b695a265b5938593987365735273b28153419740954065bab695b593b193b2836573827350739053914376326532437182715071407153414370327021707310))).map Grid.toRows)
private def box27658_13_gram105_run0 : Option (Grid 12) := box27658_13_gram105_run0Rows.map Grid.ofRows
private theorem box27658_13_gram105_run0_eq : (box27658_13_gram101_right.bind (run row27658Orientation.signs 32 0x705252b8b5a6b6a5b2a5b695a265b5938593987365735273b28153419740954065bab695b593b193b2836573827350739053914376326532437182715071407153414370327021707310)) = box27658_13_gram105_run0 := by decide +kernel

private def box27658_13_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram105_run0.bind (run row27658Orientation.signs 5 0x705252b8b5a6b6a5b2a5))).map Grid.toRows)
private def box27658_13_gram105_run32 : Option (Grid 12) := box27658_13_gram105_run32Rows.map Grid.ofRows
private theorem box27658_13_gram105_run32_eq : (box27658_13_gram105_run0.bind (run row27658Orientation.signs 5 0x705252b8b5a6b6a5b2a5)) = box27658_13_gram105_run32 := by decide +kernel

private theorem box27658_13_gram105_run : box27658_13_gram101_right.bind (run row27658Orientation.signs 37 0x705252b8b5a6b6a5b2a5b695a265b5938593987365735273b28153419740954065bab695b593b193b2836573827350739053914376326532437182715071407153414370327021707310) = box27658_13_gram105_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x705252b8b5a6b6a5b2a5b695a265b5938593987365735273b28153419740954065bab695b593b193b2836573827350739053914376326532437182715071407153414370327021707310 box27658_13_gram105_run0_eq (box27658_13_gram105_run32_eq)

def box27658_13_gram105 : Tree 12 := .close 37 0x705252b8b5a6b6a5b2a5b695a265b5938593987365735273b28153419740954065bab695b593b193b2836573827350739053914376326532437182715071407153414370327021707310
private theorem box27658_13_gram105_checked : box27658_13_gram105.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram101_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram105_run (by decide +kernel)

def box27658_13_gram101 : Tree 12 := .split 22 0x9540905395409053b2909540b08392539053857185415341504140319540b384547143718071507132707310 0 7 (97659387120288) box27658_13_gram102 box27658_13_gram105
private theorem box27658_13_gram101_checked : box27658_13_gram101.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram100_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram101_run box27658_13_gram101_left_eq box27658_13_gram101_right_eq box27658_13_gram102_checked box27658_13_gram105_checked

private def box27658_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram100_right.bind (run row27658Orientation.signs 15 0x9053954090539540b0838541534150414031b384b1848471547143715071))).map Grid.toRows)
private def box27658_13_gram106_run0 : Option (Grid 12) := box27658_13_gram106_run0Rows.map Grid.ofRows
private theorem box27658_13_gram106_run0_eq : (box27658_13_gram100_right.bind (run row27658Orientation.signs 15 0x9053954090539540b0838541534150414031b384b1848471547143715071)) = box27658_13_gram106_run0 := by decide +kernel

private theorem box27658_13_gram106_run : box27658_13_gram100_right.bind (run row27658Orientation.signs 15 0x9053954090539540b0838541534150414031b384b1848471547143715071) = box27658_13_gram106_run0 :=
  box27658_13_gram106_run0_eq

private def box27658_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram106_run0 0 0 0 7 (97659387120288) false).map Grid.toRows)
private def box27658_13_gram106_left : Option (Grid 12) := box27658_13_gram106_leftRows.map Grid.ofRows
private theorem box27658_13_gram106_left_eq : splitChild? row27658Orientation.signs box27658_13_gram106_run0 0 0 0 7 (97659387120288) false = box27658_13_gram106_left := by decide +kernel

private def box27658_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram106_run0 0 0 0 7 (97659387120288) true).map Grid.toRows)
private def box27658_13_gram106_right : Option (Grid 12) := box27658_13_gram106_rightRows.map Grid.ofRows
private theorem box27658_13_gram106_right_eq : splitChild? row27658Orientation.signs box27658_13_gram106_run0 0 0 0 7 (97659387120288) true = box27658_13_gram106_right := by decide +kernel

private def box27658_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram106_left.bind (run row27658Orientation.signs 32 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174b593b193917392539053b2819270974095409174b19391739053653261328271527150715341b290927021709740954091402130b38450744371407132707310))).map Grid.toRows)
private def box27658_13_gram107_run0 : Option (Grid 12) := box27658_13_gram107_run0Rows.map Grid.ofRows
private theorem box27658_13_gram107_run0_eq : (box27658_13_gram106_left.bind (run row27658Orientation.signs 32 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174b593b193917392539053b2819270974095409174b19391739053653261328271527150715341b290927021709740954091402130b38450744371407132707310)) = box27658_13_gram107_run0 := by decide +kernel

private def box27658_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram107_run0.bind (run row27658Orientation.signs 32 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174))).map Grid.toRows)
private def box27658_13_gram107_run32 : Option (Grid 12) := box27658_13_gram107_run32Rows.map Grid.ofRows
private theorem box27658_13_gram107_run32_eq : (box27658_13_gram107_run0.bind (run row27658Orientation.signs 32 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174)) = box27658_13_gram107_run32 := by decide +kernel

private def box27658_13_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram107_run32.bind (run row27658Orientation.signs 32 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065ba))).map Grid.toRows)
private def box27658_13_gram107_run64 : Option (Grid 12) := box27658_13_gram107_run64Rows.map Grid.ofRows
private theorem box27658_13_gram107_run64_eq : (box27658_13_gram107_run32.bind (run row27658Orientation.signs 32 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065ba)) = box27658_13_gram107_run64 := by decide +kernel

private def box27658_13_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram107_run64.bind (run row27658Orientation.signs 7 0x65ba6395b59390539562b621b321))).map Grid.toRows)
private def box27658_13_gram107_run96 : Option (Grid 12) := box27658_13_gram107_run96Rows.map Grid.ofRows
private theorem box27658_13_gram107_run96_eq : (box27658_13_gram107_run64.bind (run row27658Orientation.signs 7 0x65ba6395b59390539562b621b321)) = box27658_13_gram107_run96 := by decide +kernel

private theorem box27658_13_gram107_run : box27658_13_gram106_left.bind (run row27658Orientation.signs 103 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174b593b193917392539053b2819270974095409174b19391739053653261328271527150715341b290927021709740954091402130b38450744371407132707310) = box27658_13_gram107_run96 :=
  run_from_eq row27658Orientation.signs 32 71 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174b593b193917392539053b2819270974095409174b19391739053653261328271527150715341b290927021709740954091402130b38450744371407132707310 box27658_13_gram107_run0_eq (run_from_eq row27658Orientation.signs 32 39 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174 box27658_13_gram107_run32_eq (run_from_eq row27658Orientation.signs 32 7 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065ba box27658_13_gram107_run64_eq (box27658_13_gram107_run96_eq)))

private def box27658_13_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram107_run96 0 0 1 7 (-96063457379690) false).map Grid.toRows)
private def box27658_13_gram107_left : Option (Grid 12) := box27658_13_gram107_leftRows.map Grid.ofRows
private theorem box27658_13_gram107_left_eq : splitChild? row27658Orientation.signs box27658_13_gram107_run96 0 0 1 7 (-96063457379690) false = box27658_13_gram107_left := by decide +kernel

private def box27658_13_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram107_run96 0 0 1 7 (-96063457379690) true).map Grid.toRows)
private def box27658_13_gram107_right : Option (Grid 12) := box27658_13_gram107_rightRows.map Grid.ofRows
private theorem box27658_13_gram107_right_eq : splitChild? row27658Orientation.signs box27658_13_gram107_run96 0 0 1 7 (-96063457379690) true = box27658_13_gram107_right := by decide +kernel

private def box27658_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram107_left.bind (run row27658Orientation.signs 7 0x9563635252713270217095407310))).map Grid.toRows)
private def box27658_13_gram108_run0 : Option (Grid 12) := box27658_13_gram108_run0Rows.map Grid.ofRows
private theorem box27658_13_gram108_run0_eq : (box27658_13_gram107_left.bind (run row27658Orientation.signs 7 0x9563635252713270217095407310)) = box27658_13_gram108_run0 := by decide +kernel

private theorem box27658_13_gram108_run : box27658_13_gram107_left.bind (run row27658Orientation.signs 7 0x9563635252713270217095407310) = box27658_13_gram108_run0 :=
  box27658_13_gram108_run0_eq

def box27658_13_gram108 : Tree 12 := .close 7 0x9563635252713270217095407310
private theorem box27658_13_gram108_checked : box27658_13_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram107_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram108_run (by decide +kernel)

private def box27658_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram107_right.bind (run row27658Orientation.signs 5 0x65939563635252712170))).map Grid.toRows)
private def box27658_13_gram109_run0 : Option (Grid 12) := box27658_13_gram109_run0Rows.map Grid.ofRows
private theorem box27658_13_gram109_run0_eq : (box27658_13_gram107_right.bind (run row27658Orientation.signs 5 0x65939563635252712170)) = box27658_13_gram109_run0 := by decide +kernel

private theorem box27658_13_gram109_run : box27658_13_gram107_right.bind (run row27658Orientation.signs 5 0x65939563635252712170) = box27658_13_gram109_run0 :=
  box27658_13_gram109_run0_eq

def box27658_13_gram109 : Tree 12 := .close 5 0x65939563635252712170
private theorem box27658_13_gram109_checked : box27658_13_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram107_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram109_run (by decide +kernel)

def box27658_13_gram107 : Tree 12 := .split 103 0x65ba6395b59390539562b621b32165bab296b6a59265b5936152b621954065bab296b6a592656152b281b62165bab296b193925390536152b62165bab2969174b5936152b62192709740954065bab29690536152b281b62165bab296b593b193b281b6219540b2969174b193b281b62192709740b2969174b19392539053b281b621927097409540b296b6959174b593b193917392539053b2819270974095409174b19391739053653261328271527150715341b290927021709740954091402130b38450744371407132707310 1 7 (-96063457379690) box27658_13_gram108 box27658_13_gram109
private theorem box27658_13_gram107_checked : box27658_13_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram106_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram107_run box27658_13_gram107_left_eq box27658_13_gram107_right_eq box27658_13_gram108_checked box27658_13_gram109_checked

private def box27658_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram106_right.bind (run row27658Orientation.signs 30 0x954065bab695b5939053954065bab695b593905365324270954052735073905353414031b2909540b384507386539253905343718071507132707310))).map Grid.toRows)
private def box27658_13_gram110_run0 : Option (Grid 12) := box27658_13_gram110_run0Rows.map Grid.ofRows
private theorem box27658_13_gram110_run0_eq : (box27658_13_gram106_right.bind (run row27658Orientation.signs 30 0x954065bab695b5939053954065bab695b593905365324270954052735073905353414031b2909540b384507386539253905343718071507132707310)) = box27658_13_gram110_run0 := by decide +kernel

private theorem box27658_13_gram110_run : box27658_13_gram106_right.bind (run row27658Orientation.signs 30 0x954065bab695b5939053954065bab695b593905365324270954052735073905353414031b2909540b384507386539253905343718071507132707310) = box27658_13_gram110_run0 :=
  box27658_13_gram110_run0_eq

private def box27658_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram110_run0 0 0 1 7 (-96063457379690) false).map Grid.toRows)
private def box27658_13_gram110_left : Option (Grid 12) := box27658_13_gram110_leftRows.map Grid.ofRows
private theorem box27658_13_gram110_left_eq : splitChild? row27658Orientation.signs box27658_13_gram110_run0 0 0 1 7 (-96063457379690) false = box27658_13_gram110_left := by decide +kernel

private def box27658_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram110_run0 0 0 1 7 (-96063457379690) true).map Grid.toRows)
private def box27658_13_gram110_right : Option (Grid 12) := box27658_13_gram110_rightRows.map Grid.ofRows
private theorem box27658_13_gram110_right_eq : splitChild? row27658Orientation.signs box27658_13_gram110_run0 0 0 1 7 (-96063457379690) true = box27658_13_gram110_right := by decide +kernel

private def box27658_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram110_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b59365735273905353414031954065bab695657390537632547143715071407132707310))).map Grid.toRows)
private def box27658_13_gram111_run0 : Option (Grid 12) := box27658_13_gram111_run0Rows.map Grid.ofRows
private theorem box27658_13_gram111_run0_eq : (box27658_13_gram110_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b59365735273905353414031954065bab695657390537632547143715071407132707310)) = box27658_13_gram111_run0 := by decide +kernel

private theorem box27658_13_gram111_run : box27658_13_gram110_left.bind (run row27658Orientation.signs 25 0x659395636352954065bab6a5b695b59365735273905353414031954065bab695657390537632547143715071407132707310) = box27658_13_gram111_run0 :=
  box27658_13_gram111_run0_eq

def box27658_13_gram111 : Tree 12 := .close 25 0x659395636352954065bab6a5b695b59365735273905353414031954065bab695657390537632547143715071407132707310
private theorem box27658_13_gram111_checked : box27658_13_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram111_run (by decide +kernel)

private def box27658_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram110_right.bind (run row27658Orientation.signs 32 0x21b6b1a6b18686b5b6a5b695a165b59385936593b193956263526152b2818621927098409740954065ba86b9b6a5b6959174b593b1939173985390536532613282715271534121709840974095402174905385715471437150714071))).map Grid.toRows)
private def box27658_13_gram112_run0 : Option (Grid 12) := box27658_13_gram112_run0Rows.map Grid.ofRows
private theorem box27658_13_gram112_run0_eq : (box27658_13_gram110_right.bind (run row27658Orientation.signs 32 0x21b6b1a6b18686b5b6a5b695a165b59385936593b193956263526152b2818621927098409740954065ba86b9b6a5b6959174b593b1939173985390536532613282715271534121709840974095402174905385715471437150714071)) = box27658_13_gram112_run0 := by decide +kernel

private def box27658_13_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram112_run0.bind (run row27658Orientation.signs 14 0x21b6b1a6b18686b5b6a5b695a165b59385936593b193956263526152))).map Grid.toRows)
private def box27658_13_gram112_run32 : Option (Grid 12) := box27658_13_gram112_run32Rows.map Grid.ofRows
private theorem box27658_13_gram112_run32_eq : (box27658_13_gram112_run0.bind (run row27658Orientation.signs 14 0x21b6b1a6b18686b5b6a5b695a165b59385936593b193956263526152)) = box27658_13_gram112_run32 := by decide +kernel

private theorem box27658_13_gram112_run : box27658_13_gram110_right.bind (run row27658Orientation.signs 46 0x21b6b1a6b18686b5b6a5b695a165b59385936593b193956263526152b2818621927098409740954065ba86b9b6a5b6959174b593b1939173985390536532613282715271534121709840974095402174905385715471437150714071) = box27658_13_gram112_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x21b6b1a6b18686b5b6a5b695a165b59385936593b193956263526152b2818621927098409740954065ba86b9b6a5b6959174b593b1939173985390536532613282715271534121709840974095402174905385715471437150714071 box27658_13_gram112_run0_eq (box27658_13_gram112_run32_eq)

def box27658_13_gram112 : Tree 12 := .close 46 0x21b6b1a6b18686b5b6a5b695a165b59385936593b193956263526152b2818621927098409740954065ba86b9b6a5b6959174b593b1939173985390536532613282715271534121709840974095402174905385715471437150714071
private theorem box27658_13_gram112_checked : box27658_13_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram112_run (by decide +kernel)

def box27658_13_gram110 : Tree 12 := .split 30 0x954065bab695b5939053954065bab695b593905365324270954052735073905353414031b2909540b384507386539253905343718071507132707310 1 7 (-96063457379690) box27658_13_gram111 box27658_13_gram112
private theorem box27658_13_gram110_checked : box27658_13_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram106_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram110_run box27658_13_gram110_left_eq box27658_13_gram110_right_eq box27658_13_gram111_checked box27658_13_gram112_checked

def box27658_13_gram106 : Tree 12 := .split 15 0x9053954090539540b0838541534150414031b384b1848471547143715071 0 7 (97659387120288) box27658_13_gram107 box27658_13_gram110
private theorem box27658_13_gram106_checked : box27658_13_gram106.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram100_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram106_run box27658_13_gram106_left_eq box27658_13_gram106_right_eq box27658_13_gram107_checked box27658_13_gram110_checked

def box27658_13_gram100 : Tree 12 := .split 4 0x4253437132707310 1 7 (-98798703990784) box27658_13_gram101 box27658_13_gram106
private theorem box27658_13_gram100_checked : box27658_13_gram100.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram99_left = true :=
  Tree.checkToFrom_split_eq box27658_13_gram100_run box27658_13_gram100_left_eq box27658_13_gram100_right_eq box27658_13_gram101_checked box27658_13_gram106_checked

private def box27658_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram99_right.bind (run row27658Orientation.signs 16 0x9540905350319540853090535341504140319540763243718071507132707310))).map Grid.toRows)
private def box27658_13_gram113_run0 : Option (Grid 12) := box27658_13_gram113_run0Rows.map Grid.ofRows
private theorem box27658_13_gram113_run0_eq : (box27658_13_gram99_right.bind (run row27658Orientation.signs 16 0x9540905350319540853090535341504140319540763243718071507132707310)) = box27658_13_gram113_run0 := by decide +kernel

private theorem box27658_13_gram113_run : box27658_13_gram99_right.bind (run row27658Orientation.signs 16 0x9540905350319540853090535341504140319540763243718071507132707310) = box27658_13_gram113_run0 :=
  box27658_13_gram113_run0_eq

private def box27658_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram113_run0 0 0 1 7 (-98798703990784) false).map Grid.toRows)
private def box27658_13_gram113_left : Option (Grid 12) := box27658_13_gram113_leftRows.map Grid.ofRows
private theorem box27658_13_gram113_left_eq : splitChild? row27658Orientation.signs box27658_13_gram113_run0 0 0 1 7 (-98798703990784) false = box27658_13_gram113_left := by decide +kernel

private def box27658_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_13_gram113_run0 0 0 1 7 (-98798703990784) true).map Grid.toRows)
private def box27658_13_gram113_right : Option (Grid 12) := box27658_13_gram113_rightRows.map Grid.ofRows
private theorem box27658_13_gram113_right_eq : splitChild? row27658Orientation.signs box27658_13_gram113_run0 0 0 1 7 (-98798703990784) true = box27658_13_gram113_right := by decide +kernel

private def box27658_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram113_left.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_13_gram114_run0 : Option (Grid 12) := box27658_13_gram114_run0Rows.map Grid.ofRows
private theorem box27658_13_gram114_run0_eq : (box27658_13_gram113_left.bind (run row27658Orientation.signs 1 0x7310)) = box27658_13_gram114_run0 := by decide +kernel

private theorem box27658_13_gram114_run : box27658_13_gram113_left.bind (run row27658Orientation.signs 1 0x7310) = box27658_13_gram114_run0 :=
  box27658_13_gram114_run0_eq

def box27658_13_gram114 : Tree 12 := .close 1 0x7310
private theorem box27658_13_gram114_checked : box27658_13_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box27658_13_gram114_run (by decide +kernel)

private def box27658_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram113_right.bind (run row27658Orientation.signs 32 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a0527632954065baa3b9a397a9b6b6a5b6956395a265b593905350319740954065bab695b593b0836573527390535341504140319540a475b384905385718471547143715071))).map Grid.toRows)
private def box27658_13_gram115_run0 : Option (Grid 12) := box27658_13_gram115_run0Rows.map Grid.ofRows
private theorem box27658_13_gram115_run0_eq : (box27658_13_gram113_right.bind (run row27658Orientation.signs 32 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a0527632954065baa3b9a397a9b6b6a5b6956395a265b593905350319740954065bab695b593b0836573527390535341504140319540a475b384905385718471547143715071)) = box27658_13_gram115_run0 := by decide +kernel

private def box27658_13_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram115_run0.bind (run row27658Orientation.signs 32 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a05276329540))).map Grid.toRows)
private def box27658_13_gram115_run32 : Option (Grid 12) := box27658_13_gram115_run32Rows.map Grid.ofRows
private theorem box27658_13_gram115_run32_eq : (box27658_13_gram115_run0.bind (run row27658Orientation.signs 32 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a05276329540)) = box27658_13_gram115_run32 := by decide +kernel

private def box27658_13_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_13_gram115_run32.bind (run row27658Orientation.signs 2 0xa875a765))).map Grid.toRows)
private def box27658_13_gram115_run64 : Option (Grid 12) := box27658_13_gram115_run64Rows.map Grid.ofRows
private theorem box27658_13_gram115_run64_eq : (box27658_13_gram115_run32.bind (run row27658Orientation.signs 2 0xa875a765)) = box27658_13_gram115_run64 := by decide +kernel

private theorem box27658_13_gram115_run : box27658_13_gram113_right.bind (run row27658Orientation.signs 66 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a0527632954065baa3b9a397a9b6b6a5b6956395a265b593905350319740954065bab695b593b0836573527390535341504140319540a475b384905385718471547143715071) = box27658_13_gram115_run64 :=
  run_from_eq row27658Orientation.signs 32 34 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a0527632954065baa3b9a397a9b6b6a5b6956395a265b593905350319740954065bab695b593b0836573527390535341504140319540a475b384905385718471547143715071 box27658_13_gram115_run0_eq (run_from_eq row27658Orientation.signs 32 2 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a05276329540 box27658_13_gram115_run32_eq (box27658_13_gram115_run64_eq))

def box27658_13_gram115 : Tree 12 := .close 66 0xa875a765a8b465737653a453a352a7327632b490a45065baa3b9a0b9a9b6b5a6a296b6a5b0a5b69563953295a9759265b5936573a763a7539253a3526352a0527632954065baa3b9a397a9b6b6a5b6956395a265b593905350319740954065bab695b593b0836573527390535341504140319540a475b384905385718471547143715071
private theorem box27658_13_gram115_checked : box27658_13_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram113_right = true :=
  Tree.checkToFrom_close_eq box27658_13_gram115_run (by decide +kernel)

def box27658_13_gram113 : Tree 12 := .split 16 0x9540905350319540853090535341504140319540763243718071507132707310 1 7 (-98798703990784) box27658_13_gram114 box27658_13_gram115
private theorem box27658_13_gram113_checked : box27658_13_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram99_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram113_run box27658_13_gram113_left_eq box27658_13_gram113_right_eq box27658_13_gram114_checked box27658_13_gram115_checked

def box27658_13_gram99 : Tree 12 := .split 1 0x5471 0 7 (103042240583208) box27658_13_gram100 box27658_13_gram113
private theorem box27658_13_gram99_checked : box27658_13_gram99.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram99_run box27658_13_gram99_left_eq box27658_13_gram99_right_eq box27658_13_gram100_checked box27658_13_gram113_checked

def box27658_13_gram95 : Tree 12 := .split 2 0x43505071 1 7 (-104269197212973) box27658_13_gram96 box27658_13_gram99
theorem box27658_13_gram95_checked : box27658_13_gram95.checkToFrom row27658Orientation.signs (fun _ => false) box27658_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box27658_13_gram95_run box27658_13_gram95_left_eq box27658_13_gram95_right_eq box27658_13_gram96_checked box27658_13_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_8_gram137_run : box27658_8_gram136_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram136_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram136_left

private def box27658_8_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram136_left 0 0 0 7 (158821078760513) false).map Grid.toRows)
private def box27658_8_gram137_left : Option (Grid 12) := box27658_8_gram137_leftRows.map Grid.ofRows
private theorem box27658_8_gram137_left_eq : splitChild? row27658Orientation.signs box27658_8_gram136_left 0 0 0 7 (158821078760513) false = box27658_8_gram137_left := by decide +kernel

private def box27658_8_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram136_left 0 0 0 7 (158821078760513) true).map Grid.toRows)
private def box27658_8_gram137_right : Option (Grid 12) := box27658_8_gram137_rightRows.map Grid.ofRows
private theorem box27658_8_gram137_right_eq : splitChild? row27658Orientation.signs box27658_8_gram136_left 0 0 0 7 (158821078760513) true = box27658_8_gram137_right := by decide +kernel

private theorem box27658_8_gram138_run : box27658_8_gram137_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram137_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram137_left

private def box27658_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram137_left 0 0 1 7 (-91561698861648) false).map Grid.toRows)
private def box27658_8_gram138_left : Option (Grid 12) := box27658_8_gram138_leftRows.map Grid.ofRows
private theorem box27658_8_gram138_left_eq : splitChild? row27658Orientation.signs box27658_8_gram137_left 0 0 1 7 (-91561698861648) false = box27658_8_gram138_left := by decide +kernel

private def box27658_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram137_left 0 0 1 7 (-91561698861648) true).map Grid.toRows)
private def box27658_8_gram138_right : Option (Grid 12) := box27658_8_gram138_rightRows.map Grid.ofRows
private theorem box27658_8_gram138_right_eq : splitChild? row27658Orientation.signs box27658_8_gram137_left 0 0 1 7 (-91561698861648) true = box27658_8_gram138_right := by decide +kernel

private def box27658_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram138_left.bind (run row27658Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27658_8_gram139_run0 : Option (Grid 12) := box27658_8_gram139_run0Rows.map Grid.ofRows
private theorem box27658_8_gram139_run0_eq : (box27658_8_gram138_left.bind (run row27658Orientation.signs 1 0x3071)) = box27658_8_gram139_run0 := by decide +kernel

private theorem box27658_8_gram139_run : box27658_8_gram138_left.bind (run row27658Orientation.signs 1 0x3071) = box27658_8_gram139_run0 :=
  box27658_8_gram139_run0_eq

def box27658_8_gram139 : Tree 12 := .close 1 0x3071
private theorem box27658_8_gram139_checked : box27658_8_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram138_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram139_run (by decide +kernel)

private theorem box27658_8_gram140_run : box27658_8_gram138_right.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram138_right :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram138_right

private def box27658_8_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram138_right 0 0 0 7 (136063243787232) false).map Grid.toRows)
private def box27658_8_gram140_left : Option (Grid 12) := box27658_8_gram140_leftRows.map Grid.ofRows
private theorem box27658_8_gram140_left_eq : splitChild? row27658Orientation.signs box27658_8_gram138_right 0 0 0 7 (136063243787232) false = box27658_8_gram140_left := by decide +kernel

private def box27658_8_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram138_right 0 0 0 7 (136063243787232) true).map Grid.toRows)
private def box27658_8_gram140_right : Option (Grid 12) := box27658_8_gram140_rightRows.map Grid.ofRows
private theorem box27658_8_gram140_right_eq : splitChild? row27658Orientation.signs box27658_8_gram138_right 0 0 0 7 (136063243787232) true = box27658_8_gram140_right := by decide +kernel

private theorem box27658_8_gram141_run : box27658_8_gram140_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram140_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram140_left

private def box27658_8_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram140_left 0 0 1 7 (-80006588117722) false).map Grid.toRows)
private def box27658_8_gram141_left : Option (Grid 12) := box27658_8_gram141_leftRows.map Grid.ofRows
private theorem box27658_8_gram141_left_eq : splitChild? row27658Orientation.signs box27658_8_gram140_left 0 0 1 7 (-80006588117722) false = box27658_8_gram141_left := by decide +kernel

private def box27658_8_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram140_left 0 0 1 7 (-80006588117722) true).map Grid.toRows)
private def box27658_8_gram141_right : Option (Grid 12) := box27658_8_gram141_rightRows.map Grid.ofRows
private theorem box27658_8_gram141_right_eq : splitChild? row27658Orientation.signs box27658_8_gram140_left 0 0 1 7 (-80006588117722) true = box27658_8_gram141_right := by decide +kernel

private def box27658_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram141_left.bind (run row27658Orientation.signs 3 0x435054715071))).map Grid.toRows)
private def box27658_8_gram142_run0 : Option (Grid 12) := box27658_8_gram142_run0Rows.map Grid.ofRows
private theorem box27658_8_gram142_run0_eq : (box27658_8_gram141_left.bind (run row27658Orientation.signs 3 0x435054715071)) = box27658_8_gram142_run0 := by decide +kernel

private theorem box27658_8_gram142_run : box27658_8_gram141_left.bind (run row27658Orientation.signs 3 0x435054715071) = box27658_8_gram142_run0 :=
  box27658_8_gram142_run0_eq

private def box27658_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram142_run0 0 0 0 7 (124684326300591) false).map Grid.toRows)
private def box27658_8_gram142_left : Option (Grid 12) := box27658_8_gram142_leftRows.map Grid.ofRows
private theorem box27658_8_gram142_left_eq : splitChild? row27658Orientation.signs box27658_8_gram142_run0 0 0 0 7 (124684326300591) false = box27658_8_gram142_left := by decide +kernel

private def box27658_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram142_run0 0 0 0 7 (124684326300591) true).map Grid.toRows)
private def box27658_8_gram142_right : Option (Grid 12) := box27658_8_gram142_rightRows.map Grid.ofRows
private theorem box27658_8_gram142_right_eq : splitChild? row27658Orientation.signs box27658_8_gram142_run0 0 0 0 7 (124684326300591) true = box27658_8_gram142_right := by decide +kernel

private def box27658_8_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram142_left.bind (run row27658Orientation.signs 10 0xb193954053414031b38486727632437132707310))).map Grid.toRows)
private def box27658_8_gram143_run0 : Option (Grid 12) := box27658_8_gram143_run0Rows.map Grid.ofRows
private theorem box27658_8_gram143_run0_eq : (box27658_8_gram142_left.bind (run row27658Orientation.signs 10 0xb193954053414031b38486727632437132707310)) = box27658_8_gram143_run0 := by decide +kernel

private theorem box27658_8_gram143_run : box27658_8_gram142_left.bind (run row27658Orientation.signs 10 0xb193954053414031b38486727632437132707310) = box27658_8_gram143_run0 :=
  box27658_8_gram143_run0_eq

private def box27658_8_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram143_run0 0 0 1 7 (-85784143489685) false).map Grid.toRows)
private def box27658_8_gram143_left : Option (Grid 12) := box27658_8_gram143_leftRows.map Grid.ofRows
private theorem box27658_8_gram143_left_eq : splitChild? row27658Orientation.signs box27658_8_gram143_run0 0 0 1 7 (-85784143489685) false = box27658_8_gram143_left := by decide +kernel

private def box27658_8_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram143_run0 0 0 1 7 (-85784143489685) true).map Grid.toRows)
private def box27658_8_gram143_right : Option (Grid 12) := box27658_8_gram143_rightRows.map Grid.ofRows
private theorem box27658_8_gram143_right_eq : splitChild? row27658Orientation.signs box27658_8_gram143_run0 0 0 1 7 (-85784143489685) true = box27658_8_gram143_right := by decide +kernel

private def box27658_8_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram143_left.bind (run row27658Orientation.signs 27 0x9563635265bab5a6b6a5b695b5936532954065bab695b5936573527390535341504140319540b3849053763254714371507132707310))).map Grid.toRows)
private def box27658_8_gram144_run0 : Option (Grid 12) := box27658_8_gram144_run0Rows.map Grid.ofRows
private theorem box27658_8_gram144_run0_eq : (box27658_8_gram143_left.bind (run row27658Orientation.signs 27 0x9563635265bab5a6b6a5b695b5936532954065bab695b5936573527390535341504140319540b3849053763254714371507132707310)) = box27658_8_gram144_run0 := by decide +kernel

private theorem box27658_8_gram144_run : box27658_8_gram143_left.bind (run row27658Orientation.signs 27 0x9563635265bab5a6b6a5b695b5936532954065bab695b5936573527390535341504140319540b3849053763254714371507132707310) = box27658_8_gram144_run0 :=
  box27658_8_gram144_run0_eq

def box27658_8_gram144 : Tree 12 := .close 27 0x9563635265bab5a6b6a5b695b5936532954065bab695b5936573527390535341504140319540b3849053763254714371507132707310
private theorem box27658_8_gram144_checked : box27658_8_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram143_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram144_run (by decide +kernel)

private def box27658_8_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram143_right.bind (run row27658Orientation.signs 16 0x9540b59390539540905350314250534140319540b38490538471547143715071))).map Grid.toRows)
private def box27658_8_gram145_run0 : Option (Grid 12) := box27658_8_gram145_run0Rows.map Grid.ofRows
private theorem box27658_8_gram145_run0_eq : (box27658_8_gram143_right.bind (run row27658Orientation.signs 16 0x9540b59390539540905350314250534140319540b38490538471547143715071)) = box27658_8_gram145_run0 := by decide +kernel

private theorem box27658_8_gram145_run : box27658_8_gram143_right.bind (run row27658Orientation.signs 16 0x9540b59390539540905350314250534140319540b38490538471547143715071) = box27658_8_gram145_run0 :=
  box27658_8_gram145_run0_eq

private def box27658_8_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram145_run0 0 0 0 7 (118994867557271) false).map Grid.toRows)
private def box27658_8_gram145_left : Option (Grid 12) := box27658_8_gram145_leftRows.map Grid.ofRows
private theorem box27658_8_gram145_left_eq : splitChild? row27658Orientation.signs box27658_8_gram145_run0 0 0 0 7 (118994867557271) false = box27658_8_gram145_left := by decide +kernel

private def box27658_8_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram145_run0 0 0 0 7 (118994867557271) true).map Grid.toRows)
private def box27658_8_gram145_right : Option (Grid 12) := box27658_8_gram145_rightRows.map Grid.ofRows
private theorem box27658_8_gram145_right_eq : splitChild? row27658Orientation.signs box27658_8_gram145_run0 0 0 0 7 (118994867557271) true = box27658_8_gram145_right := by decide +kernel

private def box27658_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram145_left.bind (run row27658Orientation.signs 8 0xb5935031954053414031b38443717310))).map Grid.toRows)
private def box27658_8_gram146_run0 : Option (Grid 12) := box27658_8_gram146_run0Rows.map Grid.ofRows
private theorem box27658_8_gram146_run0_eq : (box27658_8_gram145_left.bind (run row27658Orientation.signs 8 0xb5935031954053414031b38443717310)) = box27658_8_gram146_run0 := by decide +kernel

private theorem box27658_8_gram146_run : box27658_8_gram145_left.bind (run row27658Orientation.signs 8 0xb5935031954053414031b38443717310) = box27658_8_gram146_run0 :=
  box27658_8_gram146_run0_eq

private def box27658_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram146_run0 0 0 1 7 (-82895365803704) false).map Grid.toRows)
private def box27658_8_gram146_left : Option (Grid 12) := box27658_8_gram146_leftRows.map Grid.ofRows
private theorem box27658_8_gram146_left_eq : splitChild? row27658Orientation.signs box27658_8_gram146_run0 0 0 1 7 (-82895365803704) false = box27658_8_gram146_left := by decide +kernel

private def box27658_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram146_run0 0 0 1 7 (-82895365803704) true).map Grid.toRows)
private def box27658_8_gram146_right : Option (Grid 12) := box27658_8_gram146_rightRows.map Grid.ofRows
private theorem box27658_8_gram146_right_eq : splitChild? row27658Orientation.signs box27658_8_gram146_run0 0 0 1 7 (-82895365803704) true = box27658_8_gram146_right := by decide +kernel

private def box27658_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram146_left.bind (run row27658Orientation.signs 27 0x2175217452636352427065bab6a5b695b593527365325341954065bab695b38465735273905376325471437150714071327021707310))).map Grid.toRows)
private def box27658_8_gram147_run0 : Option (Grid 12) := box27658_8_gram147_run0Rows.map Grid.ofRows
private theorem box27658_8_gram147_run0_eq : (box27658_8_gram146_left.bind (run row27658Orientation.signs 27 0x2175217452636352427065bab6a5b695b593527365325341954065bab695b38465735273905376325471437150714071327021707310)) = box27658_8_gram147_run0 := by decide +kernel

private theorem box27658_8_gram147_run : box27658_8_gram146_left.bind (run row27658Orientation.signs 27 0x2175217452636352427065bab6a5b695b593527365325341954065bab695b38465735273905376325471437150714071327021707310) = box27658_8_gram147_run0 :=
  box27658_8_gram147_run0_eq

def box27658_8_gram147 : Tree 12 := .close 27 0x2175217452636352427065bab6a5b695b593527365325341954065bab695b38465735273905376325471437150714071327021707310
private theorem box27658_8_gram147_checked : box27658_8_gram147.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram146_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram147_run (by decide +kernel)

private def box27658_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram146_right.bind (run row27658Orientation.signs 29 0xb2a5a265b2846532b281827152714271217065bab6952174b59365325341b2909270427097409540b384b0835273807354714371407132707310))).map Grid.toRows)
private def box27658_8_gram148_run0 : Option (Grid 12) := box27658_8_gram148_run0Rows.map Grid.ofRows
private theorem box27658_8_gram148_run0_eq : (box27658_8_gram146_right.bind (run row27658Orientation.signs 29 0xb2a5a265b2846532b281827152714271217065bab6952174b59365325341b2909270427097409540b384b0835273807354714371407132707310)) = box27658_8_gram148_run0 := by decide +kernel

private theorem box27658_8_gram148_run : box27658_8_gram146_right.bind (run row27658Orientation.signs 29 0xb2a5a265b2846532b281827152714271217065bab6952174b59365325341b2909270427097409540b384b0835273807354714371407132707310) = box27658_8_gram148_run0 :=
  box27658_8_gram148_run0_eq

def box27658_8_gram148 : Tree 12 := .close 29 0xb2a5a265b2846532b281827152714271217065bab6952174b59365325341b2909270427097409540b384b0835273807354714371407132707310
private theorem box27658_8_gram148_checked : box27658_8_gram148.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram146_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram148_run (by decide +kernel)

def box27658_8_gram146 : Tree 12 := .split 8 0xb5935031954053414031b38443717310 1 7 (-82895365803704) box27658_8_gram147 box27658_8_gram148
private theorem box27658_8_gram146_checked : box27658_8_gram146.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram145_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram146_run box27658_8_gram146_left_eq box27658_8_gram146_right_eq box27658_8_gram147_checked box27658_8_gram148_checked

private def box27658_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram145_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b193956363526532b7409540914065ba86b9b6a5b6959174b593b08352739053653286715341403198409740954065bab695b38465735273617390537632437180715071407132707310))).map Grid.toRows)
private def box27658_8_gram149_run0 : Option (Grid 12) := box27658_8_gram149_run0Rows.map Grid.ofRows
private theorem box27658_8_gram149_run0_eq : (box27658_8_gram145_right.bind (run row27658Orientation.signs 32 0xb186b176b6a56175b593b193956363526532b7409540914065ba86b9b6a5b6959174b593b08352739053653286715341403198409740954065bab695b38465735273617390537632437180715071407132707310)) = box27658_8_gram149_run0 := by decide +kernel

private def box27658_8_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram149_run0.bind (run row27658Orientation.signs 10 0xb186b176b6a56175b593b193956363526532b740))).map Grid.toRows)
private def box27658_8_gram149_run32 : Option (Grid 12) := box27658_8_gram149_run32Rows.map Grid.ofRows
private theorem box27658_8_gram149_run32_eq : (box27658_8_gram149_run0.bind (run row27658Orientation.signs 10 0xb186b176b6a56175b593b193956363526532b740)) = box27658_8_gram149_run32 := by decide +kernel

private theorem box27658_8_gram149_run : box27658_8_gram145_right.bind (run row27658Orientation.signs 42 0xb186b176b6a56175b593b193956363526532b7409540914065ba86b9b6a5b6959174b593b08352739053653286715341403198409740954065bab695b38465735273617390537632437180715071407132707310) = box27658_8_gram149_run32 :=
  run_from_eq row27658Orientation.signs 32 10 0xb186b176b6a56175b593b193956363526532b7409540914065ba86b9b6a5b6959174b593b08352739053653286715341403198409740954065bab695b38465735273617390537632437180715071407132707310 box27658_8_gram149_run0_eq (box27658_8_gram149_run32_eq)

def box27658_8_gram149 : Tree 12 := .close 42 0xb186b176b6a56175b593b193956363526532b7409540914065ba86b9b6a5b6959174b593b08352739053653286715341403198409740954065bab695b38465735273617390537632437180715071407132707310
private theorem box27658_8_gram149_checked : box27658_8_gram149.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram145_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram149_run (by decide +kernel)

def box27658_8_gram145 : Tree 12 := .split 16 0x9540b59390539540905350314250534140319540b38490538471547143715071 0 7 (118994867557271) box27658_8_gram146 box27658_8_gram149
private theorem box27658_8_gram145_checked : box27658_8_gram145.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram143_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram145_run box27658_8_gram145_left_eq box27658_8_gram145_right_eq box27658_8_gram146_checked box27658_8_gram149_checked

def box27658_8_gram143 : Tree 12 := .split 10 0xb193954053414031b38486727632437132707310 1 7 (-85784143489685) box27658_8_gram144 box27658_8_gram145
private theorem box27658_8_gram143_checked : box27658_8_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram142_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram143_run box27658_8_gram143_left_eq box27658_8_gram143_right_eq box27658_8_gram144_checked box27658_8_gram145_checked

private def box27658_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram142_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_8_gram150_run0 : Option (Grid 12) := box27658_8_gram150_run0Rows.map Grid.ofRows
private theorem box27658_8_gram150_run0_eq : (box27658_8_gram142_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_8_gram150_run0 := by decide +kernel

private theorem box27658_8_gram150_run : box27658_8_gram142_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_8_gram150_run0 :=
  box27658_8_gram150_run0_eq

def box27658_8_gram150 : Tree 12 := .close 1 0x7210
private theorem box27658_8_gram150_checked : box27658_8_gram150.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram142_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram150_run (by decide +kernel)

def box27658_8_gram142 : Tree 12 := .split 3 0x435054715071 0 7 (124684326300591) box27658_8_gram143 box27658_8_gram150
private theorem box27658_8_gram142_checked : box27658_8_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram141_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram142_run box27658_8_gram142_left_eq box27658_8_gram142_right_eq box27658_8_gram143_checked box27658_8_gram150_checked

private def box27658_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram141_right.bind (run row27658Orientation.signs 5 0xb3844350954054715071))).map Grid.toRows)
private def box27658_8_gram151_run0 : Option (Grid 12) := box27658_8_gram151_run0Rows.map Grid.ofRows
private theorem box27658_8_gram151_run0_eq : (box27658_8_gram141_right.bind (run row27658Orientation.signs 5 0xb3844350954054715071)) = box27658_8_gram151_run0 := by decide +kernel

private theorem box27658_8_gram151_run : box27658_8_gram141_right.bind (run row27658Orientation.signs 5 0xb3844350954054715071) = box27658_8_gram151_run0 :=
  box27658_8_gram151_run0_eq

private def box27658_8_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram151_run0 0 0 0 7 (124684326300591) false).map Grid.toRows)
private def box27658_8_gram151_left : Option (Grid 12) := box27658_8_gram151_leftRows.map Grid.ofRows
private theorem box27658_8_gram151_left_eq : splitChild? row27658Orientation.signs box27658_8_gram151_run0 0 0 0 7 (124684326300591) false = box27658_8_gram151_left := by decide +kernel

private def box27658_8_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram151_run0 0 0 0 7 (124684326300591) true).map Grid.toRows)
private def box27658_8_gram151_right : Option (Grid 12) := box27658_8_gram151_rightRows.map Grid.ofRows
private theorem box27658_8_gram151_right_eq : splitChild? row27658Orientation.signs box27658_8_gram151_run0 0 0 0 7 (124684326300591) true = box27658_8_gram151_right := by decide +kernel

private theorem box27658_8_gram152_run : box27658_8_gram151_left.bind (run row27658Orientation.signs 0 0x0) = box27658_8_gram151_left :=
  run_from_zero row27658Orientation.signs 0 box27658_8_gram151_left

private def box27658_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram151_left 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27658_8_gram152_left : Option (Grid 12) := box27658_8_gram152_leftRows.map Grid.ofRows
private theorem box27658_8_gram152_left_eq : splitChild? row27658Orientation.signs box27658_8_gram151_left 0 0 1 7 (-74229032745759) false = box27658_8_gram152_left := by decide +kernel

private def box27658_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram151_left 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27658_8_gram152_right : Option (Grid 12) := box27658_8_gram152_rightRows.map Grid.ofRows
private theorem box27658_8_gram152_right_eq : splitChild? row27658Orientation.signs box27658_8_gram151_left 0 0 1 7 (-74229032745759) true = box27658_8_gram152_right := by decide +kernel

private def box27658_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram152_left.bind (run row27658Orientation.signs 13 0x90539540905340319540b0839753847154714371807150717310))).map Grid.toRows)
private def box27658_8_gram153_run0 : Option (Grid 12) := box27658_8_gram153_run0Rows.map Grid.ofRows
private theorem box27658_8_gram153_run0_eq : (box27658_8_gram152_left.bind (run row27658Orientation.signs 13 0x90539540905340319540b0839753847154714371807150717310)) = box27658_8_gram153_run0 := by decide +kernel

private theorem box27658_8_gram153_run : box27658_8_gram152_left.bind (run row27658Orientation.signs 13 0x90539540905340319540b0839753847154714371807150717310) = box27658_8_gram153_run0 :=
  box27658_8_gram153_run0_eq

private def box27658_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram153_run0 0 0 0 7 (118994867557271) false).map Grid.toRows)
private def box27658_8_gram153_left : Option (Grid 12) := box27658_8_gram153_leftRows.map Grid.ofRows
private theorem box27658_8_gram153_left_eq : splitChild? row27658Orientation.signs box27658_8_gram153_run0 0 0 0 7 (118994867557271) false = box27658_8_gram153_left := by decide +kernel

private def box27658_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram153_run0 0 0 0 7 (118994867557271) true).map Grid.toRows)
private def box27658_8_gram153_right : Option (Grid 12) := box27658_8_gram153_rightRows.map Grid.ofRows
private theorem box27658_8_gram153_right_eq : splitChild? row27658Orientation.signs box27658_8_gram153_run0 0 0 0 7 (118994867557271) true = box27658_8_gram153_right := by decide +kernel

private def box27658_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram153_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b68386736152b321954065ba86b9b296b62198706197b296b284b1849174b193b67392539053863265326132b281827152714271534186212170b7409740b5409540914021308620b384b08491745074b193b28382739173617380736073425390537632537143714071327097407310))).map Grid.toRows)
private def box27658_8_gram154_run0 : Option (Grid 12) := box27658_8_gram154_run0Rows.map Grid.ofRows
private theorem box27658_8_gram154_run0_eq : (box27658_8_gram153_left.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b68386736152b321954065ba86b9b296b62198706197b296b284b1849174b193b67392539053863265326132b281827152714271534186212170b7409740b5409540914021308620b384b08491745074b193b28382739173617380736073425390537632537143714071327097407310)) = box27658_8_gram154_run0 := by decide +kernel

private def box27658_8_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram154_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b68386736152b321954065ba86b9b296b62198706197b296b284b1849174b193b67392539053863265326132b2818271))).map Grid.toRows)
private def box27658_8_gram154_run32 : Option (Grid 12) := box27658_8_gram154_run32Rows.map Grid.ofRows
private theorem box27658_8_gram154_run32_eq : (box27658_8_gram154_run0.bind (run row27658Orientation.signs 32 0x21b8b1a6b296b6a561759265a165b593b68386736152b321954065ba86b9b296b62198706197b296b284b1849174b193b67392539053863265326132b2818271)) = box27658_8_gram154_run32 := by decide +kernel

private theorem box27658_8_gram154_run : box27658_8_gram153_left.bind (run row27658Orientation.signs 64 0x21b8b1a6b296b6a561759265a165b593b68386736152b321954065ba86b9b296b62198706197b296b284b1849174b193b67392539053863265326132b281827152714271534186212170b7409740b5409540914021308620b384b08491745074b193b28382739173617380736073425390537632537143714071327097407310) = box27658_8_gram154_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x21b8b1a6b296b6a561759265a165b593b68386736152b321954065ba86b9b296b62198706197b296b284b1849174b193b67392539053863265326132b281827152714271534186212170b7409740b5409540914021308620b384b08491745074b193b28382739173617380736073425390537632537143714071327097407310 box27658_8_gram154_run0_eq (box27658_8_gram154_run32_eq)

def box27658_8_gram154 : Tree 12 := .close 64 0x21b8b1a6b296b6a561759265a165b593b68386736152b321954065ba86b9b296b62198706197b296b284b1849174b193b67392539053863265326132b281827152714271534186212170b7409740b5409540914021308620b384b08491745074b193b28382739173617380736073425390537632537143714071327097407310
private theorem box27658_8_gram154_checked : box27658_8_gram154.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram153_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram154_run (by decide +kernel)

private def box27658_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram153_right.bind (run row27658Orientation.signs 12 0x95409053b193534140314250b38491744371507197407310))).map Grid.toRows)
private def box27658_8_gram155_run0 : Option (Grid 12) := box27658_8_gram155_run0Rows.map Grid.ofRows
private theorem box27658_8_gram155_run0_eq : (box27658_8_gram153_right.bind (run row27658Orientation.signs 12 0x95409053b193534140314250b38491744371507197407310)) = box27658_8_gram155_run0 := by decide +kernel

private theorem box27658_8_gram155_run : box27658_8_gram153_right.bind (run row27658Orientation.signs 12 0x95409053b193534140314250b38491744371507197407310) = box27658_8_gram155_run0 :=
  box27658_8_gram155_run0_eq

private def box27658_8_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram155_run0 0 0 1 7 (-77117810431741) false).map Grid.toRows)
private def box27658_8_gram155_left : Option (Grid 12) := box27658_8_gram155_leftRows.map Grid.ofRows
private theorem box27658_8_gram155_left_eq : splitChild? row27658Orientation.signs box27658_8_gram155_run0 0 0 1 7 (-77117810431741) false = box27658_8_gram155_left := by decide +kernel

private def box27658_8_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram155_run0 0 0 1 7 (-77117810431741) true).map Grid.toRows)
private def box27658_8_gram155_right : Option (Grid 12) := box27658_8_gram155_rightRows.map Grid.ofRows
private theorem box27658_8_gram155_right_eq : splitChild? row27658Orientation.signs box27658_8_gram155_run0 0 0 1 7 (-77117810431741) true = box27658_8_gram155_right := by decide +kernel

private def box27658_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram155_left.bind (run row27658Orientation.signs 32 0x706276b1b781b176b6a560956175b593b1936532b781b7409540914065bab695b0849174b59352739053653253415041403197409540b384b1845273617390537632847154714371507132707310))).map Grid.toRows)
private def box27658_8_gram156_run0 : Option (Grid 12) := box27658_8_gram156_run0Rows.map Grid.ofRows
private theorem box27658_8_gram156_run0_eq : (box27658_8_gram155_left.bind (run row27658Orientation.signs 32 0x706276b1b781b176b6a560956175b593b1936532b781b7409540914065bab695b0849174b59352739053653253415041403197409540b384b1845273617390537632847154714371507132707310)) = box27658_8_gram156_run0 := by decide +kernel

private def box27658_8_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram156_run0.bind (run row27658Orientation.signs 7 0x706276b1b781b176b6a560956175))).map Grid.toRows)
private def box27658_8_gram156_run32 : Option (Grid 12) := box27658_8_gram156_run32Rows.map Grid.ofRows
private theorem box27658_8_gram156_run32_eq : (box27658_8_gram156_run0.bind (run row27658Orientation.signs 7 0x706276b1b781b176b6a560956175)) = box27658_8_gram156_run32 := by decide +kernel

private theorem box27658_8_gram156_run : box27658_8_gram155_left.bind (run row27658Orientation.signs 39 0x706276b1b781b176b6a560956175b593b1936532b781b7409540914065bab695b0849174b59352739053653253415041403197409540b384b1845273617390537632847154714371507132707310) = box27658_8_gram156_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0x706276b1b781b176b6a560956175b593b1936532b781b7409540914065bab695b0849174b59352739053653253415041403197409540b384b1845273617390537632847154714371507132707310 box27658_8_gram156_run0_eq (box27658_8_gram156_run32_eq)

def box27658_8_gram156 : Tree 12 := .close 39 0x706276b1b781b176b6a560956175b593b1936532b781b7409540914065bab695b0849174b59352739053653253415041403197409540b384b1845273617390537632847154714371507132707310
private theorem box27658_8_gram156_checked : box27658_8_gram156.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram155_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram156_run (by decide +kernel)

private def box27658_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram155_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284526363526532b281827152714271217065ba2174b593b673b7815341b29092704270b7409540b384b184b084905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_8_gram157_run0 : Option (Grid 12) := box27658_8_gram157_run0Rows.map Grid.ofRows
private theorem box27658_8_gram157_run0_eq : (box27658_8_gram155_right.bind (run row27658Orientation.signs 32 0xb2a5a265b284526363526532b281827152714271217065ba2174b593b673b7815341b29092704270b7409540b384b184b084905376328471547143715071407132707310)) = box27658_8_gram157_run0 := by decide +kernel

private def box27658_8_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram157_run0.bind (run row27658Orientation.signs 2 0xb2a5a265))).map Grid.toRows)
private def box27658_8_gram157_run32 : Option (Grid 12) := box27658_8_gram157_run32Rows.map Grid.ofRows
private theorem box27658_8_gram157_run32_eq : (box27658_8_gram157_run0.bind (run row27658Orientation.signs 2 0xb2a5a265)) = box27658_8_gram157_run32 := by decide +kernel

private theorem box27658_8_gram157_run : box27658_8_gram155_right.bind (run row27658Orientation.signs 34 0xb2a5a265b284526363526532b281827152714271217065ba2174b593b673b7815341b29092704270b7409540b384b184b084905376328471547143715071407132707310) = box27658_8_gram157_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0xb2a5a265b284526363526532b281827152714271217065ba2174b593b673b7815341b29092704270b7409540b384b184b084905376328471547143715071407132707310 box27658_8_gram157_run0_eq (box27658_8_gram157_run32_eq)

def box27658_8_gram157 : Tree 12 := .close 34 0xb2a5a265b284526363526532b281827152714271217065ba2174b593b673b7815341b29092704270b7409540b384b184b084905376328471547143715071407132707310
private theorem box27658_8_gram157_checked : box27658_8_gram157.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram155_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram157_run (by decide +kernel)

def box27658_8_gram155 : Tree 12 := .split 12 0x95409053b193534140314250b38491744371507197407310 1 7 (-77117810431741) box27658_8_gram156 box27658_8_gram157
private theorem box27658_8_gram155_checked : box27658_8_gram155.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram153_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram155_run box27658_8_gram155_left_eq box27658_8_gram155_right_eq box27658_8_gram156_checked box27658_8_gram157_checked

def box27658_8_gram153 : Tree 12 := .split 13 0x90539540905340319540b0839753847154714371807150717310 0 7 (118994867557271) box27658_8_gram154 box27658_8_gram155
private theorem box27658_8_gram153_checked : box27658_8_gram153.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram152_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram153_run box27658_8_gram153_left_eq box27658_8_gram153_right_eq box27658_8_gram154_checked box27658_8_gram155_checked

private def box27658_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram152_right.bind (run row27658Orientation.signs 31 0xb184b19391749740b384217490535341b2909270427043509540b0845074425390534071534140319540b083807397538471547153714371507132707310))).map Grid.toRows)
private def box27658_8_gram158_run0 : Option (Grid 12) := box27658_8_gram158_run0Rows.map Grid.ofRows
private theorem box27658_8_gram158_run0_eq : (box27658_8_gram152_right.bind (run row27658Orientation.signs 31 0xb184b19391749740b384217490535341b2909270427043509540b0845074425390534071534140319540b083807397538471547153714371507132707310)) = box27658_8_gram158_run0 := by decide +kernel

private theorem box27658_8_gram158_run : box27658_8_gram152_right.bind (run row27658Orientation.signs 31 0xb184b19391749740b384217490535341b2909270427043509540b0845074425390534071534140319540b083807397538471547153714371507132707310) = box27658_8_gram158_run0 :=
  box27658_8_gram158_run0_eq

private def box27658_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram158_run0 0 0 0 7 (118994867557271) false).map Grid.toRows)
private def box27658_8_gram158_left : Option (Grid 12) := box27658_8_gram158_leftRows.map Grid.ofRows
private theorem box27658_8_gram158_left_eq : splitChild? row27658Orientation.signs box27658_8_gram158_run0 0 0 0 7 (118994867557271) false = box27658_8_gram158_left := by decide +kernel

private def box27658_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram158_run0 0 0 0 7 (118994867557271) true).map Grid.toRows)
private def box27658_8_gram158_right : Option (Grid 12) := box27658_8_gram158_rightRows.map Grid.ofRows
private theorem box27658_8_gram158_right_eq : splitChild? row27658Orientation.signs box27658_8_gram158_run0 0 0 0 7 (118994867557271) true = box27658_8_gram158_right := by decide +kernel

private def box27658_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram158_left.bind (run row27658Orientation.signs 32 0xb48282b1b28184718271b296b1849253813284715341b621827042709540b296b284b18480739253b64364728072763281326132b28143718271527142714071327021707310))).map Grid.toRows)
private def box27658_8_gram159_run0 : Option (Grid 12) := box27658_8_gram159_run0Rows.map Grid.ofRows
private theorem box27658_8_gram159_run0_eq : (box27658_8_gram158_left.bind (run row27658Orientation.signs 32 0xb48282b1b28184718271b296b1849253813284715341b621827042709540b296b284b18480739253b64364728072763281326132b28143718271527142714071327021707310)) = box27658_8_gram159_run0 := by decide +kernel

private def box27658_8_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram159_run0.bind (run row27658Orientation.signs 3 0xb48282b1b281))).map Grid.toRows)
private def box27658_8_gram159_run32 : Option (Grid 12) := box27658_8_gram159_run32Rows.map Grid.ofRows
private theorem box27658_8_gram159_run32_eq : (box27658_8_gram159_run0.bind (run row27658Orientation.signs 3 0xb48282b1b281)) = box27658_8_gram159_run32 := by decide +kernel

private theorem box27658_8_gram159_run : box27658_8_gram158_left.bind (run row27658Orientation.signs 35 0xb48282b1b28184718271b296b1849253813284715341b621827042709540b296b284b18480739253b64364728072763281326132b28143718271527142714071327021707310) = box27658_8_gram159_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0xb48282b1b28184718271b296b1849253813284715341b621827042709540b296b284b18480739253b64364728072763281326132b28143718271527142714071327021707310 box27658_8_gram159_run0_eq (box27658_8_gram159_run32_eq)

def box27658_8_gram159 : Tree 12 := .close 35 0xb48282b1b28184718271b296b1849253813284715341b621827042709540b296b284b18480739253b64364728072763281326132b28143718271527142714071327021707310
private theorem box27658_8_gram159_checked : box27658_8_gram159.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram158_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram159_run (by decide +kernel)

private def box27658_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram158_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a561759265b593b721b621b32165bab5a6b2969253b621954065ba6197b296b2849174b67392539053653261328271527142715341b290927042702170b7409740b54095402130b084807390537632437180715071407132707310))).map Grid.toRows)
private def box27658_8_gram160_run0 : Option (Grid 12) := box27658_8_gram160_run0Rows.map Grid.ofRows
private theorem box27658_8_gram160_run0_eq : (box27658_8_gram158_right.bind (run row27658Orientation.signs 32 0x21b8b296b176b6a561759265b593b721b621b32165bab5a6b2969253b621954065ba6197b296b2849174b67392539053653261328271527142715341b290927042702170b7409740b54095402130b084807390537632437180715071407132707310)) = box27658_8_gram160_run0 := by decide +kernel

private def box27658_8_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram160_run0.bind (run row27658Orientation.signs 17 0x21b8b296b176b6a561759265b593b721b621b32165bab5a6b2969253b621954065ba))).map Grid.toRows)
private def box27658_8_gram160_run32 : Option (Grid 12) := box27658_8_gram160_run32Rows.map Grid.ofRows
private theorem box27658_8_gram160_run32_eq : (box27658_8_gram160_run0.bind (run row27658Orientation.signs 17 0x21b8b296b176b6a561759265b593b721b621b32165bab5a6b2969253b621954065ba)) = box27658_8_gram160_run32 := by decide +kernel

private theorem box27658_8_gram160_run : box27658_8_gram158_right.bind (run row27658Orientation.signs 49 0x21b8b296b176b6a561759265b593b721b621b32165bab5a6b2969253b621954065ba6197b296b2849174b67392539053653261328271527142715341b290927042702170b7409740b54095402130b084807390537632437180715071407132707310) = box27658_8_gram160_run32 :=
  run_from_eq row27658Orientation.signs 32 17 0x21b8b296b176b6a561759265b593b721b621b32165bab5a6b2969253b621954065ba6197b296b2849174b67392539053653261328271527142715341b290927042702170b7409740b54095402130b084807390537632437180715071407132707310 box27658_8_gram160_run0_eq (box27658_8_gram160_run32_eq)

def box27658_8_gram160 : Tree 12 := .close 49 0x21b8b296b176b6a561759265b593b721b621b32165bab5a6b2969253b621954065ba6197b296b2849174b67392539053653261328271527142715341b290927042702170b7409740b54095402130b084807390537632437180715071407132707310
private theorem box27658_8_gram160_checked : box27658_8_gram160.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram158_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram160_run (by decide +kernel)

def box27658_8_gram158 : Tree 12 := .split 31 0xb184b19391749740b384217490535341b2909270427043509540b0845074425390534071534140319540b083807397538471547153714371507132707310 0 7 (118994867557271) box27658_8_gram159 box27658_8_gram160
private theorem box27658_8_gram158_checked : box27658_8_gram158.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram152_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram158_run box27658_8_gram158_left_eq box27658_8_gram158_right_eq box27658_8_gram159_checked box27658_8_gram160_checked

def box27658_8_gram152 : Tree 12 := .split 0 0x0 1 7 (-74229032745759) box27658_8_gram153 box27658_8_gram158
private theorem box27658_8_gram152_checked : box27658_8_gram152.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram151_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram152_run box27658_8_gram152_left_eq box27658_8_gram152_right_eq box27658_8_gram153_checked box27658_8_gram158_checked

private def box27658_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram151_right.bind (run row27658Orientation.signs 28 0x9540b19390535341b38491744031435097409540914090535341403143509540b08397539053534140318672763243718071507132707310))).map Grid.toRows)
private def box27658_8_gram161_run0 : Option (Grid 12) := box27658_8_gram161_run0Rows.map Grid.ofRows
private theorem box27658_8_gram161_run0_eq : (box27658_8_gram151_right.bind (run row27658Orientation.signs 28 0x9540b19390535341b38491744031435097409540914090535341403143509540b08397539053534140318672763243718071507132707310)) = box27658_8_gram161_run0 := by decide +kernel

private theorem box27658_8_gram161_run : box27658_8_gram151_right.bind (run row27658Orientation.signs 28 0x9540b19390535341b38491744031435097409540914090535341403143509540b08397539053534140318672763243718071507132707310) = box27658_8_gram161_run0 :=
  box27658_8_gram161_run0_eq

private def box27658_8_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram161_run0 0 0 1 7 (-74229032745759) false).map Grid.toRows)
private def box27658_8_gram161_left : Option (Grid 12) := box27658_8_gram161_leftRows.map Grid.ofRows
private theorem box27658_8_gram161_left_eq : splitChild? row27658Orientation.signs box27658_8_gram161_run0 0 0 1 7 (-74229032745759) false = box27658_8_gram161_left := by decide +kernel

private def box27658_8_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram161_run0 0 0 1 7 (-74229032745759) true).map Grid.toRows)
private def box27658_8_gram161_right : Option (Grid 12) := box27658_8_gram161_rightRows.map Grid.ofRows
private theorem box27658_8_gram161_right_eq : splitChild? row27658Orientation.signs box27658_8_gram161_run0 0 0 1 7 (-74229032745759) true = box27658_8_gram161_right := by decide +kernel

private def box27658_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram161_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab695917490536532b5909740954065bab695b084b593b08365735273905365325341403182709540b384b1849053a1527632847154714371827180715071327021707310))).map Grid.toRows)
private def box27658_8_gram162_run0 : Option (Grid 12) := box27658_8_gram162_run0Rows.map Grid.ofRows
private theorem box27658_8_gram162_run0_eq : (box27658_8_gram161_left.bind (run row27658Orientation.signs 32 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab695917490536532b5909740954065bab695b084b593b08365735273905365325341403182709540b384b1849053a1527632847154714371827180715071327021707310)) = box27658_8_gram162_run0 := by decide +kernel

private def box27658_8_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram162_run0.bind (run row27658Orientation.signs 32 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab6959174))).map Grid.toRows)
private def box27658_8_gram162_run32 : Option (Grid 12) := box27658_8_gram162_run32Rows.map Grid.ofRows
private theorem box27658_8_gram162_run32_eq : (box27658_8_gram162_run0.bind (run row27658Orientation.signs 32 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab6959174)) = box27658_8_gram162_run32 := by decide +kernel

private def box27658_8_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram162_run32.bind (run row27658Orientation.signs 14 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287))).map Grid.toRows)
private def box27658_8_gram162_run64 : Option (Grid 12) := box27658_8_gram162_run64Rows.map Grid.ofRows
private theorem box27658_8_gram162_run64_eq : (box27658_8_gram162_run32.bind (run row27658Orientation.signs 14 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287)) = box27658_8_gram162_run64 := by decide +kernel

private theorem box27658_8_gram162_run : box27658_8_gram161_left.bind (run row27658Orientation.signs 78 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab695917490536532b5909740954065bab695b084b593b08365735273905365325341403182709540b384b1849053a1527632847154714371827180715071327021707310) = box27658_8_gram162_run64 :=
  run_from_eq row27658Orientation.signs 32 46 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab695917490536532b5909740954065bab695b084b593b08365735273905365325341403182709540b384b1849053a1527632847154714371827180715071327021707310 box27658_8_gram162_run0_eq (run_from_eq row27658Orientation.signs 32 14 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab6959174 box27658_8_gram162_run32_eq (box27658_8_gram162_run64_eq))

def box27658_8_gram162 : Tree 12 := .close 78 0x21b8b1a7b187b7a5b2a5a175b593a763a753b3a2a352b281a3b9b287b2a6a296b6a5a395b193b7639253a950954065bab6a59174b6739053a062a052b7819740954065bab695a265b19390536053b790b5909540914065bab695917490536532b5909740954065bab695b084b593b08365735273905365325341403182709540b384b1849053a1527632847154714371827180715071327021707310
private theorem box27658_8_gram162_checked : box27658_8_gram162.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram161_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram162_run (by decide +kernel)

private def box27658_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram161_right.bind (run row27658Orientation.signs 13 0x95409053b59095409053534140319540b0849053547143715071))).map Grid.toRows)
private def box27658_8_gram163_run0 : Option (Grid 12) := box27658_8_gram163_run0Rows.map Grid.ofRows
private theorem box27658_8_gram163_run0_eq : (box27658_8_gram161_right.bind (run row27658Orientation.signs 13 0x95409053b59095409053534140319540b0849053547143715071)) = box27658_8_gram163_run0 := by decide +kernel

private theorem box27658_8_gram163_run : box27658_8_gram161_right.bind (run row27658Orientation.signs 13 0x95409053b59095409053534140319540b0849053547143715071) = box27658_8_gram163_run0 :=
  box27658_8_gram163_run0_eq

private def box27658_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram163_run0 0 0 0 7 (130373785043911) false).map Grid.toRows)
private def box27658_8_gram163_left : Option (Grid 12) := box27658_8_gram163_leftRows.map Grid.ofRows
private theorem box27658_8_gram163_left_eq : splitChild? row27658Orientation.signs box27658_8_gram163_run0 0 0 0 7 (130373785043911) false = box27658_8_gram163_left := by decide +kernel

private def box27658_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram163_run0 0 0 0 7 (130373785043911) true).map Grid.toRows)
private def box27658_8_gram163_right : Option (Grid 12) := box27658_8_gram163_rightRows.map Grid.ofRows
private theorem box27658_8_gram163_right_eq : splitChild? row27658Orientation.signs box27658_8_gram163_run0 0 0 0 7 (130373785043911) true = box27658_8_gram163_right := by decide +kernel

private def box27658_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram163_left.bind (run row27658Orientation.signs 3 0x403143717310))).map Grid.toRows)
private def box27658_8_gram164_run0 : Option (Grid 12) := box27658_8_gram164_run0Rows.map Grid.ofRows
private theorem box27658_8_gram164_run0_eq : (box27658_8_gram163_left.bind (run row27658Orientation.signs 3 0x403143717310)) = box27658_8_gram164_run0 := by decide +kernel

private theorem box27658_8_gram164_run : box27658_8_gram163_left.bind (run row27658Orientation.signs 3 0x403143717310) = box27658_8_gram164_run0 :=
  box27658_8_gram164_run0_eq

private def box27658_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram164_run0 0 0 1 7 (-71340255059778) false).map Grid.toRows)
private def box27658_8_gram164_left : Option (Grid 12) := box27658_8_gram164_leftRows.map Grid.ofRows
private theorem box27658_8_gram164_left_eq : splitChild? row27658Orientation.signs box27658_8_gram164_run0 0 0 1 7 (-71340255059778) false = box27658_8_gram164_left := by decide +kernel

private def box27658_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram164_run0 0 0 1 7 (-71340255059778) true).map Grid.toRows)
private def box27658_8_gram164_right : Option (Grid 12) := box27658_8_gram164_rightRows.map Grid.ofRows
private theorem box27658_8_gram164_right_eq : splitChild? row27658Orientation.signs box27658_8_gram164_run0 0 0 1 7 (-71340255059778) true = box27658_8_gram164_right := by decide +kernel

private def box27658_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram164_left.bind (run row27658Orientation.signs 32 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b59390536532b290927042709740954065bab593b67352739053b7815341423140318270b7409540b384b184b08490537632847154714371827180715071327021707310))).map Grid.toRows)
private def box27658_8_gram165_run0 : Option (Grid 12) := box27658_8_gram165_run0Rows.map Grid.ofRows
private theorem box27658_8_gram165_run0_eq : (box27658_8_gram164_left.bind (run row27658Orientation.signs 32 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b59390536532b290927042709740954065bab593b67352739053b7815341423140318270b7409540b384b184b08490537632847154714371827180715071327021707310)) = box27658_8_gram165_run0 := by decide +kernel

private def box27658_8_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram165_run0.bind (run row27658Orientation.signs 32 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b5939053))).map Grid.toRows)
private def box27658_8_gram165_run32 : Option (Grid 12) := box27658_8_gram165_run32Rows.map Grid.ofRows
private theorem box27658_8_gram165_run32_eq : (box27658_8_gram165_run0.bind (run row27658Orientation.signs 32 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b5939053)) = box27658_8_gram165_run32 := by decide +kernel

private def box27658_8_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram165_run32.bind (run row27658Orientation.signs 11 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2))).map Grid.toRows)
private def box27658_8_gram165_run64 : Option (Grid 12) := box27658_8_gram165_run64Rows.map Grid.ofRows
private theorem box27658_8_gram165_run64_eq : (box27658_8_gram165_run32.bind (run row27658Orientation.signs 11 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2)) = box27658_8_gram165_run64 := by decide +kernel

private theorem box27658_8_gram165_run : box27658_8_gram164_left.bind (run row27658Orientation.signs 75 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b59390536532b290927042709740954065bab593b67352739053b7815341423140318270b7409540b384b184b08490537632847154714371827180715071327021707310) = box27658_8_gram165_run64 :=
  run_from_eq row27658Orientation.signs 32 43 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b59390536532b290927042709740954065bab593b67352739053b7815341423140318270b7409540b384b184b08490537632847154714371827180715071327021707310 box27658_8_gram165_run0_eq (run_from_eq row27658Orientation.signs 32 11 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b5939053 box27658_8_gram165_run32_eq (box27658_8_gram165_run64_eq))

def box27658_8_gram165 : Tree 12 := .close 75 0x745252bab287b5a6a296b7a5b6a5b695b593a763b3a2a352a950a3b9a296b2a5a062a952a052a296a39592659270a95090536053a062a052b28165bab695a265b593b19360539740954065bab69591742174b59390536532b290927042709740954065bab593b67352739053b7815341423140318270b7409540b384b184b08490537632847154714371827180715071327021707310
private theorem box27658_8_gram165_checked : box27658_8_gram165.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram164_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram165_run (by decide +kernel)

private def box27658_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram164_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b593b193b68386716471645165ba86b9b376b6a56175b59098409540914065bab08491745074b593b673905365326132b781407153414031b74097409540b384b184b084617321738073905376328471547143715071327021707310))).map Grid.toRows)
private def box27658_8_gram166_run0 : Option (Grid 12) := box27658_8_gram166_run0Rows.map Grid.ofRows
private theorem box27658_8_gram166_run0_eq : (box27658_8_gram164_right.bind (run row27658Orientation.signs 32 0xb186b1768176b6a5617586b4b593b193b68386716471645165ba86b9b376b6a56175b59098409540914065bab08491745074b593b673905365326132b781407153414031b74097409540b384b184b084617321738073905376328471547143715071327021707310)) = box27658_8_gram166_run0 := by decide +kernel

private def box27658_8_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram166_run0.bind (run row27658Orientation.signs 20 0xb186b1768176b6a5617586b4b593b193b68386716471645165ba86b9b376b6a56175b59098409540))).map Grid.toRows)
private def box27658_8_gram166_run32 : Option (Grid 12) := box27658_8_gram166_run32Rows.map Grid.ofRows
private theorem box27658_8_gram166_run32_eq : (box27658_8_gram166_run0.bind (run row27658Orientation.signs 20 0xb186b1768176b6a5617586b4b593b193b68386716471645165ba86b9b376b6a56175b59098409540)) = box27658_8_gram166_run32 := by decide +kernel

private theorem box27658_8_gram166_run : box27658_8_gram164_right.bind (run row27658Orientation.signs 52 0xb186b1768176b6a5617586b4b593b193b68386716471645165ba86b9b376b6a56175b59098409540914065bab08491745074b593b673905365326132b781407153414031b74097409540b384b184b084617321738073905376328471547143715071327021707310) = box27658_8_gram166_run32 :=
  run_from_eq row27658Orientation.signs 32 20 0xb186b1768176b6a5617586b4b593b193b68386716471645165ba86b9b376b6a56175b59098409540914065bab08491745074b593b673905365326132b781407153414031b74097409540b384b184b084617321738073905376328471547143715071327021707310 box27658_8_gram166_run0_eq (box27658_8_gram166_run32_eq)

def box27658_8_gram166 : Tree 12 := .close 52 0xb186b1768176b6a5617586b4b593b193b68386716471645165ba86b9b376b6a56175b59098409540914065bab08491745074b593b673905365326132b781407153414031b74097409540b384b184b084617321738073905376328471547143715071327021707310
private theorem box27658_8_gram166_checked : box27658_8_gram166.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram164_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram166_run (by decide +kernel)

def box27658_8_gram164 : Tree 12 := .split 3 0x403143717310 1 7 (-71340255059778) box27658_8_gram165 box27658_8_gram166
private theorem box27658_8_gram164_checked : box27658_8_gram164.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram163_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram164_run box27658_8_gram164_left_eq box27658_8_gram164_right_eq box27658_8_gram165_checked box27658_8_gram166_checked

private def box27658_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram163_right.bind (run row27658Orientation.signs 32 0xb781b761b176b6a56175b1936532b781b790b59097409540914065bab6959174b593b193b0835273905365325341403197409540914065bab695b384b0845273617390537632653243718071507132707310))).map Grid.toRows)
private def box27658_8_gram167_run0 : Option (Grid 12) := box27658_8_gram167_run0Rows.map Grid.ofRows
private theorem box27658_8_gram167_run0_eq : (box27658_8_gram163_right.bind (run row27658Orientation.signs 32 0xb781b761b176b6a56175b1936532b781b790b59097409540914065bab6959174b593b193b0835273905365325341403197409540914065bab695b384b0845273617390537632653243718071507132707310)) = box27658_8_gram167_run0 := by decide +kernel

private def box27658_8_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram167_run0.bind (run row27658Orientation.signs 9 0xb781b761b176b6a56175b1936532b781b790))).map Grid.toRows)
private def box27658_8_gram167_run32 : Option (Grid 12) := box27658_8_gram167_run32Rows.map Grid.ofRows
private theorem box27658_8_gram167_run32_eq : (box27658_8_gram167_run0.bind (run row27658Orientation.signs 9 0xb781b761b176b6a56175b1936532b781b790)) = box27658_8_gram167_run32 := by decide +kernel

private theorem box27658_8_gram167_run : box27658_8_gram163_right.bind (run row27658Orientation.signs 41 0xb781b761b176b6a56175b1936532b781b790b59097409540914065bab6959174b593b193b0835273905365325341403197409540914065bab695b384b0845273617390537632653243718071507132707310) = box27658_8_gram167_run32 :=
  run_from_eq row27658Orientation.signs 32 9 0xb781b761b176b6a56175b1936532b781b790b59097409540914065bab6959174b593b193b0835273905365325341403197409540914065bab695b384b0845273617390537632653243718071507132707310 box27658_8_gram167_run0_eq (box27658_8_gram167_run32_eq)

def box27658_8_gram167 : Tree 12 := .close 41 0xb781b761b176b6a56175b1936532b781b790b59097409540914065bab6959174b593b193b0835273905365325341403197409540914065bab695b384b0845273617390537632653243718071507132707310
private theorem box27658_8_gram167_checked : box27658_8_gram167.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram163_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram167_run (by decide +kernel)

def box27658_8_gram163 : Tree 12 := .split 13 0x95409053b59095409053534140319540b0849053547143715071 0 7 (130373785043911) box27658_8_gram164 box27658_8_gram167
private theorem box27658_8_gram163_checked : box27658_8_gram163.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram161_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram163_run box27658_8_gram163_left_eq box27658_8_gram163_right_eq box27658_8_gram164_checked box27658_8_gram167_checked

def box27658_8_gram161 : Tree 12 := .split 28 0x9540b19390535341b38491744031435097409540914090535341403143509540b08397539053534140318672763243718071507132707310 1 7 (-74229032745759) box27658_8_gram162 box27658_8_gram163
private theorem box27658_8_gram161_checked : box27658_8_gram161.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram151_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram161_run box27658_8_gram161_left_eq box27658_8_gram161_right_eq box27658_8_gram162_checked box27658_8_gram163_checked

def box27658_8_gram151 : Tree 12 := .split 5 0xb3844350954054715071 0 7 (124684326300591) box27658_8_gram152 box27658_8_gram161
private theorem box27658_8_gram151_checked : box27658_8_gram151.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram141_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram151_run box27658_8_gram151_left_eq box27658_8_gram151_right_eq box27658_8_gram152_checked box27658_8_gram161_checked

def box27658_8_gram141 : Tree 12 := .split 0 0x0 1 7 (-80006588117722) box27658_8_gram142 box27658_8_gram151
private theorem box27658_8_gram141_checked : box27658_8_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram140_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram141_run box27658_8_gram141_left_eq box27658_8_gram141_right_eq box27658_8_gram142_checked box27658_8_gram151_checked

private def box27658_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram140_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_8_gram168_run0 : Option (Grid 12) := box27658_8_gram168_run0Rows.map Grid.ofRows
private theorem box27658_8_gram168_run0_eq : (box27658_8_gram140_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_8_gram168_run0 := by decide +kernel

private theorem box27658_8_gram168_run : box27658_8_gram140_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_8_gram168_run0 :=
  box27658_8_gram168_run0_eq

def box27658_8_gram168 : Tree 12 := .close 1 0x7210
private theorem box27658_8_gram168_checked : box27658_8_gram168.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram140_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram168_run (by decide +kernel)

def box27658_8_gram140 : Tree 12 := .split 0 0x0 0 7 (136063243787232) box27658_8_gram141 box27658_8_gram168
private theorem box27658_8_gram140_checked : box27658_8_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram138_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram140_run box27658_8_gram140_left_eq box27658_8_gram140_right_eq box27658_8_gram141_checked box27658_8_gram168_checked

def box27658_8_gram138 : Tree 12 := .split 0 0x0 1 7 (-91561698861648) box27658_8_gram139 box27658_8_gram140
private theorem box27658_8_gram138_checked : box27658_8_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram137_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram138_run box27658_8_gram138_left_eq box27658_8_gram138_right_eq box27658_8_gram139_checked box27658_8_gram140_checked

private def box27658_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram137_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_8_gram169_run0 : Option (Grid 12) := box27658_8_gram169_run0Rows.map Grid.ofRows
private theorem box27658_8_gram169_run0_eq : (box27658_8_gram137_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_8_gram169_run0 := by decide +kernel

private theorem box27658_8_gram169_run : box27658_8_gram137_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_8_gram169_run0 :=
  box27658_8_gram169_run0_eq

def box27658_8_gram169 : Tree 12 := .close 1 0x7210
private theorem box27658_8_gram169_checked : box27658_8_gram169.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram137_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram169_run (by decide +kernel)

def box27658_8_gram137 : Tree 12 := .split 0 0x0 0 7 (158821078760513) box27658_8_gram138 box27658_8_gram169
theorem box27658_8_gram137_checked : box27658_8_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram136_left = true :=
  Tree.checkToFrom_split_eq box27658_8_gram137_run box27658_8_gram137_left_eq box27658_8_gram137_right_eq box27658_8_gram138_checked box27658_8_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

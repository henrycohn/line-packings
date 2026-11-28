module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram132_left.bind (run row27686Orientation.signs 24 0x7130907370317321974071302130321073217021502171302130321021303210a9749740213032102173327170417531))).map Grid.toRows)
private def box27686_18_gram133_run0 : Option (Grid 12) := box27686_18_gram133_run0Rows.map Grid.ofRows
private theorem box27686_18_gram133_run0_eq : (box27686_18_gram132_left.bind (run row27686Orientation.signs 24 0x7130907370317321974071302130321073217021502171302130321021303210a9749740213032102173327170417531)) = box27686_18_gram133_run0 := by decide +kernel

private theorem box27686_18_gram133_run : box27686_18_gram132_left.bind (run row27686Orientation.signs 24 0x7130907370317321974071302130321073217021502171302130321021303210a9749740213032102173327170417531) = box27686_18_gram133_run0 :=
  box27686_18_gram133_run0_eq

private def box27686_18_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram133_run0 0 0 1 10 (161302494906259) false).map Grid.toRows)
private def box27686_18_gram133_left : Option (Grid 12) := box27686_18_gram133_leftRows.map Grid.ofRows
private theorem box27686_18_gram133_left_eq : splitChild? row27686Orientation.signs box27686_18_gram133_run0 0 0 1 10 (161302494906259) false = box27686_18_gram133_left := by decide +kernel

private def box27686_18_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram133_run0 0 0 1 10 (161302494906259) true).map Grid.toRows)
private def box27686_18_gram133_right : Option (Grid 12) := box27686_18_gram133_rightRows.map Grid.ofRows
private theorem box27686_18_gram133_right_eq : splitChild? row27686Orientation.signs box27686_18_gram133_run0 0 0 1 10 (161302494906259) true = box27686_18_gram133_right := by decide +kernel

private def box27686_18_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram133_left.bind (run row27686Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27686_18_gram134_run0 : Option (Grid 12) := box27686_18_gram134_run0Rows.map Grid.ofRows
private theorem box27686_18_gram134_run0_eq : (box27686_18_gram133_left.bind (run row27686Orientation.signs 1 0x9740)) = box27686_18_gram134_run0 := by decide +kernel

private theorem box27686_18_gram134_run : box27686_18_gram133_left.bind (run row27686Orientation.signs 1 0x9740) = box27686_18_gram134_run0 :=
  box27686_18_gram134_run0_eq

private def box27686_18_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram134_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram134_left : Option (Grid 12) := box27686_18_gram134_leftRows.map Grid.ofRows
private theorem box27686_18_gram134_left_eq : splitChild? row27686Orientation.signs box27686_18_gram134_run0 0 0 1 10 (138304980232201) false = box27686_18_gram134_left := by decide +kernel

private def box27686_18_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram134_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram134_right : Option (Grid 12) := box27686_18_gram134_rightRows.map Grid.ofRows
private theorem box27686_18_gram134_right_eq : splitChild? row27686Orientation.signs box27686_18_gram134_run0 0 0 1 10 (138304980232201) true = box27686_18_gram134_right := by decide +kernel

private def box27686_18_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram134_left.bind (run row27686Orientation.signs 3 0xa341a471a051))).map Grid.toRows)
private def box27686_18_gram135_run0 : Option (Grid 12) := box27686_18_gram135_run0Rows.map Grid.ofRows
private theorem box27686_18_gram135_run0_eq : (box27686_18_gram134_left.bind (run row27686Orientation.signs 3 0xa341a471a051)) = box27686_18_gram135_run0 := by decide +kernel

private theorem box27686_18_gram135_run : box27686_18_gram134_left.bind (run row27686Orientation.signs 3 0xa341a471a051) = box27686_18_gram135_run0 :=
  box27686_18_gram135_run0_eq

private def box27686_18_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram135_run0 0 0 3 7 (-15718842023310) false).map Grid.toRows)
private def box27686_18_gram135_left : Option (Grid 12) := box27686_18_gram135_leftRows.map Grid.ofRows
private theorem box27686_18_gram135_left_eq : splitChild? row27686Orientation.signs box27686_18_gram135_run0 0 0 3 7 (-15718842023310) false = box27686_18_gram135_left := by decide +kernel

private def box27686_18_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram135_run0 0 0 3 7 (-15718842023310) true).map Grid.toRows)
private def box27686_18_gram135_right : Option (Grid 12) := box27686_18_gram135_rightRows.map Grid.ofRows
private theorem box27686_18_gram135_right_eq : splitChild? row27686Orientation.signs box27686_18_gram135_run0 0 0 3 7 (-15718842023310) true = box27686_18_gram135_right := by decide +kernel

private def box27686_18_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram135_left.bind (run row27686Orientation.signs 15 0x73a88793a3419870974087a380a390734371a04170317130703143707130))).map Grid.toRows)
private def box27686_18_gram136_run0 : Option (Grid 12) := box27686_18_gram136_run0Rows.map Grid.ofRows
private theorem box27686_18_gram136_run0_eq : (box27686_18_gram135_left.bind (run row27686Orientation.signs 15 0x73a88793a3419870974087a380a390734371a04170317130703143707130)) = box27686_18_gram136_run0 := by decide +kernel

private theorem box27686_18_gram136_run : box27686_18_gram135_left.bind (run row27686Orientation.signs 15 0x73a88793a3419870974087a380a390734371a04170317130703143707130) = box27686_18_gram136_run0 :=
  box27686_18_gram136_run0_eq

def box27686_18_gram136 : Tree 12 := .close 15 0x73a88793a3419870974087a380a390734371a04170317130703143707130
private theorem box27686_18_gram136_checked : box27686_18_gram136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram135_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram136_run (by decide +kernel)

private def box27686_18_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram135_right.bind (run row27686Orientation.signs 18 0xa983a321a9709870a37097402130321087a380a3a2732173a0739073a271327170317321))).map Grid.toRows)
private def box27686_18_gram137_run0 : Option (Grid 12) := box27686_18_gram137_run0Rows.map Grid.ofRows
private theorem box27686_18_gram137_run0_eq : (box27686_18_gram135_right.bind (run row27686Orientation.signs 18 0xa983a321a9709870a37097402130321087a380a3a2732173a0739073a271327170317321)) = box27686_18_gram137_run0 := by decide +kernel

private theorem box27686_18_gram137_run : box27686_18_gram135_right.bind (run row27686Orientation.signs 18 0xa983a321a9709870a37097402130321087a380a3a2732173a0739073a271327170317321) = box27686_18_gram137_run0 :=
  box27686_18_gram137_run0_eq

def box27686_18_gram137 : Tree 12 := .close 18 0xa983a321a9709870a37097402130321087a380a3a2732173a0739073a271327170317321
private theorem box27686_18_gram137_checked : box27686_18_gram137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram135_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram137_run (by decide +kernel)

def box27686_18_gram135 : Tree 12 := .split 3 0xa341a471a051 3 7 (-15718842023310) box27686_18_gram136 box27686_18_gram137
private theorem box27686_18_gram135_checked : box27686_18_gram135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram134_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram135_run box27686_18_gram135_left_eq box27686_18_gram135_right_eq box27686_18_gram136_checked box27686_18_gram137_checked

private def box27686_18_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram134_right.bind (run row27686Orientation.signs 8 0x987087a380a3a341a041a471a451a051))).map Grid.toRows)
private def box27686_18_gram138_run0 : Option (Grid 12) := box27686_18_gram138_run0Rows.map Grid.ofRows
private theorem box27686_18_gram138_run0_eq : (box27686_18_gram134_right.bind (run row27686Orientation.signs 8 0x987087a380a3a341a041a471a451a051)) = box27686_18_gram138_run0 := by decide +kernel

private theorem box27686_18_gram138_run : box27686_18_gram134_right.bind (run row27686Orientation.signs 8 0x987087a380a3a341a041a471a451a051) = box27686_18_gram138_run0 :=
  box27686_18_gram138_run0_eq

private def box27686_18_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram138_run0 0 0 3 7 (-15718842023310) false).map Grid.toRows)
private def box27686_18_gram138_left : Option (Grid 12) := box27686_18_gram138_leftRows.map Grid.ofRows
private theorem box27686_18_gram138_left_eq : splitChild? row27686Orientation.signs box27686_18_gram138_run0 0 0 3 7 (-15718842023310) false = box27686_18_gram138_left := by decide +kernel

private def box27686_18_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram138_run0 0 0 3 7 (-15718842023310) true).map Grid.toRows)
private def box27686_18_gram138_right : Option (Grid 12) := box27686_18_gram138_rightRows.map Grid.ofRows
private theorem box27686_18_gram138_right_eq : splitChild? row27686Orientation.signs box27686_18_gram138_run0 0 0 3 7 (-15718842023310) true = box27686_18_gram138_right := by decide +kernel

private def box27686_18_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram138_left.bind (run row27686Orientation.signs 32 0x9873985385b973a885a795b687a3879398739673b5739573b73275a1b3a973a8b398a38795b687a38793a983b7839873967376536321a9709740632073a8b398a38787a3879398739073703140316021987097407130a38787a3879343717031403143707130))).map Grid.toRows)
private def box27686_18_gram139_run0 : Option (Grid 12) := box27686_18_gram139_run0Rows.map Grid.ofRows
private theorem box27686_18_gram139_run0_eq : (box27686_18_gram138_left.bind (run row27686Orientation.signs 32 0x9873985385b973a885a795b687a3879398739673b5739573b73275a1b3a973a8b398a38795b687a38793a983b7839873967376536321a9709740632073a8b398a38787a3879398739073703140316021987097407130a38787a3879343717031403143707130)) = box27686_18_gram139_run0 := by decide +kernel

private def box27686_18_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram139_run0.bind (run row27686Orientation.signs 19 0x9873985385b973a885a795b687a3879398739673b5739573b73275a1b3a973a8b398a38795b6))).map Grid.toRows)
private def box27686_18_gram139_run32 : Option (Grid 12) := box27686_18_gram139_run32Rows.map Grid.ofRows
private theorem box27686_18_gram139_run32_eq : (box27686_18_gram139_run0.bind (run row27686Orientation.signs 19 0x9873985385b973a885a795b687a3879398739673b5739573b73275a1b3a973a8b398a38795b6)) = box27686_18_gram139_run32 := by decide +kernel

private theorem box27686_18_gram139_run : box27686_18_gram138_left.bind (run row27686Orientation.signs 51 0x9873985385b973a885a795b687a3879398739673b5739573b73275a1b3a973a8b398a38795b687a38793a983b7839873967376536321a9709740632073a8b398a38787a3879398739073703140316021987097407130a38787a3879343717031403143707130) = box27686_18_gram139_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x9873985385b973a885a795b687a3879398739673b5739573b73275a1b3a973a8b398a38795b687a38793a983b7839873967376536321a9709740632073a8b398a38787a3879398739073703140316021987097407130a38787a3879343717031403143707130 box27686_18_gram139_run0_eq (box27686_18_gram139_run32_eq)

def box27686_18_gram139 : Tree 12 := .close 51 0x9873985385b973a885a795b687a3879398739673b5739573b73275a1b3a973a8b398a38795b687a38793a983b7839873967376536321a9709740632073a8b398a38787a3879398739073703140316021987097407130a38787a3879343717031403143707130
private theorem box27686_18_gram139_checked : box27686_18_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram138_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram139_run (by decide +kernel)

private def box27686_18_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram138_right.bind (run row27686Orientation.signs 5 0x73a8a375879375a17531))).map Grid.toRows)
private def box27686_18_gram140_run0 : Option (Grid 12) := box27686_18_gram140_run0Rows.map Grid.ofRows
private theorem box27686_18_gram140_run0_eq : (box27686_18_gram138_right.bind (run row27686Orientation.signs 5 0x73a8a375879375a17531)) = box27686_18_gram140_run0 := by decide +kernel

private theorem box27686_18_gram140_run : box27686_18_gram138_right.bind (run row27686Orientation.signs 5 0x73a8a375879375a17531) = box27686_18_gram140_run0 :=
  box27686_18_gram140_run0_eq

def box27686_18_gram140 : Tree 12 := .close 5 0x73a8a375879375a17531
private theorem box27686_18_gram140_checked : box27686_18_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram138_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram140_run (by decide +kernel)

def box27686_18_gram138 : Tree 12 := .split 8 0x987087a380a3a341a041a471a451a051 3 7 (-15718842023310) box27686_18_gram139 box27686_18_gram140
private theorem box27686_18_gram138_checked : box27686_18_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram134_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram138_run box27686_18_gram138_left_eq box27686_18_gram138_right_eq box27686_18_gram139_checked box27686_18_gram140_checked

def box27686_18_gram134 : Tree 12 := .split 1 0x9740 1 10 (138304980232201) box27686_18_gram135 box27686_18_gram138
private theorem box27686_18_gram134_checked : box27686_18_gram134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram133_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram134_run box27686_18_gram134_left_eq box27686_18_gram134_right_eq box27686_18_gram135_checked box27686_18_gram138_checked

private def box27686_18_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram133_right.bind (run row27686Orientation.signs 23 0x753173a871a5a375a17575a387935371a351735175315321987071a5a17587a375a352a380a3a273a073a3519740))).map Grid.toRows)
private def box27686_18_gram141_run0 : Option (Grid 12) := box27686_18_gram141_run0Rows.map Grid.ofRows
private theorem box27686_18_gram141_run0_eq : (box27686_18_gram133_right.bind (run row27686Orientation.signs 23 0x753173a871a5a375a17575a387935371a351735175315321987071a5a17587a375a352a380a3a273a073a3519740)) = box27686_18_gram141_run0 := by decide +kernel

private theorem box27686_18_gram141_run : box27686_18_gram133_right.bind (run row27686Orientation.signs 23 0x753173a871a5a375a17575a387935371a351735175315321987071a5a17587a375a352a380a3a273a073a3519740) = box27686_18_gram141_run0 :=
  box27686_18_gram141_run0_eq

def box27686_18_gram141 : Tree 12 := .close 23 0x753173a871a5a375a17575a387935371a351735175315321987071a5a17587a375a352a380a3a273a073a3519740
private theorem box27686_18_gram141_checked : box27686_18_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram133_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram141_run (by decide +kernel)

def box27686_18_gram133 : Tree 12 := .split 24 0x7130907370317321974071302130321073217021502171302130321021303210a9749740213032102173327170417531 1 10 (161302494906259) box27686_18_gram134 box27686_18_gram141
theorem box27686_18_gram133_checked : box27686_18_gram133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram132_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram133_run box27686_18_gram133_left_eq box27686_18_gram133_right_eq box27686_18_gram134_checked box27686_18_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram137_left.bind (run row27686Orientation.signs 1 0x4375))).map Grid.toRows)
private def box27686_17_gram138_run0 : Option (Grid 12) := box27686_17_gram138_run0Rows.map Grid.ofRows
private theorem box27686_17_gram138_run0_eq : (box27686_17_gram137_left.bind (run row27686Orientation.signs 1 0x4375)) = box27686_17_gram138_run0 := by decide +kernel

private theorem box27686_17_gram138_run : box27686_17_gram137_left.bind (run row27686Orientation.signs 1 0x4375) = box27686_17_gram138_run0 :=
  box27686_17_gram138_run0_eq

private def box27686_17_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram138_run0 0 0 1 7 (-137985745758452) false).map Grid.toRows)
private def box27686_17_gram138_left : Option (Grid 12) := box27686_17_gram138_leftRows.map Grid.ofRows
private theorem box27686_17_gram138_left_eq : splitChild? row27686Orientation.signs box27686_17_gram138_run0 0 0 1 7 (-137985745758452) false = box27686_17_gram138_left := by decide +kernel

private def box27686_17_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram138_run0 0 0 1 7 (-137985745758452) true).map Grid.toRows)
private def box27686_17_gram138_right : Option (Grid 12) := box27686_17_gram138_rightRows.map Grid.ofRows
private theorem box27686_17_gram138_right_eq : splitChild? row27686Orientation.signs box27686_17_gram138_run0 0 0 1 7 (-137985745758452) true = box27686_17_gram138_right := by decide +kernel

private def box27686_17_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram138_left.bind (run row27686Orientation.signs 7 0xa941954140319740437197417031))).map Grid.toRows)
private def box27686_17_gram139_run0 : Option (Grid 12) := box27686_17_gram139_run0Rows.map Grid.ofRows
private theorem box27686_17_gram139_run0_eq : (box27686_17_gram138_left.bind (run row27686Orientation.signs 7 0xa941954140319740437197417031)) = box27686_17_gram139_run0 := by decide +kernel

private theorem box27686_17_gram139_run : box27686_17_gram138_left.bind (run row27686Orientation.signs 7 0xa941954140319740437197417031) = box27686_17_gram139_run0 :=
  box27686_17_gram139_run0_eq

private def box27686_17_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram139_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram139_left : Option (Grid 12) := box27686_17_gram139_leftRows.map Grid.ofRows
private theorem box27686_17_gram139_left_eq : splitChild? row27686Orientation.signs box27686_17_gram139_run0 0 0 1 10 (137985745758451) false = box27686_17_gram139_left := by decide +kernel

private def box27686_17_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram139_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram139_right : Option (Grid 12) := box27686_17_gram139_rightRows.map Grid.ofRows
private theorem box27686_17_gram139_right_eq : splitChild? row27686Orientation.signs box27686_17_gram139_run0 0 0 1 10 (137985745758451) true = box27686_17_gram139_right := by decide +kernel

private def box27686_17_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram139_left.bind (run row27686Orientation.signs 4 0xa051a0415041a471))).map Grid.toRows)
private def box27686_17_gram140_run0 : Option (Grid 12) := box27686_17_gram140_run0Rows.map Grid.ofRows
private theorem box27686_17_gram140_run0_eq : (box27686_17_gram139_left.bind (run row27686Orientation.signs 4 0xa051a0415041a471)) = box27686_17_gram140_run0 := by decide +kernel

private theorem box27686_17_gram140_run : box27686_17_gram139_left.bind (run row27686Orientation.signs 4 0xa051a0415041a471) = box27686_17_gram140_run0 :=
  box27686_17_gram140_run0_eq

private def box27686_17_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram140_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram140_left : Option (Grid 12) := box27686_17_gram140_leftRows.map Grid.ofRows
private theorem box27686_17_gram140_left_eq : splitChild? row27686Orientation.signs box27686_17_gram140_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram140_left := by decide +kernel

private def box27686_17_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram140_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram140_right : Option (Grid 12) := box27686_17_gram140_rightRows.map Grid.ofRows
private theorem box27686_17_gram140_right_eq : splitChild? row27686Orientation.signs box27686_17_gram140_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram140_right := by decide +kernel

private def box27686_17_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram140_left.bind (run row27686Orientation.signs 17 0x987080919870a9409740914087a380a391739073a341a04140319740907343717031))).map Grid.toRows)
private def box27686_17_gram141_run0 : Option (Grid 12) := box27686_17_gram141_run0Rows.map Grid.ofRows
private theorem box27686_17_gram141_run0_eq : (box27686_17_gram140_left.bind (run row27686Orientation.signs 17 0x987080919870a9409740914087a380a391739073a341a04140319740907343717031)) = box27686_17_gram141_run0 := by decide +kernel

private theorem box27686_17_gram141_run : box27686_17_gram140_left.bind (run row27686Orientation.signs 17 0x987080919870a9409740914087a380a391739073a341a04140319740907343717031) = box27686_17_gram141_run0 :=
  box27686_17_gram141_run0_eq

private def box27686_17_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram141_run0 0 0 1 7 (-149506922515528) false).map Grid.toRows)
private def box27686_17_gram141_left : Option (Grid 12) := box27686_17_gram141_leftRows.map Grid.ofRows
private theorem box27686_17_gram141_left_eq : splitChild? row27686Orientation.signs box27686_17_gram141_run0 0 0 1 7 (-149506922515528) false = box27686_17_gram141_left := by decide +kernel

private def box27686_17_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram141_run0 0 0 1 7 (-149506922515528) true).map Grid.toRows)
private def box27686_17_gram141_right : Option (Grid 12) := box27686_17_gram141_rightRows.map Grid.ofRows
private theorem box27686_17_gram141_right_eq : splitChild? row27686Orientation.signs box27686_17_gram141_run0 0 0 1 7 (-149506922515528) true = box27686_17_gram141_right := by decide +kernel

private def box27686_17_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram141_left.bind (run row27686Orientation.signs 6 0xa097a094a983a471a3717031))).map Grid.toRows)
private def box27686_17_gram142_run0 : Option (Grid 12) := box27686_17_gram142_run0Rows.map Grid.ofRows
private theorem box27686_17_gram142_run0_eq : (box27686_17_gram141_left.bind (run row27686Orientation.signs 6 0xa097a094a983a471a3717031)) = box27686_17_gram142_run0 := by decide +kernel

private theorem box27686_17_gram142_run : box27686_17_gram141_left.bind (run row27686Orientation.signs 6 0xa097a094a983a471a3717031) = box27686_17_gram142_run0 :=
  box27686_17_gram142_run0_eq

def box27686_17_gram142 : Tree 12 := .close 6 0xa097a094a983a471a3717031
private theorem box27686_17_gram142_checked : box27686_17_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram142_run (by decide +kernel)

private def box27686_17_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram141_right.bind (run row27686Orientation.signs 10 0x40a990a7a09790a4a094a983a083a471a3717031))).map Grid.toRows)
private def box27686_17_gram143_run0 : Option (Grid 12) := box27686_17_gram143_run0Rows.map Grid.ofRows
private theorem box27686_17_gram143_run0_eq : (box27686_17_gram141_right.bind (run row27686Orientation.signs 10 0x40a990a7a09790a4a094a983a083a471a3717031)) = box27686_17_gram143_run0 := by decide +kernel

private theorem box27686_17_gram143_run : box27686_17_gram141_right.bind (run row27686Orientation.signs 10 0x40a990a7a09790a4a094a983a083a471a3717031) = box27686_17_gram143_run0 :=
  box27686_17_gram143_run0_eq

def box27686_17_gram143 : Tree 12 := .close 10 0x40a990a7a09790a4a094a983a083a471a3717031
private theorem box27686_17_gram143_checked : box27686_17_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram143_run (by decide +kernel)

def box27686_17_gram141 : Tree 12 := .split 17 0x987080919870a9409740914087a380a391739073a341a04140319740907343717031 1 7 (-149506922515528) box27686_17_gram142 box27686_17_gram143
private theorem box27686_17_gram141_checked : box27686_17_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram141_run box27686_17_gram141_left_eq box27686_17_gram141_right_eq box27686_17_gram142_checked box27686_17_gram143_checked

private theorem box27686_17_gram144_run : box27686_17_gram140_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram140_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram140_right

private def box27686_17_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram140_right 0 0 1 7 (-149506922515528) false).map Grid.toRows)
private def box27686_17_gram144_left : Option (Grid 12) := box27686_17_gram144_leftRows.map Grid.ofRows
private theorem box27686_17_gram144_left_eq : splitChild? row27686Orientation.signs box27686_17_gram140_right 0 0 1 7 (-149506922515528) false = box27686_17_gram144_left := by decide +kernel

private def box27686_17_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram140_right 0 0 1 7 (-149506922515528) true).map Grid.toRows)
private def box27686_17_gram144_right : Option (Grid 12) := box27686_17_gram144_rightRows.map Grid.ofRows
private theorem box27686_17_gram144_right_eq : splitChild? row27686Orientation.signs box27686_17_gram140_right 0 0 1 7 (-149506922515528) true = box27686_17_gram144_right := by decide +kernel

private def box27686_17_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram144_left.bind (run row27686Orientation.signs 10 0xa094a98390739870974087a380a3a471a3717031))).map Grid.toRows)
private def box27686_17_gram145_run0 : Option (Grid 12) := box27686_17_gram145_run0Rows.map Grid.ofRows
private theorem box27686_17_gram145_run0_eq : (box27686_17_gram144_left.bind (run row27686Orientation.signs 10 0xa094a98390739870974087a380a3a471a3717031)) = box27686_17_gram145_run0 := by decide +kernel

private theorem box27686_17_gram145_run : box27686_17_gram144_left.bind (run row27686Orientation.signs 10 0xa094a98390739870974087a380a3a471a3717031) = box27686_17_gram145_run0 :=
  box27686_17_gram145_run0_eq

def box27686_17_gram145 : Tree 12 := .close 10 0xa094a98390739870974087a380a3a471a3717031
private theorem box27686_17_gram145_checked : box27686_17_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram145_run (by decide +kernel)

private def box27686_17_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram144_right.bind (run row27686Orientation.signs 14 0xa094a0848493a98380739870974087a380a39073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram146_run0 : Option (Grid 12) := box27686_17_gram146_run0Rows.map Grid.ofRows
private theorem box27686_17_gram146_run0_eq : (box27686_17_gram144_right.bind (run row27686Orientation.signs 14 0xa094a0848493a98380739870974087a380a39073a471a37143717031)) = box27686_17_gram146_run0 := by decide +kernel

private theorem box27686_17_gram146_run : box27686_17_gram144_right.bind (run row27686Orientation.signs 14 0xa094a0848493a98380739870974087a380a39073a471a37143717031) = box27686_17_gram146_run0 :=
  box27686_17_gram146_run0_eq

def box27686_17_gram146 : Tree 12 := .close 14 0xa094a0848493a98380739870974087a380a39073a471a37143717031
private theorem box27686_17_gram146_checked : box27686_17_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram146_run (by decide +kernel)

def box27686_17_gram144 : Tree 12 := .split 0 0x0 1 7 (-149506922515528) box27686_17_gram145 box27686_17_gram146
private theorem box27686_17_gram144_checked : box27686_17_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram140_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram144_run box27686_17_gram144_left_eq box27686_17_gram144_right_eq box27686_17_gram145_checked box27686_17_gram146_checked

def box27686_17_gram140 : Tree 12 := .split 4 0xa051a0415041a471 3 7 (-19427885268775) box27686_17_gram141 box27686_17_gram144
private theorem box27686_17_gram140_checked : box27686_17_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram139_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram140_run box27686_17_gram140_left_eq box27686_17_gram140_right_eq box27686_17_gram141_checked box27686_17_gram144_checked

private def box27686_17_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram139_right.bind (run row27686Orientation.signs 6 0x80a3a051a341a0415073a471))).map Grid.toRows)
private def box27686_17_gram147_run0 : Option (Grid 12) := box27686_17_gram147_run0Rows.map Grid.ofRows
private theorem box27686_17_gram147_run0_eq : (box27686_17_gram139_right.bind (run row27686Orientation.signs 6 0x80a3a051a341a0415073a471)) = box27686_17_gram147_run0 := by decide +kernel

private theorem box27686_17_gram147_run : box27686_17_gram139_right.bind (run row27686Orientation.signs 6 0x80a3a051a341a0415073a471) = box27686_17_gram147_run0 :=
  box27686_17_gram147_run0_eq

private def box27686_17_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram147_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram147_left : Option (Grid 12) := box27686_17_gram147_leftRows.map Grid.ofRows
private theorem box27686_17_gram147_left_eq : splitChild? row27686Orientation.signs box27686_17_gram147_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram147_left := by decide +kernel

private def box27686_17_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram147_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram147_right : Option (Grid 12) := box27686_17_gram147_rightRows.map Grid.ofRows
private theorem box27686_17_gram147_right_eq : splitChild? row27686Orientation.signs box27686_17_gram147_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram147_right := by decide +kernel

private def box27686_17_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram147_left.bind (run row27686Orientation.signs 32 0x71a9a9b8917497a3ba739873b781a341a490b3a9a9b8b7a8ba81b198a38787a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a38787a38091a387879391739870a940974087a380a3879390738091a341a04140319870974087a39173907343717031))).map Grid.toRows)
private def box27686_17_gram148_run0 : Option (Grid 12) := box27686_17_gram148_run0Rows.map Grid.ofRows
private theorem box27686_17_gram148_run0_eq : (box27686_17_gram147_left.bind (run row27686Orientation.signs 32 0x71a9a9b8917497a3ba739873b781a341a490b3a9a9b8b7a8ba81b198a38787a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a38787a38091a387879391739870a940974087a380a3879390738091a341a04140319870974087a39173907343717031)) = box27686_17_gram148_run0 := by decide +kernel

private def box27686_17_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram148_run0.bind (run row27686Orientation.signs 24 0x71a9a9b8917497a3ba739873b781a341a490b3a9a9b8b7a8ba81b198a38787a3b19398738173b398a38787a398739870))).map Grid.toRows)
private def box27686_17_gram148_run32 : Option (Grid 12) := box27686_17_gram148_run32Rows.map Grid.ofRows
private theorem box27686_17_gram148_run32_eq : (box27686_17_gram148_run0.bind (run row27686Orientation.signs 24 0x71a9a9b8917497a3ba739873b781a341a490b3a9a9b8b7a8ba81b198a38787a3b19398738173b398a38787a398739870)) = box27686_17_gram148_run32 := by decide +kernel

private theorem box27686_17_gram148_run : box27686_17_gram147_left.bind (run row27686Orientation.signs 56 0x71a9a9b8917497a3ba739873b781a341a490b3a9a9b8b7a8ba81b198a38787a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a38787a38091a387879391739870a940974087a380a3879390738091a341a04140319870974087a39173907343717031) = box27686_17_gram148_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x71a9a9b8917497a3ba739873b781a341a490b3a9a9b8b7a8ba81b198a38787a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a38787a38091a387879391739870a940974087a380a3879390738091a341a04140319870974087a39173907343717031 box27686_17_gram148_run0_eq (box27686_17_gram148_run32_eq)

def box27686_17_gram148 : Tree 12 := .close 56 0x71a9a9b8917497a3ba739873b781a341a490b3a9a9b8b7a8ba81b198a38787a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a38787a38091a387879391739870a940974087a380a3879390738091a341a04140319870974087a39173907343717031
private theorem box27686_17_gram148_checked : box27686_17_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram147_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram148_run (by decide +kernel)

private theorem box27686_17_gram149_run : box27686_17_gram147_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram147_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram147_right

private def box27686_17_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram147_right 0 0 1 7 (-149506922515528) false).map Grid.toRows)
private def box27686_17_gram149_left : Option (Grid 12) := box27686_17_gram149_leftRows.map Grid.ofRows
private theorem box27686_17_gram149_left_eq : splitChild? row27686Orientation.signs box27686_17_gram147_right 0 0 1 7 (-149506922515528) false = box27686_17_gram149_left := by decide +kernel

private def box27686_17_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram147_right 0 0 1 7 (-149506922515528) true).map Grid.toRows)
private def box27686_17_gram149_right : Option (Grid 12) := box27686_17_gram149_rightRows.map Grid.ofRows
private theorem box27686_17_gram149_right_eq : splitChild? row27686Orientation.signs box27686_17_gram147_right 0 0 1 7 (-149506922515528) true = box27686_17_gram149_right := by decide +kernel

private def box27686_17_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram149_left.bind (run row27686Orientation.signs 32 0x1095917590a4a09491745074a983978395837583908398738573a073807398535471805185b995b8b59885a7a38787a375a387939873b5739573857381739740b7a8b398a38787939873537140319870974087a39073507375a1a471a371437175317031))).map Grid.toRows)
private def box27686_17_gram150_run0 : Option (Grid 12) := box27686_17_gram150_run0Rows.map Grid.ofRows
private theorem box27686_17_gram150_run0_eq : (box27686_17_gram149_left.bind (run row27686Orientation.signs 32 0x1095917590a4a09491745074a983978395837583908398738573a073807398535471805185b995b8b59885a7a38787a375a387939873b5739573857381739740b7a8b398a38787939873537140319870974087a39073507375a1a471a371437175317031)) = box27686_17_gram150_run0 := by decide +kernel

private def box27686_17_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram150_run0.bind (run row27686Orientation.signs 18 0x1095917590a4a09491745074a983978395837583908398738573a0738073985354718051))).map Grid.toRows)
private def box27686_17_gram150_run32 : Option (Grid 12) := box27686_17_gram150_run32Rows.map Grid.ofRows
private theorem box27686_17_gram150_run32_eq : (box27686_17_gram150_run0.bind (run row27686Orientation.signs 18 0x1095917590a4a09491745074a983978395837583908398738573a0738073985354718051)) = box27686_17_gram150_run32 := by decide +kernel

private theorem box27686_17_gram150_run : box27686_17_gram149_left.bind (run row27686Orientation.signs 50 0x1095917590a4a09491745074a983978395837583908398738573a073807398535471805185b995b8b59885a7a38787a375a387939873b5739573857381739740b7a8b398a38787939873537140319870974087a39073507375a1a471a371437175317031) = box27686_17_gram150_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x1095917590a4a09491745074a983978395837583908398738573a073807398535471805185b995b8b59885a7a38787a375a387939873b5739573857381739740b7a8b398a38787939873537140319870974087a39073507375a1a471a371437175317031 box27686_17_gram150_run0_eq (box27686_17_gram150_run32_eq)

def box27686_17_gram150 : Tree 12 := .close 50 0x1095917590a4a09491745074a983978395837583908398738573a073807398535471805185b995b8b59885a7a38787a375a387939873b5739573857381739740b7a8b398a38787939873537140319870974087a39073507375a1a471a371437175317031
private theorem box27686_17_gram150_checked : box27686_17_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram149_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram150_run (by decide +kernel)

private def box27686_17_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram149_right.bind (run row27686Orientation.signs 27 0x40a9a9b89873ba81a940b19887a3b19398739173817390739740b398a38787939873a04140319870974087a39073a471a37143717031))).map Grid.toRows)
private def box27686_17_gram151_run0 : Option (Grid 12) := box27686_17_gram151_run0Rows.map Grid.ofRows
private theorem box27686_17_gram151_run0_eq : (box27686_17_gram149_right.bind (run row27686Orientation.signs 27 0x40a9a9b89873ba81a940b19887a3b19398739173817390739740b398a38787939873a04140319870974087a39073a471a37143717031)) = box27686_17_gram151_run0 := by decide +kernel

private theorem box27686_17_gram151_run : box27686_17_gram149_right.bind (run row27686Orientation.signs 27 0x40a9a9b89873ba81a940b19887a3b19398739173817390739740b398a38787939873a04140319870974087a39073a471a37143717031) = box27686_17_gram151_run0 :=
  box27686_17_gram151_run0_eq

def box27686_17_gram151 : Tree 12 := .close 27 0x40a9a9b89873ba81a940b19887a3b19398739173817390739740b398a38787939873a04140319870974087a39073a471a37143717031
private theorem box27686_17_gram151_checked : box27686_17_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram149_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram151_run (by decide +kernel)

def box27686_17_gram149 : Tree 12 := .split 0 0x0 1 7 (-149506922515528) box27686_17_gram150 box27686_17_gram151
private theorem box27686_17_gram149_checked : box27686_17_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram147_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram149_run box27686_17_gram149_left_eq box27686_17_gram149_right_eq box27686_17_gram150_checked box27686_17_gram151_checked

def box27686_17_gram147 : Tree 12 := .split 6 0x80a3a051a341a0415073a471 3 7 (-19427885268775) box27686_17_gram148 box27686_17_gram149
private theorem box27686_17_gram147_checked : box27686_17_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram139_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram147_run box27686_17_gram147_left_eq box27686_17_gram147_right_eq box27686_17_gram148_checked box27686_17_gram149_checked

def box27686_17_gram139 : Tree 12 := .split 7 0xa941954140319740437197417031 1 10 (137985745758451) box27686_17_gram140 box27686_17_gram147
private theorem box27686_17_gram139_checked : box27686_17_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram139_run box27686_17_gram139_left_eq box27686_17_gram139_right_eq box27686_17_gram140_checked box27686_17_gram147_checked

private def box27686_17_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram138_right.bind (run row27686Orientation.signs 5 0xa9414031914343719741))).map Grid.toRows)
private def box27686_17_gram152_run0 : Option (Grid 12) := box27686_17_gram152_run0Rows.map Grid.ofRows
private theorem box27686_17_gram152_run0_eq : (box27686_17_gram138_right.bind (run row27686Orientation.signs 5 0xa9414031914343719741)) = box27686_17_gram152_run0 := by decide +kernel

private theorem box27686_17_gram152_run : box27686_17_gram138_right.bind (run row27686Orientation.signs 5 0xa9414031914343719741) = box27686_17_gram152_run0 :=
  box27686_17_gram152_run0_eq

private def box27686_17_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram152_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram152_left : Option (Grid 12) := box27686_17_gram152_leftRows.map Grid.ofRows
private theorem box27686_17_gram152_left_eq : splitChild? row27686Orientation.signs box27686_17_gram152_run0 0 0 1 10 (137985745758451) false = box27686_17_gram152_left := by decide +kernel

private def box27686_17_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram152_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram152_right : Option (Grid 12) := box27686_17_gram152_rightRows.map Grid.ofRows
private theorem box27686_17_gram152_right_eq : splitChild? row27686Orientation.signs box27686_17_gram152_run0 0 0 1 10 (137985745758451) true = box27686_17_gram152_right := by decide +kernel

private def box27686_17_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram152_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram153_run0 : Option (Grid 12) := box27686_17_gram153_run0Rows.map Grid.ofRows
private theorem box27686_17_gram153_run0_eq : (box27686_17_gram152_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram153_run0 := by decide +kernel

private theorem box27686_17_gram153_run : box27686_17_gram152_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram153_run0 :=
  box27686_17_gram153_run0_eq

private def box27686_17_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram153_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram153_left : Option (Grid 12) := box27686_17_gram153_leftRows.map Grid.ofRows
private theorem box27686_17_gram153_left_eq : splitChild? row27686Orientation.signs box27686_17_gram153_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram153_left := by decide +kernel

private def box27686_17_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram153_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram153_right : Option (Grid 12) := box27686_17_gram153_rightRows.map Grid.ofRows
private theorem box27686_17_gram153_right_eq : splitChild? row27686Orientation.signs box27686_17_gram153_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram153_right := by decide +kernel

private def box27686_17_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram153_left.bind (run row27686Orientation.signs 18 0x84939840849390738091847184a78793983180a39173a0414031974087a3a37143717031))).map Grid.toRows)
private def box27686_17_gram154_run0 : Option (Grid 12) := box27686_17_gram154_run0Rows.map Grid.ofRows
private theorem box27686_17_gram154_run0_eq : (box27686_17_gram153_left.bind (run row27686Orientation.signs 18 0x84939840849390738091847184a78793983180a39173a0414031974087a3a37143717031)) = box27686_17_gram154_run0 := by decide +kernel

private theorem box27686_17_gram154_run : box27686_17_gram153_left.bind (run row27686Orientation.signs 18 0x84939840849390738091847184a78793983180a39173a0414031974087a3a37143717031) = box27686_17_gram154_run0 :=
  box27686_17_gram154_run0_eq

private def box27686_17_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram154_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram154_left : Option (Grid 12) := box27686_17_gram154_leftRows.map Grid.ofRows
private theorem box27686_17_gram154_left_eq : splitChild? row27686Orientation.signs box27686_17_gram154_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram154_left := by decide +kernel

private def box27686_17_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram154_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram154_right : Option (Grid 12) := box27686_17_gram154_rightRows.map Grid.ofRows
private theorem box27686_17_gram154_right_eq : splitChild? row27686Orientation.signs box27686_17_gram154_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram154_right := by decide +kernel

private def box27686_17_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram154_left.bind (run row27686Orientation.signs 21 0xa9839873a34198a097a0a490a970a370974073a8a09487a38793a983a0839073a471a371437170319840))).map Grid.toRows)
private def box27686_17_gram155_run0 : Option (Grid 12) := box27686_17_gram155_run0Rows.map Grid.ofRows
private theorem box27686_17_gram155_run0_eq : (box27686_17_gram154_left.bind (run row27686Orientation.signs 21 0xa9839873a34198a097a0a490a970a370974073a8a09487a38793a983a0839073a471a371437170319840)) = box27686_17_gram155_run0 := by decide +kernel

private theorem box27686_17_gram155_run : box27686_17_gram154_left.bind (run row27686Orientation.signs 21 0xa9839873a34198a097a0a490a970a370974073a8a09487a38793a983a0839073a471a371437170319840) = box27686_17_gram155_run0 :=
  box27686_17_gram155_run0_eq

def box27686_17_gram155 : Tree 12 := .close 21 0xa9839873a34198a097a0a490a970a370974073a8a09487a38793a983a0839073a471a371437170319840
private theorem box27686_17_gram155_checked : box27686_17_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram155_run (by decide +kernel)

private def box27686_17_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram154_right.bind (run row27686Orientation.signs 6 0x73a88793a371984097408471))).map Grid.toRows)
private def box27686_17_gram156_run0 : Option (Grid 12) := box27686_17_gram156_run0Rows.map Grid.ofRows
private theorem box27686_17_gram156_run0_eq : (box27686_17_gram154_right.bind (run row27686Orientation.signs 6 0x73a88793a371984097408471)) = box27686_17_gram156_run0 := by decide +kernel

private theorem box27686_17_gram156_run : box27686_17_gram154_right.bind (run row27686Orientation.signs 6 0x73a88793a371984097408471) = box27686_17_gram156_run0 :=
  box27686_17_gram156_run0_eq

def box27686_17_gram156 : Tree 12 := .close 6 0x73a88793a371984097408471
private theorem box27686_17_gram156_checked : box27686_17_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram156_run (by decide +kernel)

def box27686_17_gram154 : Tree 12 := .split 18 0x84939840849390738091847184a78793983180a39173a0414031974087a3a37143717031 1 7 (-126464569001376) box27686_17_gram155 box27686_17_gram156
private theorem box27686_17_gram154_checked : box27686_17_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram154_run box27686_17_gram154_left_eq box27686_17_gram154_right_eq box27686_17_gram155_checked box27686_17_gram156_checked

private theorem box27686_17_gram157_run : box27686_17_gram153_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram153_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram153_right

private def box27686_17_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram153_right 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram157_left : Option (Grid 12) := box27686_17_gram157_leftRows.map Grid.ofRows
private theorem box27686_17_gram157_left_eq : splitChild? row27686Orientation.signs box27686_17_gram153_right 0 0 1 7 (-126464569001376) false = box27686_17_gram157_left := by decide +kernel

private def box27686_17_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram153_right 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram157_right : Option (Grid 12) := box27686_17_gram157_rightRows.map Grid.ofRows
private theorem box27686_17_gram157_right_eq : splitChild? row27686Orientation.signs box27686_17_gram153_right 0 0 1 7 (-126464569001376) true = box27686_17_gram157_right := by decide +kernel

private def box27686_17_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram157_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a9839871a0419740914087a3a073a471a3717031))).map Grid.toRows)
private def box27686_17_gram158_run0 : Option (Grid 12) := box27686_17_gram158_run0Rows.map Grid.ofRows
private theorem box27686_17_gram158_run0_eq : (box27686_17_gram157_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a9839871a0419740914087a3a073a471a3717031)) = box27686_17_gram158_run0 := by decide +kernel

private theorem box27686_17_gram158_run : box27686_17_gram157_left.bind (run row27686Orientation.signs 13 0xa09790a4a094a9839871a0419740914087a3a073a471a3717031) = box27686_17_gram158_run0 :=
  box27686_17_gram158_run0_eq

def box27686_17_gram158 : Tree 12 := .close 13 0xa09790a4a094a9839871a0419740914087a3a073a471a3717031
private theorem box27686_17_gram158_checked : box27686_17_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram158_run (by decide +kernel)

private def box27686_17_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram157_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031))).map Grid.toRows)
private def box27686_17_gram159_run0 : Option (Grid 12) := box27686_17_gram159_run0Rows.map Grid.ofRows
private theorem box27686_17_gram159_run0_eq : (box27686_17_gram157_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031)) = box27686_17_gram159_run0 := by decide +kernel

private theorem box27686_17_gram159_run : box27686_17_gram157_right.bind (run row27686Orientation.signs 7 0x73a887939871974087a3a3717031) = box27686_17_gram159_run0 :=
  box27686_17_gram159_run0_eq

def box27686_17_gram159 : Tree 12 := .close 7 0x73a887939871974087a3a3717031
private theorem box27686_17_gram159_checked : box27686_17_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram159_run (by decide +kernel)

def box27686_17_gram157 : Tree 12 := .split 0 0x0 1 7 (-126464569001376) box27686_17_gram158 box27686_17_gram159
private theorem box27686_17_gram157_checked : box27686_17_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram157_run box27686_17_gram157_left_eq box27686_17_gram157_right_eq box27686_17_gram158_checked box27686_17_gram159_checked

def box27686_17_gram153 : Tree 12 := .split 1 0xa471 3 7 (-19427885268775) box27686_17_gram154 box27686_17_gram157
private theorem box27686_17_gram153_checked : box27686_17_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram153_run box27686_17_gram153_left_eq box27686_17_gram153_right_eq box27686_17_gram154_checked box27686_17_gram157_checked

private def box27686_17_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram152_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_17_gram160_run0 : Option (Grid 12) := box27686_17_gram160_run0Rows.map Grid.ofRows
private theorem box27686_17_gram160_run0_eq : (box27686_17_gram152_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_17_gram160_run0 := by decide +kernel

private theorem box27686_17_gram160_run : box27686_17_gram152_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_17_gram160_run0 :=
  box27686_17_gram160_run0_eq

private def box27686_17_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram160_run0 0 0 3 7 (-19427885268775) false).map Grid.toRows)
private def box27686_17_gram160_left : Option (Grid 12) := box27686_17_gram160_leftRows.map Grid.ofRows
private theorem box27686_17_gram160_left_eq : splitChild? row27686Orientation.signs box27686_17_gram160_run0 0 0 3 7 (-19427885268775) false = box27686_17_gram160_left := by decide +kernel

private def box27686_17_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram160_run0 0 0 3 7 (-19427885268775) true).map Grid.toRows)
private def box27686_17_gram160_right : Option (Grid 12) := box27686_17_gram160_rightRows.map Grid.ofRows
private theorem box27686_17_gram160_right_eq : splitChild? row27686Orientation.signs box27686_17_gram160_run0 0 0 3 7 (-19427885268775) true = box27686_17_gram160_right := by decide +kernel

private def box27686_17_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram160_left.bind (run row27686Orientation.signs 7 0x879384939871a041974087a37031))).map Grid.toRows)
private def box27686_17_gram161_run0 : Option (Grid 12) := box27686_17_gram161_run0Rows.map Grid.ofRows
private theorem box27686_17_gram161_run0_eq : (box27686_17_gram160_left.bind (run row27686Orientation.signs 7 0x879384939871a041974087a37031)) = box27686_17_gram161_run0 := by decide +kernel

private theorem box27686_17_gram161_run : box27686_17_gram160_left.bind (run row27686Orientation.signs 7 0x879384939871a041974087a37031) = box27686_17_gram161_run0 :=
  box27686_17_gram161_run0_eq

private def box27686_17_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram161_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram161_left : Option (Grid 12) := box27686_17_gram161_leftRows.map Grid.ofRows
private theorem box27686_17_gram161_left_eq : splitChild? row27686Orientation.signs box27686_17_gram161_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram161_left := by decide +kernel

private def box27686_17_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram161_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram161_right : Option (Grid 12) := box27686_17_gram161_rightRows.map Grid.ofRows
private theorem box27686_17_gram161_right_eq : splitChild? row27686Orientation.signs box27686_17_gram161_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram161_right := by decide +kernel

private def box27686_17_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram161_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b1939173b39875a3a97398733270a9409840974087a39073807375a1a4718471a3717031))).map Grid.toRows)
private def box27686_17_gram162_run0 : Option (Grid 12) := box27686_17_gram162_run0Rows.map Grid.ofRows
private theorem box27686_17_gram162_run0_eq : (box27686_17_gram161_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b1939173b39875a3a97398733270a9409840974087a39073807375a1a4718471a3717031)) = box27686_17_gram162_run0 := by decide +kernel

private theorem box27686_17_gram162_run : box27686_17_gram161_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b1939173b39875a3a97398733270a9409840974087a39073807375a1a4718471a3717031) = box27686_17_gram162_run0 :=
  box27686_17_gram162_run0_eq

def box27686_17_gram162 : Tree 12 := .close 32 0x52b6b573b2735273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b1939173b39875a3a97398733270a9409840974087a39073807375a1a4718471a3717031
private theorem box27686_17_gram162_checked : box27686_17_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram161_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram162_run (by decide +kernel)

private def box27686_17_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram161_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9739873a9409740b39898735273917340313270984087a380a3849375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_17_gram163_run0 : Option (Grid 12) := box27686_17_gram163_run0Rows.map Grid.ofRows
private theorem box27686_17_gram163_run0_eq : (box27686_17_gram161_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9739873a9409740b39898735273917340313270984087a380a3849375a1a4718471a37143717031)) = box27686_17_gram163_run0 := by decide +kernel

private theorem box27686_17_gram163_run : box27686_17_gram161_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9739873a9409740b39898735273917340313270984087a380a3849375a1a4718471a37143717031) = box27686_17_gram163_run0 :=
  box27686_17_gram163_run0_eq

def box27686_17_gram163 : Tree 12 := .close 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81b1988793b193a9739873a9409740b39898735273917340313270984087a380a3849375a1a4718471a37143717031
private theorem box27686_17_gram163_checked : box27686_17_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram163_run (by decide +kernel)

def box27686_17_gram161 : Tree 12 := .split 7 0x879384939871a041974087a37031 1 7 (-126464569001376) box27686_17_gram162 box27686_17_gram163
private theorem box27686_17_gram161_checked : box27686_17_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram160_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram161_run box27686_17_gram161_left_eq box27686_17_gram161_right_eq box27686_17_gram162_checked box27686_17_gram163_checked

private def box27686_17_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram160_right.bind (run row27686Orientation.signs 6 0x84a787939871974087a37031))).map Grid.toRows)
private def box27686_17_gram164_run0 : Option (Grid 12) := box27686_17_gram164_run0Rows.map Grid.ofRows
private theorem box27686_17_gram164_run0_eq : (box27686_17_gram160_right.bind (run row27686Orientation.signs 6 0x84a787939871974087a37031)) = box27686_17_gram164_run0 := by decide +kernel

private theorem box27686_17_gram164_run : box27686_17_gram160_right.bind (run row27686Orientation.signs 6 0x84a787939871974087a37031) = box27686_17_gram164_run0 :=
  box27686_17_gram164_run0_eq

private def box27686_17_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram164_run0 0 0 1 7 (-126464569001376) false).map Grid.toRows)
private def box27686_17_gram164_left : Option (Grid 12) := box27686_17_gram164_leftRows.map Grid.ofRows
private theorem box27686_17_gram164_left_eq : splitChild? row27686Orientation.signs box27686_17_gram164_run0 0 0 1 7 (-126464569001376) false = box27686_17_gram164_left := by decide +kernel

private def box27686_17_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram164_run0 0 0 1 7 (-126464569001376) true).map Grid.toRows)
private def box27686_17_gram164_right : Option (Grid 12) := box27686_17_gram164_rightRows.map Grid.ofRows
private theorem box27686_17_gram164_right_eq : splitChild? row27686Orientation.signs box27686_17_gram164_run0 0 0 1 7 (-126464569001376) true = box27686_17_gram164_right := by decide +kernel

private def box27686_17_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram164_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3ba73b573b781a341a490b3a9a9b8b7a88091ba81a940b198b1939873917381739740b3988793987390738073a04140319840974087a38493a0739073807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_17_gram165_run0 : Option (Grid 12) := box27686_17_gram165_run0Rows.map Grid.ofRows
private theorem box27686_17_gram165_run0_eq : (box27686_17_gram164_left.bind (run row27686Orientation.signs 32 0x803181b991b8b1a5917497a3ba73b573b781a341a490b3a9a9b8b7a88091ba81a940b198b1939873917381739740b3988793987390738073a04140319840974087a38493a0739073807375a1a4718471a37143717031)) = box27686_17_gram165_run0 := by decide +kernel

private def box27686_17_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram165_run0.bind (run row27686Orientation.signs 11 0x803181b991b8b1a5917497a3ba73b573b781a341a490))).map Grid.toRows)
private def box27686_17_gram165_run32 : Option (Grid 12) := box27686_17_gram165_run32Rows.map Grid.ofRows
private theorem box27686_17_gram165_run32_eq : (box27686_17_gram165_run0.bind (run row27686Orientation.signs 11 0x803181b991b8b1a5917497a3ba73b573b781a341a490)) = box27686_17_gram165_run32 := by decide +kernel

private theorem box27686_17_gram165_run : box27686_17_gram164_left.bind (run row27686Orientation.signs 43 0x803181b991b8b1a5917497a3ba73b573b781a341a490b3a9a9b8b7a88091ba81a940b198b1939873917381739740b3988793987390738073a04140319840974087a38493a0739073807375a1a4718471a37143717031) = box27686_17_gram165_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x803181b991b8b1a5917497a3ba73b573b781a341a490b3a9a9b8b7a88091ba81a940b198b1939873917381739740b3988793987390738073a04140319840974087a38493a0739073807375a1a4718471a37143717031 box27686_17_gram165_run0_eq (box27686_17_gram165_run32_eq)

def box27686_17_gram165 : Tree 12 := .close 43 0x803181b991b8b1a5917497a3ba73b573b781a341a490b3a9a9b8b7a88091ba81a940b198b1939873917381739740b3988793987390738073a04140319840974087a38493a0739073807375a1a4718471a37143717031
private theorem box27686_17_gram165_checked : box27686_17_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram165_run (by decide +kernel)

private def box27686_17_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram164_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b732b7a8b397b265b573ba81b7a8b1988173ba81b781b1988793b1939740b3989873a273527391732173403132709840974087a375a384939073807375a18471a37143717031))).map Grid.toRows)
private def box27686_17_gram166_run0 : Option (Grid 12) := box27686_17_gram166_run0Rows.map Grid.ofRows
private theorem box27686_17_gram166_run0_eq : (box27686_17_gram164_right.bind (run row27686Orientation.signs 32 0xa15252b6b265b573b273b732b7a8b397b265b573ba81b7a8b1988173ba81b781b1988793b1939740b3989873a273527391732173403132709840974087a375a384939073807375a18471a37143717031)) = box27686_17_gram166_run0 := by decide +kernel

private def box27686_17_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram166_run0.bind (run row27686Orientation.signs 8 0xa15252b6b265b573b273b732b7a8b397))).map Grid.toRows)
private def box27686_17_gram166_run32 : Option (Grid 12) := box27686_17_gram166_run32Rows.map Grid.ofRows
private theorem box27686_17_gram166_run32_eq : (box27686_17_gram166_run0.bind (run row27686Orientation.signs 8 0xa15252b6b265b573b273b732b7a8b397)) = box27686_17_gram166_run32 := by decide +kernel

private theorem box27686_17_gram166_run : box27686_17_gram164_right.bind (run row27686Orientation.signs 40 0xa15252b6b265b573b273b732b7a8b397b265b573ba81b7a8b1988173ba81b781b1988793b1939740b3989873a273527391732173403132709840974087a375a384939073807375a18471a37143717031) = box27686_17_gram166_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa15252b6b265b573b273b732b7a8b397b265b573ba81b7a8b1988173ba81b781b1988793b1939740b3989873a273527391732173403132709840974087a375a384939073807375a18471a37143717031 box27686_17_gram166_run0_eq (box27686_17_gram166_run32_eq)

def box27686_17_gram166 : Tree 12 := .close 40 0xa15252b6b265b573b273b732b7a8b397b265b573ba81b7a8b1988173ba81b781b1988793b1939740b3989873a273527391732173403132709840974087a375a384939073807375a18471a37143717031
private theorem box27686_17_gram166_checked : box27686_17_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram166_run (by decide +kernel)

def box27686_17_gram164 : Tree 12 := .split 6 0x84a787939871974087a37031 1 7 (-126464569001376) box27686_17_gram165 box27686_17_gram166
private theorem box27686_17_gram164_checked : box27686_17_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram160_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram164_run box27686_17_gram164_left_eq box27686_17_gram164_right_eq box27686_17_gram165_checked box27686_17_gram166_checked

def box27686_17_gram160 : Tree 12 := .split 2 0xa341a471 3 7 (-19427885268775) box27686_17_gram161 box27686_17_gram164
private theorem box27686_17_gram160_checked : box27686_17_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram160_run box27686_17_gram160_left_eq box27686_17_gram160_right_eq box27686_17_gram161_checked box27686_17_gram164_checked

def box27686_17_gram152 : Tree 12 := .split 5 0xa9414031914343719741 1 10 (137985745758451) box27686_17_gram153 box27686_17_gram160
private theorem box27686_17_gram152_checked : box27686_17_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram152_run box27686_17_gram152_left_eq box27686_17_gram152_right_eq box27686_17_gram153_checked box27686_17_gram160_checked

def box27686_17_gram138 : Tree 12 := .split 1 0x4375 1 7 (-137985745758452) box27686_17_gram139 box27686_17_gram152
theorem box27686_17_gram138_checked : box27686_17_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram137_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram138_run box27686_17_gram138_left_eq box27686_17_gram138_right_eq box27686_17_gram139_checked box27686_17_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

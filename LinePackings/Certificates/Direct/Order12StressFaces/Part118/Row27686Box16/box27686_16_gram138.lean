module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram137_left.bind (run row27686Orientation.signs 2 0x95414375))).map Grid.toRows)
private def box27686_16_gram138_run0 : Option (Grid 12) := box27686_16_gram138_run0Rows.map Grid.ofRows
private theorem box27686_16_gram138_run0_eq : (box27686_16_gram137_left.bind (run row27686Orientation.signs 2 0x95414375)) = box27686_16_gram138_run0 := by decide +kernel

private theorem box27686_16_gram138_run : box27686_16_gram137_left.bind (run row27686Orientation.signs 2 0x95414375) = box27686_16_gram138_run0 :=
  box27686_16_gram138_run0_eq

private def box27686_16_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram138_run0 0 0 1 7 (-137666693116436) false).map Grid.toRows)
private def box27686_16_gram138_left : Option (Grid 12) := box27686_16_gram138_leftRows.map Grid.ofRows
private theorem box27686_16_gram138_left_eq : splitChild? row27686Orientation.signs box27686_16_gram138_run0 0 0 1 7 (-137666693116436) false = box27686_16_gram138_left := by decide +kernel

private def box27686_16_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram138_run0 0 0 1 7 (-137666693116436) true).map Grid.toRows)
private def box27686_16_gram138_right : Option (Grid 12) := box27686_16_gram138_rightRows.map Grid.ofRows
private theorem box27686_16_gram138_right_eq : splitChild? row27686Orientation.signs box27686_16_gram138_run0 0 0 1 7 (-137666693116436) true = box27686_16_gram138_right := by decide +kernel

private def box27686_16_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram138_left.bind (run row27686Orientation.signs 6 0xa94140319740437197417031))).map Grid.toRows)
private def box27686_16_gram139_run0 : Option (Grid 12) := box27686_16_gram139_run0Rows.map Grid.ofRows
private theorem box27686_16_gram139_run0_eq : (box27686_16_gram138_left.bind (run row27686Orientation.signs 6 0xa94140319740437197417031)) = box27686_16_gram139_run0 := by decide +kernel

private theorem box27686_16_gram139_run : box27686_16_gram138_left.bind (run row27686Orientation.signs 6 0xa94140319740437197417031) = box27686_16_gram139_run0 :=
  box27686_16_gram139_run0_eq

private def box27686_16_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram139_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram139_left : Option (Grid 12) := box27686_16_gram139_leftRows.map Grid.ofRows
private theorem box27686_16_gram139_left_eq : splitChild? row27686Orientation.signs box27686_16_gram139_run0 0 0 1 10 (137666693116435) false = box27686_16_gram139_left := by decide +kernel

private def box27686_16_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram139_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram139_right : Option (Grid 12) := box27686_16_gram139_rightRows.map Grid.ofRows
private theorem box27686_16_gram139_right_eq : splitChild? row27686Orientation.signs box27686_16_gram139_run0 0 0 1 10 (137666693116435) true = box27686_16_gram139_right := by decide +kernel

private def box27686_16_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram139_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_16_gram140_run0 : Option (Grid 12) := box27686_16_gram140_run0Rows.map Grid.ofRows
private theorem box27686_16_gram140_run0_eq : (box27686_16_gram139_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471)) = box27686_16_gram140_run0 := by decide +kernel

private theorem box27686_16_gram140_run : box27686_16_gram139_left.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471) = box27686_16_gram140_run0 :=
  box27686_16_gram140_run0_eq

private def box27686_16_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram140_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram140_left : Option (Grid 12) := box27686_16_gram140_leftRows.map Grid.ofRows
private theorem box27686_16_gram140_left_eq : splitChild? row27686Orientation.signs box27686_16_gram140_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram140_left := by decide +kernel

private def box27686_16_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram140_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram140_right : Option (Grid 12) := box27686_16_gram140_rightRows.map Grid.ofRows
private theorem box27686_16_gram140_right_eq : splitChild? row27686Orientation.signs box27686_16_gram140_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram140_right := by decide +kernel

private def box27686_16_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram140_left.bind (run row27686Orientation.signs 9 0x9870809191739073a940974087a390737031))).map Grid.toRows)
private def box27686_16_gram141_run0 : Option (Grid 12) := box27686_16_gram141_run0Rows.map Grid.ofRows
private theorem box27686_16_gram141_run0_eq : (box27686_16_gram140_left.bind (run row27686Orientation.signs 9 0x9870809191739073a940974087a390737031)) = box27686_16_gram141_run0 := by decide +kernel

private theorem box27686_16_gram141_run : box27686_16_gram140_left.bind (run row27686Orientation.signs 9 0x9870809191739073a940974087a390737031) = box27686_16_gram141_run0 :=
  box27686_16_gram141_run0_eq

private def box27686_16_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram141_run0 0 0 1 7 (-149210258988271) false).map Grid.toRows)
private def box27686_16_gram141_left : Option (Grid 12) := box27686_16_gram141_leftRows.map Grid.ofRows
private theorem box27686_16_gram141_left_eq : splitChild? row27686Orientation.signs box27686_16_gram141_run0 0 0 1 7 (-149210258988271) false = box27686_16_gram141_left := by decide +kernel

private def box27686_16_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram141_run0 0 0 1 7 (-149210258988271) true).map Grid.toRows)
private def box27686_16_gram141_right : Option (Grid 12) := box27686_16_gram141_rightRows.map Grid.ofRows
private theorem box27686_16_gram141_right_eq : splitChild? row27686Orientation.signs box27686_16_gram141_run0 0 0 1 7 (-149210258988271) true = box27686_16_gram141_right := by decide +kernel

private def box27686_16_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram141_left.bind (run row27686Orientation.signs 6 0xa09790a4a094a983a471a371))).map Grid.toRows)
private def box27686_16_gram142_run0 : Option (Grid 12) := box27686_16_gram142_run0Rows.map Grid.ofRows
private theorem box27686_16_gram142_run0_eq : (box27686_16_gram141_left.bind (run row27686Orientation.signs 6 0xa09790a4a094a983a471a371)) = box27686_16_gram142_run0 := by decide +kernel

private theorem box27686_16_gram142_run : box27686_16_gram141_left.bind (run row27686Orientation.signs 6 0xa09790a4a094a983a471a371) = box27686_16_gram142_run0 :=
  box27686_16_gram142_run0_eq

def box27686_16_gram142 : Tree 12 := .close 6 0xa09790a4a094a983a471a371
private theorem box27686_16_gram142_checked : box27686_16_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram141_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram142_run (by decide +kernel)

private def box27686_16_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram141_right.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a471a3717031))).map Grid.toRows)
private def box27686_16_gram143_run0 : Option (Grid 12) := box27686_16_gram143_run0Rows.map Grid.ofRows
private theorem box27686_16_gram143_run0_eq : (box27686_16_gram141_right.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a471a3717031)) = box27686_16_gram143_run0 := by decide +kernel

private theorem box27686_16_gram143_run : box27686_16_gram141_right.bind (run row27686Orientation.signs 7 0xa09790a4a094a983a471a3717031) = box27686_16_gram143_run0 :=
  box27686_16_gram143_run0_eq

def box27686_16_gram143 : Tree 12 := .close 7 0xa09790a4a094a983a471a3717031
private theorem box27686_16_gram143_checked : box27686_16_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram143_run (by decide +kernel)

def box27686_16_gram141 : Tree 12 := .split 9 0x9870809191739073a940974087a390737031 1 7 (-149210258988271) box27686_16_gram142 box27686_16_gram143
private theorem box27686_16_gram141_checked : box27686_16_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram141_run box27686_16_gram141_left_eq box27686_16_gram141_right_eq box27686_16_gram142_checked box27686_16_gram143_checked

private def box27686_16_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram140_right.bind (run row27686Orientation.signs 10 0x98708793987090738091974087a3917390737031))).map Grid.toRows)
private def box27686_16_gram144_run0 : Option (Grid 12) := box27686_16_gram144_run0Rows.map Grid.ofRows
private theorem box27686_16_gram144_run0_eq : (box27686_16_gram140_right.bind (run row27686Orientation.signs 10 0x98708793987090738091974087a3917390737031)) = box27686_16_gram144_run0 := by decide +kernel

private theorem box27686_16_gram144_run : box27686_16_gram140_right.bind (run row27686Orientation.signs 10 0x98708793987090738091974087a3917390737031) = box27686_16_gram144_run0 :=
  box27686_16_gram144_run0_eq

private def box27686_16_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram144_run0 0 0 1 7 (-149210258988271) false).map Grid.toRows)
private def box27686_16_gram144_left : Option (Grid 12) := box27686_16_gram144_leftRows.map Grid.ofRows
private theorem box27686_16_gram144_left_eq : splitChild? row27686Orientation.signs box27686_16_gram144_run0 0 0 1 7 (-149210258988271) false = box27686_16_gram144_left := by decide +kernel

private def box27686_16_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram144_run0 0 0 1 7 (-149210258988271) true).map Grid.toRows)
private def box27686_16_gram144_right : Option (Grid 12) := box27686_16_gram144_rightRows.map Grid.ofRows
private theorem box27686_16_gram144_right_eq : splitChild? row27686Orientation.signs box27686_16_gram144_run0 0 0 1 7 (-149210258988271) true = box27686_16_gram144_right := by decide +kernel

private def box27686_16_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram144_left.bind (run row27686Orientation.signs 10 0xa083a041a37080a7a094a9839073a471a3717031))).map Grid.toRows)
private def box27686_16_gram145_run0 : Option (Grid 12) := box27686_16_gram145_run0Rows.map Grid.ofRows
private theorem box27686_16_gram145_run0_eq : (box27686_16_gram144_left.bind (run row27686Orientation.signs 10 0xa083a041a37080a7a094a9839073a471a3717031)) = box27686_16_gram145_run0 := by decide +kernel

private theorem box27686_16_gram145_run : box27686_16_gram144_left.bind (run row27686Orientation.signs 10 0xa083a041a37080a7a094a9839073a471a3717031) = box27686_16_gram145_run0 :=
  box27686_16_gram145_run0_eq

def box27686_16_gram145 : Tree 12 := .close 10 0xa083a041a37080a7a094a9839073a471a3717031
private theorem box27686_16_gram145_checked : box27686_16_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram145_run (by decide +kernel)

private def box27686_16_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram144_right.bind (run row27686Orientation.signs 7 0xa094a983987087a380a3a471a371))).map Grid.toRows)
private def box27686_16_gram146_run0 : Option (Grid 12) := box27686_16_gram146_run0Rows.map Grid.ofRows
private theorem box27686_16_gram146_run0_eq : (box27686_16_gram144_right.bind (run row27686Orientation.signs 7 0xa094a983987087a380a3a471a371)) = box27686_16_gram146_run0 := by decide +kernel

private theorem box27686_16_gram146_run : box27686_16_gram144_right.bind (run row27686Orientation.signs 7 0xa094a983987087a380a3a471a371) = box27686_16_gram146_run0 :=
  box27686_16_gram146_run0_eq

def box27686_16_gram146 : Tree 12 := .close 7 0xa094a983987087a380a3a471a371
private theorem box27686_16_gram146_checked : box27686_16_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram146_run (by decide +kernel)

def box27686_16_gram144 : Tree 12 := .split 10 0x98708793987090738091974087a3917390737031 1 7 (-149210258988271) box27686_16_gram145 box27686_16_gram146
private theorem box27686_16_gram144_checked : box27686_16_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram140_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram144_run box27686_16_gram144_left_eq box27686_16_gram144_right_eq box27686_16_gram145_checked box27686_16_gram146_checked

def box27686_16_gram140 : Tree 12 := .split 7 0x80a3a051a341a041504154a1a471 3 7 (-19883711533846) box27686_16_gram141 box27686_16_gram144
private theorem box27686_16_gram140_checked : box27686_16_gram140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram139_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram140_run box27686_16_gram140_left_eq box27686_16_gram140_right_eq box27686_16_gram141_checked box27686_16_gram144_checked

private def box27686_16_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram139_right.bind (run row27686Orientation.signs 7 0x80a3a051a341a041507375a1a471))).map Grid.toRows)
private def box27686_16_gram147_run0 : Option (Grid 12) := box27686_16_gram147_run0Rows.map Grid.ofRows
private theorem box27686_16_gram147_run0_eq : (box27686_16_gram139_right.bind (run row27686Orientation.signs 7 0x80a3a051a341a041507375a1a471)) = box27686_16_gram147_run0 := by decide +kernel

private theorem box27686_16_gram147_run : box27686_16_gram139_right.bind (run row27686Orientation.signs 7 0x80a3a051a341a041507375a1a471) = box27686_16_gram147_run0 :=
  box27686_16_gram147_run0_eq

private def box27686_16_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram147_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram147_left : Option (Grid 12) := box27686_16_gram147_leftRows.map Grid.ofRows
private theorem box27686_16_gram147_left_eq : splitChild? row27686Orientation.signs box27686_16_gram147_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram147_left := by decide +kernel

private def box27686_16_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram147_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram147_right : Option (Grid 12) := box27686_16_gram147_rightRows.map Grid.ofRows
private theorem box27686_16_gram147_right_eq : splitChild? row27686Orientation.signs box27686_16_gram147_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram147_right := by decide +kernel

private def box27686_16_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram147_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a07497a3a4717031a49071a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a940a387879391739870974087a380a3879390738091a341a041403198709740914087a391739073807343717031))).map Grid.toRows)
private def box27686_16_gram148_run0 : Option (Grid 12) := box27686_16_gram148_run0Rows.map Grid.ofRows
private theorem box27686_16_gram148_run0_eq : (box27686_16_gram147_left.bind (run row27686Orientation.signs 32 0xa09790a4a094a07497a3a4717031a49071a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a940a387879391739870974087a380a3879390738091a341a041403198709740914087a391739073807343717031)) = box27686_16_gram148_run0 := by decide +kernel

private def box27686_16_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram148_run0.bind (run row27686Orientation.signs 21 0xa09790a4a094a07497a3a4717031a49071a9a9b89873ba81b19887a3b19398738173b398a38787a39873))).map Grid.toRows)
private def box27686_16_gram148_run32 : Option (Grid 12) := box27686_16_gram148_run32Rows.map Grid.ofRows
private theorem box27686_16_gram148_run32_eq : (box27686_16_gram148_run0.bind (run row27686Orientation.signs 21 0xa09790a4a094a07497a3a4717031a49071a9a9b89873ba81b19887a3b19398738173b398a38787a39873)) = box27686_16_gram148_run32 := by decide +kernel

private theorem box27686_16_gram148_run : box27686_16_gram147_left.bind (run row27686Orientation.signs 53 0xa09790a4a094a07497a3a4717031a49071a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a940a387879391739870974087a380a3879390738091a341a041403198709740914087a391739073807343717031) = box27686_16_gram148_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa09790a4a094a07497a3a4717031a49071a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a940a387879391739870974087a380a3879390738091a341a041403198709740914087a391739073807343717031 box27686_16_gram148_run0_eq (box27686_16_gram148_run32_eq)

def box27686_16_gram148 : Tree 12 := .close 53 0xa09790a4a094a07497a3a4717031a49071a9a9b89873ba81b19887a3b19398738173b398a38787a398739870a38787a3a38787a3a38787a3a38787a3a940a387879391739870974087a380a3879390738091a341a041403198709740914087a391739073807343717031
private theorem box27686_16_gram148_checked : box27686_16_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram147_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram148_run (by decide +kernel)

private theorem box27686_16_gram149_run : box27686_16_gram147_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram147_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram147_right

private def box27686_16_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram147_right 0 0 1 7 (-149210258988271) false).map Grid.toRows)
private def box27686_16_gram149_left : Option (Grid 12) := box27686_16_gram149_leftRows.map Grid.ofRows
private theorem box27686_16_gram149_left_eq : splitChild? row27686Orientation.signs box27686_16_gram147_right 0 0 1 7 (-149210258988271) false = box27686_16_gram149_left := by decide +kernel

private def box27686_16_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram147_right 0 0 1 7 (-149210258988271) true).map Grid.toRows)
private def box27686_16_gram149_right : Option (Grid 12) := box27686_16_gram149_rightRows.map Grid.ofRows
private theorem box27686_16_gram149_right_eq : splitChild? row27686Orientation.signs box27686_16_gram147_right 0 0 1 7 (-149210258988271) true = box27686_16_gram149_right := by decide +kernel

private def box27686_16_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram149_left.bind (run row27686Orientation.signs 24 0x758385b995b8b59885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a371537175317031))).map Grid.toRows)
private def box27686_16_gram150_run0 : Option (Grid 12) := box27686_16_gram150_run0Rows.map Grid.ofRows
private theorem box27686_16_gram150_run0_eq : (box27686_16_gram149_left.bind (run row27686Orientation.signs 24 0x758385b995b8b59885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a371537175317031)) = box27686_16_gram150_run0 := by decide +kernel

private theorem box27686_16_gram150_run : box27686_16_gram149_left.bind (run row27686Orientation.signs 24 0x758385b995b8b59885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a371537175317031) = box27686_16_gram150_run0 :=
  box27686_16_gram150_run0_eq

def box27686_16_gram150 : Tree 12 := .close 24 0x758385b995b8b59885a787a375a3b57395738573b7a8b398a387879398739870974087a3907375a1a371537175317031
private theorem box27686_16_gram150_checked : box27686_16_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram149_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram150_run (by decide +kernel)

private def box27686_16_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram149_right.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b19391738173b39887939873a0419870974087a39073a471a3717031))).map Grid.toRows)
private def box27686_16_gram151_run0 : Option (Grid 12) := box27686_16_gram151_run0Rows.map Grid.ofRows
private theorem box27686_16_gram151_run0_eq : (box27686_16_gram149_right.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b19391738173b39887939873a0419870974087a39073a471a3717031)) = box27686_16_gram151_run0 := by decide +kernel

private theorem box27686_16_gram151_run : box27686_16_gram149_right.bind (run row27686Orientation.signs 19 0x40a9a9b8ba81a940b198b19391738173b39887939873a0419870974087a39073a471a3717031) = box27686_16_gram151_run0 :=
  box27686_16_gram151_run0_eq

def box27686_16_gram151 : Tree 12 := .close 19 0x40a9a9b8ba81a940b198b19391738173b39887939873a0419870974087a39073a471a3717031
private theorem box27686_16_gram151_checked : box27686_16_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram149_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram151_run (by decide +kernel)

def box27686_16_gram149 : Tree 12 := .split 0 0x0 1 7 (-149210258988271) box27686_16_gram150 box27686_16_gram151
private theorem box27686_16_gram149_checked : box27686_16_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram147_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram149_run box27686_16_gram149_left_eq box27686_16_gram149_right_eq box27686_16_gram150_checked box27686_16_gram151_checked

def box27686_16_gram147 : Tree 12 := .split 7 0x80a3a051a341a041507375a1a471 3 7 (-19883711533846) box27686_16_gram148 box27686_16_gram149
private theorem box27686_16_gram147_checked : box27686_16_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram139_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram147_run box27686_16_gram147_left_eq box27686_16_gram147_right_eq box27686_16_gram148_checked box27686_16_gram149_checked

def box27686_16_gram139 : Tree 12 := .split 6 0xa94140319740437197417031 1 10 (137666693116435) box27686_16_gram140 box27686_16_gram147
private theorem box27686_16_gram139_checked : box27686_16_gram139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram138_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram139_run box27686_16_gram139_left_eq box27686_16_gram139_right_eq box27686_16_gram140_checked box27686_16_gram147_checked

private def box27686_16_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram138_right.bind (run row27686Orientation.signs 5 0x97404031437197417031))).map Grid.toRows)
private def box27686_16_gram152_run0 : Option (Grid 12) := box27686_16_gram152_run0Rows.map Grid.ofRows
private theorem box27686_16_gram152_run0_eq : (box27686_16_gram138_right.bind (run row27686Orientation.signs 5 0x97404031437197417031)) = box27686_16_gram152_run0 := by decide +kernel

private theorem box27686_16_gram152_run : box27686_16_gram138_right.bind (run row27686Orientation.signs 5 0x97404031437197417031) = box27686_16_gram152_run0 :=
  box27686_16_gram152_run0_eq

private def box27686_16_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram152_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram152_left : Option (Grid 12) := box27686_16_gram152_leftRows.map Grid.ofRows
private theorem box27686_16_gram152_left_eq : splitChild? row27686Orientation.signs box27686_16_gram152_run0 0 0 1 10 (137666693116435) false = box27686_16_gram152_left := by decide +kernel

private def box27686_16_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram152_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram152_right : Option (Grid 12) := box27686_16_gram152_rightRows.map Grid.ofRows
private theorem box27686_16_gram152_right_eq : splitChild? row27686Orientation.signs box27686_16_gram152_run0 0 0 1 10 (137666693116435) true = box27686_16_gram152_right := by decide +kernel

private def box27686_16_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram152_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_16_gram153_run0 : Option (Grid 12) := box27686_16_gram153_run0Rows.map Grid.ofRows
private theorem box27686_16_gram153_run0_eq : (box27686_16_gram152_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_16_gram153_run0 := by decide +kernel

private theorem box27686_16_gram153_run : box27686_16_gram152_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_16_gram153_run0 :=
  box27686_16_gram153_run0_eq

private def box27686_16_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram153_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram153_left : Option (Grid 12) := box27686_16_gram153_leftRows.map Grid.ofRows
private theorem box27686_16_gram153_left_eq : splitChild? row27686Orientation.signs box27686_16_gram153_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram153_left := by decide +kernel

private def box27686_16_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram153_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram153_right : Option (Grid 12) := box27686_16_gram153_rightRows.map Grid.ofRows
private theorem box27686_16_gram153_right_eq : splitChild? row27686Orientation.signs box27686_16_gram153_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram153_right := by decide +kernel

private def box27686_16_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram153_left.bind (run row27686Orientation.signs 27 0x879398408493984084938091984084939173847198319740914084a780a38793917390739871a0414031974087a39173a37143717031))).map Grid.toRows)
private def box27686_16_gram154_run0 : Option (Grid 12) := box27686_16_gram154_run0Rows.map Grid.ofRows
private theorem box27686_16_gram154_run0_eq : (box27686_16_gram153_left.bind (run row27686Orientation.signs 27 0x879398408493984084938091984084939173847198319740914084a780a38793917390739871a0414031974087a39173a37143717031)) = box27686_16_gram154_run0 := by decide +kernel

private theorem box27686_16_gram154_run : box27686_16_gram153_left.bind (run row27686Orientation.signs 27 0x879398408493984084938091984084939173847198319740914084a780a38793917390739871a0414031974087a39173a37143717031) = box27686_16_gram154_run0 :=
  box27686_16_gram154_run0_eq

private def box27686_16_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram154_run0 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram154_left : Option (Grid 12) := box27686_16_gram154_leftRows.map Grid.ofRows
private theorem box27686_16_gram154_left_eq : splitChild? row27686Orientation.signs box27686_16_gram154_run0 0 0 1 7 (-126123127244602) false = box27686_16_gram154_left := by decide +kernel

private def box27686_16_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram154_run0 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram154_right : Option (Grid 12) := box27686_16_gram154_rightRows.map Grid.ofRows
private theorem box27686_16_gram154_right_eq : splitChild? row27686Orientation.signs box27686_16_gram154_run0 0 0 1 7 (-126123127244602) true = box27686_16_gram154_right := by decide +kernel

private def box27686_16_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram154_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_16_gram155_run0 : Option (Grid 12) := box27686_16_gram155_run0Rows.map Grid.ofRows
private theorem box27686_16_gram155_run0_eq : (box27686_16_gram154_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_16_gram155_run0 := by decide +kernel

private theorem box27686_16_gram155_run : box27686_16_gram154_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_16_gram155_run0 :=
  box27686_16_gram155_run0_eq

def box27686_16_gram155 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_16_gram155_checked : box27686_16_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram154_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram155_run (by decide +kernel)

private def box27686_16_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram154_right.bind (run row27686Orientation.signs 11 0x87a387939871a371974073a887a387939871a3717031))).map Grid.toRows)
private def box27686_16_gram156_run0 : Option (Grid 12) := box27686_16_gram156_run0Rows.map Grid.ofRows
private theorem box27686_16_gram156_run0_eq : (box27686_16_gram154_right.bind (run row27686Orientation.signs 11 0x87a387939871a371974073a887a387939871a3717031)) = box27686_16_gram156_run0 := by decide +kernel

private theorem box27686_16_gram156_run : box27686_16_gram154_right.bind (run row27686Orientation.signs 11 0x87a387939871a371974073a887a387939871a3717031) = box27686_16_gram156_run0 :=
  box27686_16_gram156_run0_eq

def box27686_16_gram156 : Tree 12 := .close 11 0x87a387939871a371974073a887a387939871a3717031
private theorem box27686_16_gram156_checked : box27686_16_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram156_run (by decide +kernel)

def box27686_16_gram154 : Tree 12 := .split 27 0x879398408493984084938091984084939173847198319740914084a780a38793917390739871a0414031974087a39173a37143717031 1 7 (-126123127244602) box27686_16_gram155 box27686_16_gram156
private theorem box27686_16_gram154_checked : box27686_16_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram153_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram154_run box27686_16_gram154_left_eq box27686_16_gram154_right_eq box27686_16_gram155_checked box27686_16_gram156_checked

private theorem box27686_16_gram157_run : box27686_16_gram153_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram153_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram153_right

private def box27686_16_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram153_right 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram157_left : Option (Grid 12) := box27686_16_gram157_leftRows.map Grid.ofRows
private theorem box27686_16_gram157_left_eq : splitChild? row27686Orientation.signs box27686_16_gram153_right 0 0 1 7 (-126123127244602) false = box27686_16_gram157_left := by decide +kernel

private def box27686_16_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram153_right 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram157_right : Option (Grid 12) := box27686_16_gram157_rightRows.map Grid.ofRows
private theorem box27686_16_gram157_right_eq : splitChild? row27686Orientation.signs box27686_16_gram153_right 0 0 1 7 (-126123127244602) true = box27686_16_gram157_right := by decide +kernel

private def box27686_16_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram157_left.bind (run row27686Orientation.signs 15 0xa094a0848493a98398738073a0419870974087a380a3a073a471a3717031))).map Grid.toRows)
private def box27686_16_gram158_run0 : Option (Grid 12) := box27686_16_gram158_run0Rows.map Grid.ofRows
private theorem box27686_16_gram158_run0_eq : (box27686_16_gram157_left.bind (run row27686Orientation.signs 15 0xa094a0848493a98398738073a0419870974087a380a3a073a471a3717031)) = box27686_16_gram158_run0 := by decide +kernel

private theorem box27686_16_gram158_run : box27686_16_gram157_left.bind (run row27686Orientation.signs 15 0xa094a0848493a98398738073a0419870974087a380a3a073a471a3717031) = box27686_16_gram158_run0 :=
  box27686_16_gram158_run0_eq

def box27686_16_gram158 : Tree 12 := .close 15 0xa094a0848493a98398738073a0419870974087a380a3a073a471a3717031
private theorem box27686_16_gram158_checked : box27686_16_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram158_run (by decide +kernel)

private def box27686_16_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram157_right.bind (run row27686Orientation.signs 6 0x73a88793987187a39173a371))).map Grid.toRows)
private def box27686_16_gram159_run0 : Option (Grid 12) := box27686_16_gram159_run0Rows.map Grid.ofRows
private theorem box27686_16_gram159_run0_eq : (box27686_16_gram157_right.bind (run row27686Orientation.signs 6 0x73a88793987187a39173a371)) = box27686_16_gram159_run0 := by decide +kernel

private theorem box27686_16_gram159_run : box27686_16_gram157_right.bind (run row27686Orientation.signs 6 0x73a88793987187a39173a371) = box27686_16_gram159_run0 :=
  box27686_16_gram159_run0_eq

def box27686_16_gram159 : Tree 12 := .close 6 0x73a88793987187a39173a371
private theorem box27686_16_gram159_checked : box27686_16_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram159_run (by decide +kernel)

def box27686_16_gram157 : Tree 12 := .split 0 0x0 1 7 (-126123127244602) box27686_16_gram158 box27686_16_gram159
private theorem box27686_16_gram157_checked : box27686_16_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram153_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram157_run box27686_16_gram157_left_eq box27686_16_gram157_right_eq box27686_16_gram158_checked box27686_16_gram159_checked

def box27686_16_gram153 : Tree 12 := .split 1 0xa471 3 7 (-19883711533846) box27686_16_gram154 box27686_16_gram157
private theorem box27686_16_gram153_checked : box27686_16_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram152_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram153_run box27686_16_gram153_left_eq box27686_16_gram153_right_eq box27686_16_gram154_checked box27686_16_gram157_checked

private def box27686_16_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram152_right.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471))).map Grid.toRows)
private def box27686_16_gram160_run0 : Option (Grid 12) := box27686_16_gram160_run0Rows.map Grid.ofRows
private theorem box27686_16_gram160_run0_eq : (box27686_16_gram152_right.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471)) = box27686_16_gram160_run0 := by decide +kernel

private theorem box27686_16_gram160_run : box27686_16_gram152_right.bind (run row27686Orientation.signs 7 0x80a3a051a341a041504154a1a471) = box27686_16_gram160_run0 :=
  box27686_16_gram160_run0_eq

private def box27686_16_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram160_run0 0 0 3 7 (-19883711533846) false).map Grid.toRows)
private def box27686_16_gram160_left : Option (Grid 12) := box27686_16_gram160_leftRows.map Grid.ofRows
private theorem box27686_16_gram160_left_eq : splitChild? row27686Orientation.signs box27686_16_gram160_run0 0 0 3 7 (-19883711533846) false = box27686_16_gram160_left := by decide +kernel

private def box27686_16_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram160_run0 0 0 3 7 (-19883711533846) true).map Grid.toRows)
private def box27686_16_gram160_right : Option (Grid 12) := box27686_16_gram160_rightRows.map Grid.ofRows
private theorem box27686_16_gram160_right_eq : splitChild? row27686Orientation.signs box27686_16_gram160_run0 0 0 3 7 (-19883711533846) true = box27686_16_gram160_right := by decide +kernel

private def box27686_16_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram160_left.bind (run row27686Orientation.signs 5 0x84a78793981087a39173))).map Grid.toRows)
private def box27686_16_gram161_run0 : Option (Grid 12) := box27686_16_gram161_run0Rows.map Grid.ofRows
private theorem box27686_16_gram161_run0_eq : (box27686_16_gram160_left.bind (run row27686Orientation.signs 5 0x84a78793981087a39173)) = box27686_16_gram161_run0 := by decide +kernel

private theorem box27686_16_gram161_run : box27686_16_gram160_left.bind (run row27686Orientation.signs 5 0x84a78793981087a39173) = box27686_16_gram161_run0 :=
  box27686_16_gram161_run0_eq

private def box27686_16_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram161_run0 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram161_left : Option (Grid 12) := box27686_16_gram161_leftRows.map Grid.ofRows
private theorem box27686_16_gram161_left_eq : splitChild? row27686Orientation.signs box27686_16_gram161_run0 0 0 1 7 (-126123127244602) false = box27686_16_gram161_left := by decide +kernel

private def box27686_16_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram161_run0 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram161_right : Option (Grid 12) := box27686_16_gram161_rightRows.map Grid.ofRows
private theorem box27686_16_gram161_right_eq : splitChild? row27686Orientation.signs box27686_16_gram161_run0 0 0 1 7 (-126123127244602) true = box27686_16_gram161_right := by decide +kernel

private def box27686_16_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram161_left.bind (run row27686Orientation.signs 32 0xa094a074a4717031a49073a971a9a9b8ba81b198b1939873917381739073a9409740b39887939783a973987340319840974087a384938073a4718471a37143717031))).map Grid.toRows)
private def box27686_16_gram162_run0 : Option (Grid 12) := box27686_16_gram162_run0Rows.map Grid.ofRows
private theorem box27686_16_gram162_run0_eq : (box27686_16_gram161_left.bind (run row27686Orientation.signs 32 0xa094a074a4717031a49073a971a9a9b8ba81b198b1939873917381739073a9409740b39887939783a973987340319840974087a384938073a4718471a37143717031)) = box27686_16_gram162_run0 := by decide +kernel

private def box27686_16_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram162_run0.bind (run row27686Orientation.signs 1 0xa094))).map Grid.toRows)
private def box27686_16_gram162_run32 : Option (Grid 12) := box27686_16_gram162_run32Rows.map Grid.ofRows
private theorem box27686_16_gram162_run32_eq : (box27686_16_gram162_run0.bind (run row27686Orientation.signs 1 0xa094)) = box27686_16_gram162_run32 := by decide +kernel

private theorem box27686_16_gram162_run : box27686_16_gram161_left.bind (run row27686Orientation.signs 33 0xa094a074a4717031a49073a971a9a9b8ba81b198b1939873917381739073a9409740b39887939783a973987340319840974087a384938073a4718471a37143717031) = box27686_16_gram162_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa094a074a4717031a49073a971a9a9b8ba81b198b1939873917381739073a9409740b39887939783a973987340319840974087a384938073a4718471a37143717031 box27686_16_gram162_run0_eq (box27686_16_gram162_run32_eq)

def box27686_16_gram162 : Tree 12 := .close 33 0xa094a074a4717031a49073a971a9a9b8ba81b198b1939873917381739073a9409740b39887939783a973987340319840974087a384938073a4718471a37143717031
private theorem box27686_16_gram162_checked : box27686_16_gram162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram161_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram162_run (by decide +kernel)

private def box27686_16_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram161_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19390835273917381738091b3988793a9739873403132709840974087a380a38493914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_16_gram163_run0 : Option (Grid 12) := box27686_16_gram163_run0Rows.map Grid.ofRows
private theorem box27686_16_gram163_run0_eq : (box27686_16_gram161_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19390835273917381738091b3988793a9739873403132709840974087a380a38493914375a1a4718471a37143717031)) = box27686_16_gram163_run0 := by decide +kernel

private def box27686_16_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram163_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573))).map Grid.toRows)
private def box27686_16_gram163_run32 : Option (Grid 12) := box27686_16_gram163_run32Rows.map Grid.ofRows
private theorem box27686_16_gram163_run32_eq : (box27686_16_gram163_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573)) = box27686_16_gram163_run32 := by decide +kernel

private theorem box27686_16_gram163_run : box27686_16_gram161_right.bind (run row27686Orientation.signs 35 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19390835273917381738091b3988793a9739873403132709840974087a380a38493914375a1a4718471a37143717031) = box27686_16_gram163_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19390835273917381738091b3988793a9739873403132709840974087a380a38493914375a1a4718471a37143717031 box27686_16_gram163_run0_eq (box27686_16_gram163_run32_eq)

def box27686_16_gram163 : Tree 12 := .close 35 0x52b6b265b573b273b781b3a9a9b8b7a8ba81a940b198b19390835273917381738091b3988793a9739873403132709840974087a380a38493914375a1a4718471a37143717031
private theorem box27686_16_gram163_checked : box27686_16_gram163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram161_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram163_run (by decide +kernel)

def box27686_16_gram161 : Tree 12 := .split 5 0x84a78793981087a39173 1 7 (-126123127244602) box27686_16_gram162 box27686_16_gram163
private theorem box27686_16_gram161_checked : box27686_16_gram161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram160_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram161_run box27686_16_gram161_left_eq box27686_16_gram161_right_eq box27686_16_gram162_checked box27686_16_gram163_checked

private def box27686_16_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram160_right.bind (run row27686Orientation.signs 15 0x984084938471984084a7879384939073809198719740914087a391737031))).map Grid.toRows)
private def box27686_16_gram164_run0 : Option (Grid 12) := box27686_16_gram164_run0Rows.map Grid.ofRows
private theorem box27686_16_gram164_run0_eq : (box27686_16_gram160_right.bind (run row27686Orientation.signs 15 0x984084938471984084a7879384939073809198719740914087a391737031)) = box27686_16_gram164_run0 := by decide +kernel

private theorem box27686_16_gram164_run : box27686_16_gram160_right.bind (run row27686Orientation.signs 15 0x984084938471984084a7879384939073809198719740914087a391737031) = box27686_16_gram164_run0 :=
  box27686_16_gram164_run0_eq

private def box27686_16_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram164_run0 0 0 1 7 (-126123127244602) false).map Grid.toRows)
private def box27686_16_gram164_left : Option (Grid 12) := box27686_16_gram164_leftRows.map Grid.ofRows
private theorem box27686_16_gram164_left_eq : splitChild? row27686Orientation.signs box27686_16_gram164_run0 0 0 1 7 (-126123127244602) false = box27686_16_gram164_left := by decide +kernel

private def box27686_16_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram164_run0 0 0 1 7 (-126123127244602) true).map Grid.toRows)
private def box27686_16_gram164_right : Option (Grid 12) := box27686_16_gram164_rightRows.map Grid.ofRows
private theorem box27686_16_gram164_right_eq : splitChild? row27686Orientation.signs box27686_16_gram164_run0 0 0 1 7 (-126123127244602) true = box27686_16_gram164_right := by decide +kernel

private def box27686_16_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram164_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19390739740b39898735273917390735371a041403132709840974087a3a9839073807375a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram165_run0 : Option (Grid 12) := box27686_16_gram165_run0Rows.map Grid.ofRows
private theorem box27686_16_gram165_run0_eq : (box27686_16_gram164_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19390739740b39898735273917390735371a041403132709840974087a3a9839073807375a1a471a37143717031)) = box27686_16_gram165_run0 := by decide +kernel

private def box27686_16_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram165_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b753b3a9))).map Grid.toRows)
private def box27686_16_gram165_run32 : Option (Grid 12) := box27686_16_gram165_run32Rows.map Grid.ofRows
private theorem box27686_16_gram165_run32_eq : (box27686_16_gram165_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b753b3a9)) = box27686_16_gram165_run32 := by decide +kernel

private theorem box27686_16_gram165_run : box27686_16_gram164_left.bind (run row27686Orientation.signs 37 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19390739740b39898735273917390735371a041403132709840974087a3a9839073807375a1a471a37143717031) = box27686_16_gram165_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19390739740b39898735273917390735371a041403132709840974087a3a9839073807375a1a471a37143717031 box27686_16_gram165_run0_eq (box27686_16_gram165_run32_eq)

def box27686_16_gram165 : Tree 12 := .close 37 0x52b6b573b273b753b3a9a9b8b7a8b573ba81b781a940b7a8b1988793b19390739740b39898735273917390735371a041403132709840974087a3a9839073807375a1a471a37143717031
private theorem box27686_16_gram165_checked : box27686_16_gram165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram164_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram165_run (by decide +kernel)

private def box27686_16_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram164_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b732b397b265b573b7a8ba81b781b1988793b19398739740b398987352739173403132709840974087a375a18471a37143717031))).map Grid.toRows)
private def box27686_16_gram166_run0 : Option (Grid 12) := box27686_16_gram166_run0Rows.map Grid.ofRows
private theorem box27686_16_gram166_run0_eq : (box27686_16_gram164_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b732b397b265b573b7a8ba81b781b1988793b19398739740b398987352739173403132709840974087a375a18471a37143717031)) = box27686_16_gram166_run0 := by decide +kernel

private theorem box27686_16_gram166_run : box27686_16_gram164_right.bind (run row27686Orientation.signs 30 0x52b6b265b573b273b732b397b265b573b7a8ba81b781b1988793b19398739740b398987352739173403132709840974087a375a18471a37143717031) = box27686_16_gram166_run0 :=
  box27686_16_gram166_run0_eq

def box27686_16_gram166 : Tree 12 := .close 30 0x52b6b265b573b273b732b397b265b573b7a8ba81b781b1988793b19398739740b398987352739173403132709840974087a375a18471a37143717031
private theorem box27686_16_gram166_checked : box27686_16_gram166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram164_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram166_run (by decide +kernel)

def box27686_16_gram164 : Tree 12 := .split 15 0x984084938471984084a7879384939073809198719740914087a391737031 1 7 (-126123127244602) box27686_16_gram165 box27686_16_gram166
private theorem box27686_16_gram164_checked : box27686_16_gram164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram160_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram164_run box27686_16_gram164_left_eq box27686_16_gram164_right_eq box27686_16_gram165_checked box27686_16_gram166_checked

def box27686_16_gram160 : Tree 12 := .split 7 0x80a3a051a341a041504154a1a471 3 7 (-19883711533846) box27686_16_gram161 box27686_16_gram164
private theorem box27686_16_gram160_checked : box27686_16_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram160_run box27686_16_gram160_left_eq box27686_16_gram160_right_eq box27686_16_gram161_checked box27686_16_gram164_checked

def box27686_16_gram152 : Tree 12 := .split 5 0x97404031437197417031 1 10 (137666693116435) box27686_16_gram153 box27686_16_gram160
private theorem box27686_16_gram152_checked : box27686_16_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram138_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram152_run box27686_16_gram152_left_eq box27686_16_gram152_right_eq box27686_16_gram153_checked box27686_16_gram160_checked

def box27686_16_gram138 : Tree 12 := .split 2 0x95414375 1 7 (-137666693116436) box27686_16_gram139 box27686_16_gram152
theorem box27686_16_gram138_checked : box27686_16_gram138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram137_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram138_run box27686_16_gram138_left_eq box27686_16_gram138_right_eq box27686_16_gram139_checked box27686_16_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

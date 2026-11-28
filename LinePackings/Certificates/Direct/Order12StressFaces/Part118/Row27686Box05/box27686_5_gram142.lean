module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram112_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351))).map Grid.toRows)
private def box27686_5_gram142_run0 : Option (Grid 12) := box27686_5_gram142_run0Rows.map Grid.ofRows
private theorem box27686_5_gram142_run0_eq : (box27686_5_gram112_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351)) = box27686_5_gram142_run0 := by decide +kernel

private theorem box27686_5_gram142_run : box27686_5_gram112_right.bind (run row27686Orientation.signs 5 0x437575a354a1a451a351) = box27686_5_gram142_run0 :=
  box27686_5_gram142_run0_eq

private def box27686_5_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram142_run0 0 0 3 7 (-12724333488769) false).map Grid.toRows)
private def box27686_5_gram142_left : Option (Grid 12) := box27686_5_gram142_leftRows.map Grid.ofRows
private theorem box27686_5_gram142_left_eq : splitChild? row27686Orientation.signs box27686_5_gram142_run0 0 0 3 7 (-12724333488769) false = box27686_5_gram142_left := by decide +kernel

private def box27686_5_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram142_run0 0 0 3 7 (-12724333488769) true).map Grid.toRows)
private def box27686_5_gram142_right : Option (Grid 12) := box27686_5_gram142_rightRows.map Grid.ofRows
private theorem box27686_5_gram142_right_eq : splitChild? row27686Orientation.signs box27686_5_gram142_run0 0 0 3 7 (-12724333488769) true = box27686_5_gram142_right := by decide +kernel

private def box27686_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram142_left.bind (run row27686Orientation.signs 4 0x954187a391434371))).map Grid.toRows)
private def box27686_5_gram143_run0 : Option (Grid 12) := box27686_5_gram143_run0Rows.map Grid.ofRows
private theorem box27686_5_gram143_run0_eq : (box27686_5_gram142_left.bind (run row27686Orientation.signs 4 0x954187a391434371)) = box27686_5_gram143_run0 := by decide +kernel

private theorem box27686_5_gram143_run : box27686_5_gram142_left.bind (run row27686Orientation.signs 4 0x954187a391434371) = box27686_5_gram143_run0 :=
  box27686_5_gram143_run0_eq

private def box27686_5_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram143_run0 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram143_left : Option (Grid 12) := box27686_5_gram143_leftRows.map Grid.ofRows
private theorem box27686_5_gram143_left_eq : splitChild? row27686Orientation.signs box27686_5_gram143_run0 0 0 1 7 (-134169114948801) false = box27686_5_gram143_left := by decide +kernel

private def box27686_5_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram143_run0 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram143_right : Option (Grid 12) := box27686_5_gram143_rightRows.map Grid.ofRows
private theorem box27686_5_gram143_right_eq : splitChild? row27686Orientation.signs box27686_5_gram143_run0 0 0 1 7 (-134169114948801) true = box27686_5_gram143_right := by decide +kernel

private def box27686_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram143_left.bind (run row27686Orientation.signs 27 0x879391739840974090738471974084a780a3879384939871a04150414031a9409740a073a95395439143a47154714371974175417031))).map Grid.toRows)
private def box27686_5_gram144_run0 : Option (Grid 12) := box27686_5_gram144_run0Rows.map Grid.ofRows
private theorem box27686_5_gram144_run0_eq : (box27686_5_gram143_left.bind (run row27686Orientation.signs 27 0x879391739840974090738471974084a780a3879384939871a04150414031a9409740a073a95395439143a47154714371974175417031)) = box27686_5_gram144_run0 := by decide +kernel

private theorem box27686_5_gram144_run : box27686_5_gram143_left.bind (run row27686Orientation.signs 27 0x879391739840974090738471974084a780a3879384939871a04150414031a9409740a073a95395439143a47154714371974175417031) = box27686_5_gram144_run0 :=
  box27686_5_gram144_run0_eq

private def box27686_5_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram144_run0 0 0 1 10 (181320498889141) false).map Grid.toRows)
private def box27686_5_gram144_left : Option (Grid 12) := box27686_5_gram144_leftRows.map Grid.ofRows
private theorem box27686_5_gram144_left_eq : splitChild? row27686Orientation.signs box27686_5_gram144_run0 0 0 1 10 (181320498889141) false = box27686_5_gram144_left := by decide +kernel

private def box27686_5_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram144_run0 0 0 1 10 (181320498889141) true).map Grid.toRows)
private def box27686_5_gram144_right : Option (Grid 12) := box27686_5_gram144_rightRows.map Grid.ofRows
private theorem box27686_5_gram144_right_eq : splitChild? row27686Orientation.signs box27686_5_gram144_run0 0 0 1 10 (181320498889141) true = box27686_5_gram144_right := by decide +kernel

private def box27686_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram144_left.bind (run row27686Orientation.signs 32 0x109797b571a57094a1749174907475b397a375a3b783b5739573b7535371a341703197a0a490b3a973a9a9b8b7a8b375b573ba81b781b198b1939873b7a8b39887a3a9739873a341a041984084a787a375a1a471a451a051a341))).map Grid.toRows)
private def box27686_5_gram145_run0 : Option (Grid 12) := box27686_5_gram145_run0Rows.map Grid.ofRows
private theorem box27686_5_gram145_run0_eq : (box27686_5_gram144_left.bind (run row27686Orientation.signs 32 0x109797b571a57094a1749174907475b397a375a3b783b5739573b7535371a341703197a0a490b3a973a9a9b8b7a8b375b573ba81b781b198b1939873b7a8b39887a3a9739873a341a041984084a787a375a1a471a451a051a341)) = box27686_5_gram145_run0 := by decide +kernel

private def box27686_5_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram145_run0.bind (run row27686Orientation.signs 13 0x109797b571a57094a1749174907475b397a375a3b783b5739573))).map Grid.toRows)
private def box27686_5_gram145_run32 : Option (Grid 12) := box27686_5_gram145_run32Rows.map Grid.ofRows
private theorem box27686_5_gram145_run32_eq : (box27686_5_gram145_run0.bind (run row27686Orientation.signs 13 0x109797b571a57094a1749174907475b397a375a3b783b5739573)) = box27686_5_gram145_run32 := by decide +kernel

private theorem box27686_5_gram145_run : box27686_5_gram144_left.bind (run row27686Orientation.signs 45 0x109797b571a57094a1749174907475b397a375a3b783b5739573b7535371a341703197a0a490b3a973a9a9b8b7a8b375b573ba81b781b198b1939873b7a8b39887a3a9739873a341a041984084a787a375a1a471a451a051a341) = box27686_5_gram145_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x109797b571a57094a1749174907475b397a375a3b783b5739573b7535371a341703197a0a490b3a973a9a9b8b7a8b375b573ba81b781b198b1939873b7a8b39887a3a9739873a341a041984084a787a375a1a471a451a051a341 box27686_5_gram145_run0_eq (box27686_5_gram145_run32_eq)

def box27686_5_gram145 : Tree 12 := .close 45 0x109797b571a57094a1749174907475b397a375a3b783b5739573b7535371a341703197a0a490b3a973a9a9b8b7a8b375b573ba81b781b198b1939873b7a8b39887a3a9739873a341a041984084a787a375a1a471a451a051a341
private theorem box27686_5_gram145_checked : box27686_5_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram144_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram145_run (by decide +kernel)

private def box27686_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram144_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_5_gram146_run0 : Option (Grid 12) := box27686_5_gram146_run0Rows.map Grid.ofRows
private theorem box27686_5_gram146_run0_eq : (box27686_5_gram144_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_5_gram146_run0 := by decide +kernel

private theorem box27686_5_gram146_run : box27686_5_gram144_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_5_gram146_run0 :=
  box27686_5_gram146_run0_eq

def box27686_5_gram146 : Tree 12 := .close 1 0xa031
private theorem box27686_5_gram146_checked : box27686_5_gram146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram144_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram146_run (by decide +kernel)

def box27686_5_gram144 : Tree 12 := .split 27 0x879391739840974090738471974084a780a3879384939871a04150414031a9409740a073a95395439143a47154714371974175417031 1 10 (181320498889141) box27686_5_gram145 box27686_5_gram146
private theorem box27686_5_gram144_checked : box27686_5_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram143_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram144_run box27686_5_gram144_left_eq box27686_5_gram144_right_eq box27686_5_gram145_checked box27686_5_gram146_checked

private def box27686_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram143_right.bind (run row27686Orientation.signs 9 0x847187938493987140319740437197417031))).map Grid.toRows)
private def box27686_5_gram147_run0 : Option (Grid 12) := box27686_5_gram147_run0Rows.map Grid.ofRows
private theorem box27686_5_gram147_run0_eq : (box27686_5_gram143_right.bind (run row27686Orientation.signs 9 0x847187938493987140319740437197417031)) = box27686_5_gram147_run0 := by decide +kernel

private theorem box27686_5_gram147_run : box27686_5_gram143_right.bind (run row27686Orientation.signs 9 0x847187938493987140319740437197417031) = box27686_5_gram147_run0 :=
  box27686_5_gram147_run0_eq

private def box27686_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram147_run0 0 0 1 10 (181183861508961) false).map Grid.toRows)
private def box27686_5_gram147_left : Option (Grid 12) := box27686_5_gram147_leftRows.map Grid.ofRows
private theorem box27686_5_gram147_left_eq : splitChild? row27686Orientation.signs box27686_5_gram147_run0 0 0 1 10 (181183861508961) false = box27686_5_gram147_left := by decide +kernel

private def box27686_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram147_run0 0 0 1 10 (181183861508961) true).map Grid.toRows)
private def box27686_5_gram147_right : Option (Grid 12) := box27686_5_gram147_rightRows.map Grid.ofRows
private theorem box27686_5_gram147_right_eq : splitChild? row27686Orientation.signs box27686_5_gram147_run0 0 0 1 10 (181183861508961) true = box27686_5_gram147_right := by decide +kernel

private def box27686_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram147_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471))).map Grid.toRows)
private def box27686_5_gram148_run0 : Option (Grid 12) := box27686_5_gram148_run0Rows.map Grid.ofRows
private theorem box27686_5_gram148_run0_eq : (box27686_5_gram147_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471)) = box27686_5_gram148_run0 := by decide +kernel

private theorem box27686_5_gram148_run : box27686_5_gram147_left.bind (run row27686Orientation.signs 4 0x984080a3a041a471) = box27686_5_gram148_run0 :=
  box27686_5_gram148_run0_eq

private def box27686_5_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram148_run0 0 0 1 7 (-122381268963716) false).map Grid.toRows)
private def box27686_5_gram148_left : Option (Grid 12) := box27686_5_gram148_leftRows.map Grid.ofRows
private theorem box27686_5_gram148_left_eq : splitChild? row27686Orientation.signs box27686_5_gram148_run0 0 0 1 7 (-122381268963716) false = box27686_5_gram148_left := by decide +kernel

private def box27686_5_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram148_run0 0 0 1 7 (-122381268963716) true).map Grid.toRows)
private def box27686_5_gram148_right : Option (Grid 12) := box27686_5_gram148_rightRows.map Grid.ofRows
private theorem box27686_5_gram148_right_eq : splitChild? row27686Orientation.signs box27686_5_gram148_run0 0 0 1 7 (-122381268963716) true = box27686_5_gram148_right := by decide +kernel

private def box27686_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram148_left.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b7813270b7a8b398b1988793b1939873917370319740b39887a3987375a1a37173417031))).map Grid.toRows)
private def box27686_5_gram149_run0 : Option (Grid 12) := box27686_5_gram149_run0Rows.map Grid.ofRows
private theorem box27686_5_gram149_run0_eq : (box27686_5_gram148_left.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b7813270b7a8b398b1988793b1939873917370319740b39887a3987375a1a37173417031)) = box27686_5_gram149_run0 := by decide +kernel

private theorem box27686_5_gram149_run : box27686_5_gram148_left.bind (run row27686Orientation.signs 25 0x52b6b265b2a3b573a2735273ba81b7813270b7a8b398b1988793b1939873917370319740b39887a3987375a1a37173417031) = box27686_5_gram149_run0 :=
  box27686_5_gram149_run0_eq

def box27686_5_gram149 : Tree 12 := .close 25 0x52b6b265b2a3b573a2735273ba81b7813270b7a8b398b1988793b1939873917370319740b39887a3987375a1a37173417031
private theorem box27686_5_gram149_checked : box27686_5_gram149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram148_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram149_run (by decide +kernel)

private def box27686_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram148_right.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a27352733270b7a8b39898737031974087a38793b78375a1a37173417031))).map Grid.toRows)
private def box27686_5_gram150_run0 : Option (Grid 12) := box27686_5_gram150_run0Rows.map Grid.ofRows
private theorem box27686_5_gram150_run0_eq : (box27686_5_gram148_right.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a27352733270b7a8b39898737031974087a38793b78375a1a37173417031)) = box27686_5_gram150_run0 := by decide +kernel

private theorem box27686_5_gram150_run : box27686_5_gram148_right.bind (run row27686Orientation.signs 18 0x52b6b2a3b573a27352733270b7a8b39898737031974087a38793b78375a1a37173417031) = box27686_5_gram150_run0 :=
  box27686_5_gram150_run0_eq

def box27686_5_gram150 : Tree 12 := .close 18 0x52b6b2a3b573a27352733270b7a8b39898737031974087a38793b78375a1a37173417031
private theorem box27686_5_gram150_checked : box27686_5_gram150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram148_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram150_run (by decide +kernel)

def box27686_5_gram148 : Tree 12 := .split 4 0x984080a3a041a471 1 7 (-122381268963716) box27686_5_gram149 box27686_5_gram150
private theorem box27686_5_gram148_checked : box27686_5_gram148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram147_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram148_run box27686_5_gram148_left_eq box27686_5_gram148_right_eq box27686_5_gram149_checked box27686_5_gram150_checked

private def box27686_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram147_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_5_gram151_run0 : Option (Grid 12) := box27686_5_gram151_run0Rows.map Grid.ofRows
private theorem box27686_5_gram151_run0_eq : (box27686_5_gram147_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_5_gram151_run0 := by decide +kernel

private theorem box27686_5_gram151_run : box27686_5_gram147_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_5_gram151_run0 :=
  box27686_5_gram151_run0_eq

def box27686_5_gram151 : Tree 12 := .close 1 0xa031
private theorem box27686_5_gram151_checked : box27686_5_gram151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram147_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram151_run (by decide +kernel)

def box27686_5_gram147 : Tree 12 := .split 9 0x847187938493987140319740437197417031 1 10 (181183861508961) box27686_5_gram148 box27686_5_gram151
private theorem box27686_5_gram147_checked : box27686_5_gram147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram143_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram147_run box27686_5_gram147_left_eq box27686_5_gram147_right_eq box27686_5_gram148_checked box27686_5_gram151_checked

def box27686_5_gram143 : Tree 12 := .split 4 0x954187a391434371 1 7 (-134169114948801) box27686_5_gram144 box27686_5_gram147
private theorem box27686_5_gram143_checked : box27686_5_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram142_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram143_run box27686_5_gram143_left_eq box27686_5_gram143_right_eq box27686_5_gram144_checked box27686_5_gram147_checked

private def box27686_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031))).map Grid.toRows)
private def box27686_5_gram152_run0 : Option (Grid 12) := box27686_5_gram152_run0Rows.map Grid.ofRows
private theorem box27686_5_gram152_run0_eq : (box27686_5_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031)) = box27686_5_gram152_run0 := by decide +kernel

private theorem box27686_5_gram152_run : box27686_5_gram142_right.bind (run row27686Orientation.signs 8 0xa953954095415073547187a375a37031) = box27686_5_gram152_run0 :=
  box27686_5_gram152_run0_eq

private def box27686_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram152_run0 0 0 1 7 (-134169114948801) false).map Grid.toRows)
private def box27686_5_gram152_left : Option (Grid 12) := box27686_5_gram152_leftRows.map Grid.ofRows
private theorem box27686_5_gram152_left_eq : splitChild? row27686Orientation.signs box27686_5_gram152_run0 0 0 1 7 (-134169114948801) false = box27686_5_gram152_left := by decide +kernel

private def box27686_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram152_run0 0 0 1 7 (-134169114948801) true).map Grid.toRows)
private def box27686_5_gram152_right : Option (Grid 12) := box27686_5_gram152_rightRows.map Grid.ofRows
private theorem box27686_5_gram152_right_eq : splitChild? row27686Orientation.signs box27686_5_gram152_run0 0 0 1 7 (-134169114948801) true = box27686_5_gram152_right := by decide +kernel

private def box27686_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram152_left.bind (run row27686Orientation.signs 32 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a375a38793b7839873a3515031984097409073807384715371403184a7437587a375a387938493a3519870a9409740a0738073a471547153714371974175317031))).map Grid.toRows)
private def box27686_5_gram153_run0 : Option (Grid 12) := box27686_5_gram153_run0Rows.map Grid.ofRows
private theorem box27686_5_gram153_run0_eq : (box27686_5_gram152_left.bind (run row27686Orientation.signs 32 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a375a38793b7839873a3515031984097409073807384715371403184a7437587a375a387938493a3519870a9409740a0738073a471547153714371974175317031)) = box27686_5_gram153_run0 := by decide +kernel

private def box27686_5_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram153_run0.bind (run row27686Orientation.signs 32 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a3))).map Grid.toRows)
private def box27686_5_gram153_run32 : Option (Grid 12) := box27686_5_gram153_run32Rows.map Grid.ofRows
private theorem box27686_5_gram153_run32_eq : (box27686_5_gram153_run0.bind (run row27686Orientation.signs 32 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a3)) = box27686_5_gram153_run32 := by decide +kernel

private def box27686_5_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram153_run32.bind (run row27686Orientation.signs 7 0xb397b375b7a3b793b783ba73b3a9))).map Grid.toRows)
private def box27686_5_gram153_run64 : Option (Grid 12) := box27686_5_gram153_run64Rows.map Grid.ofRows
private theorem box27686_5_gram153_run64_eq : (box27686_5_gram153_run32.bind (run row27686Orientation.signs 7 0xb397b375b7a3b793b783ba73b3a9)) = box27686_5_gram153_run64 := by decide +kernel

private theorem box27686_5_gram153_run : box27686_5_gram152_left.bind (run row27686Orientation.signs 71 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a375a38793b7839873a3515031984097409073807384715371403184a7437587a375a387938493a3519870a9409740a0738073a471547153714371974175317031) = box27686_5_gram153_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a375a38793b7839873a3515031984097409073807384715371403184a7437587a375a387938493a3519870a9409740a0738073a471547153714371974175317031 box27686_5_gram153_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a3 box27686_5_gram153_run32_eq (box27686_5_gram153_run64_eq))

def box27686_5_gram153 : Tree 12 := .close 71 0xb397b375b7a3b793b783ba73b3a9a9b8b7a8b375ba81b7819740b7a8b398b198b193a9739873ba81b375705487a375a38793b193b5739173a351b375b783b573547153719740b7a8b398705487a375a38793b7839873a3515031984097409073807384715371403184a7437587a375a387938493a3519870a9409740a0738073a471547153714371974175317031
private theorem box27686_5_gram153_checked : box27686_5_gram153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram152_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram153_run (by decide +kernel)

private def box27686_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram152_right.bind (run row27686Orientation.signs 11 0x87938493809198719173974091404031437197417031))).map Grid.toRows)
private def box27686_5_gram154_run0 : Option (Grid 12) := box27686_5_gram154_run0Rows.map Grid.ofRows
private theorem box27686_5_gram154_run0_eq : (box27686_5_gram152_right.bind (run row27686Orientation.signs 11 0x87938493809198719173974091404031437197417031)) = box27686_5_gram154_run0 := by decide +kernel

private theorem box27686_5_gram154_run : box27686_5_gram152_right.bind (run row27686Orientation.signs 11 0x87938493809198719173974091404031437197417031) = box27686_5_gram154_run0 :=
  box27686_5_gram154_run0_eq

private def box27686_5_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram154_run0 0 0 1 10 (181320498889141) false).map Grid.toRows)
private def box27686_5_gram154_left : Option (Grid 12) := box27686_5_gram154_leftRows.map Grid.ofRows
private theorem box27686_5_gram154_left_eq : splitChild? row27686Orientation.signs box27686_5_gram154_run0 0 0 1 10 (181320498889141) false = box27686_5_gram154_left := by decide +kernel

private def box27686_5_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram154_run0 0 0 1 10 (181320498889141) true).map Grid.toRows)
private def box27686_5_gram154_right : Option (Grid 12) := box27686_5_gram154_rightRows.map Grid.ofRows
private theorem box27686_5_gram154_right_eq : splitChild? row27686Orientation.signs box27686_5_gram154_run0 0 0 1 10 (181320498889141) true = box27686_5_gram154_right := by decide +kernel

private def box27686_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram154_left.bind (run row27686Orientation.signs 15 0x98408471a94084a787a380a38793a341a041984084a780a375a1a471a051))).map Grid.toRows)
private def box27686_5_gram155_run0 : Option (Grid 12) := box27686_5_gram155_run0Rows.map Grid.ofRows
private theorem box27686_5_gram155_run0_eq : (box27686_5_gram154_left.bind (run row27686Orientation.signs 15 0x98408471a94084a787a380a38793a341a041984084a780a375a1a471a051)) = box27686_5_gram155_run0 := by decide +kernel

private theorem box27686_5_gram155_run : box27686_5_gram154_left.bind (run row27686Orientation.signs 15 0x98408471a94084a787a380a38793a341a041984084a780a375a1a471a051) = box27686_5_gram155_run0 :=
  box27686_5_gram155_run0_eq

private def box27686_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram155_run0 0 0 3 7 (-634304358320) false).map Grid.toRows)
private def box27686_5_gram155_left : Option (Grid 12) := box27686_5_gram155_leftRows.map Grid.ofRows
private theorem box27686_5_gram155_left_eq : splitChild? row27686Orientation.signs box27686_5_gram155_run0 0 0 3 7 (-634304358320) false = box27686_5_gram155_left := by decide +kernel

private def box27686_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram155_run0 0 0 3 7 (-634304358320) true).map Grid.toRows)
private def box27686_5_gram155_right : Option (Grid 12) := box27686_5_gram155_rightRows.map Grid.ofRows
private theorem box27686_5_gram155_right_eq : splitChild? row27686Orientation.signs box27686_5_gram155_run0 0 0 3 7 (-634304358320) true = box27686_5_gram155_right := by decide +kernel

private def box27686_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b1988793a97398739173ba819740b198b193b3989873527391739073a34140313270974087a343717031))).map Grid.toRows)
private def box27686_5_gram156_run0 : Option (Grid 12) := box27686_5_gram156_run0Rows.map Grid.ofRows
private theorem box27686_5_gram156_run0_eq : (box27686_5_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b1988793a97398739173ba819740b198b193b3989873527391739073a34140313270974087a343717031)) = box27686_5_gram156_run0 := by decide +kernel

private theorem box27686_5_gram156_run : box27686_5_gram155_left.bind (run row27686Orientation.signs 29 0x52b6b265b573b273b781b3a9a9b8b7a8b1988793a97398739173ba819740b198b193b3989873527391739073a34140313270974087a343717031) = box27686_5_gram156_run0 :=
  box27686_5_gram156_run0_eq

def box27686_5_gram156 : Tree 12 := .close 29 0x52b6b265b573b273b781b3a9a9b8b7a8b1988793a97398739173ba819740b198b193b3989873527391739073a34140313270974087a343717031
private theorem box27686_5_gram156_checked : box27686_5_gram156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram155_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram156_run (by decide +kernel)

private def box27686_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram155_right.bind (run row27686Orientation.signs 7 0xb783b39887939873974087a37031))).map Grid.toRows)
private def box27686_5_gram157_run0 : Option (Grid 12) := box27686_5_gram157_run0Rows.map Grid.ofRows
private theorem box27686_5_gram157_run0_eq : (box27686_5_gram155_right.bind (run row27686Orientation.signs 7 0xb783b39887939873974087a37031)) = box27686_5_gram157_run0 := by decide +kernel

private theorem box27686_5_gram157_run : box27686_5_gram155_right.bind (run row27686Orientation.signs 7 0xb783b39887939873974087a37031) = box27686_5_gram157_run0 :=
  box27686_5_gram157_run0_eq

private def box27686_5_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram157_run0 0 0 1 7 (-122381268963716) false).map Grid.toRows)
private def box27686_5_gram157_left : Option (Grid 12) := box27686_5_gram157_leftRows.map Grid.ofRows
private theorem box27686_5_gram157_left_eq : splitChild? row27686Orientation.signs box27686_5_gram157_run0 0 0 1 7 (-122381268963716) false = box27686_5_gram157_left := by decide +kernel

private def box27686_5_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram157_run0 0 0 1 7 (-122381268963716) true).map Grid.toRows)
private def box27686_5_gram157_right : Option (Grid 12) := box27686_5_gram157_rightRows.map Grid.ofRows
private theorem box27686_5_gram157_right_eq : splitChild? row27686Orientation.signs box27686_5_gram157_run0 0 0 1 7 (-122381268963716) true = box27686_5_gram157_right := by decide +kernel

private def box27686_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram157_left.bind (run row27686Orientation.signs 18 0x85b995b885a775a387939873b57395738573a3519740b7a887a375a3a371537175317031))).map Grid.toRows)
private def box27686_5_gram158_run0 : Option (Grid 12) := box27686_5_gram158_run0Rows.map Grid.ofRows
private theorem box27686_5_gram158_run0_eq : (box27686_5_gram157_left.bind (run row27686Orientation.signs 18 0x85b995b885a775a387939873b57395738573a3519740b7a887a375a3a371537175317031)) = box27686_5_gram158_run0 := by decide +kernel

private theorem box27686_5_gram158_run : box27686_5_gram157_left.bind (run row27686Orientation.signs 18 0x85b995b885a775a387939873b57395738573a3519740b7a887a375a3a371537175317031) = box27686_5_gram158_run0 :=
  box27686_5_gram158_run0_eq

def box27686_5_gram158 : Tree 12 := .close 18 0x85b995b885a775a387939873b57395738573a3519740b7a887a375a3a371537175317031
private theorem box27686_5_gram158_checked : box27686_5_gram158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram157_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram158_run (by decide +kernel)

private def box27686_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram157_right.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b3989873a273527332709740b7a887a375a3a3717031))).map Grid.toRows)
private def box27686_5_gram159_run0 : Option (Grid 12) := box27686_5_gram159_run0Rows.map Grid.ofRows
private theorem box27686_5_gram159_run0_eq : (box27686_5_gram157_right.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b3989873a273527332709740b7a887a375a3a3717031)) = box27686_5_gram159_run0 := by decide +kernel

private theorem box27686_5_gram159_run : box27686_5_gram157_right.bind (run row27686Orientation.signs 14 0x52b6b2a3b573b3989873a273527332709740b7a887a375a3a3717031) = box27686_5_gram159_run0 :=
  box27686_5_gram159_run0_eq

def box27686_5_gram159 : Tree 12 := .close 14 0x52b6b2a3b573b3989873a273527332709740b7a887a375a3a3717031
private theorem box27686_5_gram159_checked : box27686_5_gram159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram157_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram159_run (by decide +kernel)

def box27686_5_gram157 : Tree 12 := .split 7 0xb783b39887939873974087a37031 1 7 (-122381268963716) box27686_5_gram158 box27686_5_gram159
private theorem box27686_5_gram157_checked : box27686_5_gram157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram155_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram157_run box27686_5_gram157_left_eq box27686_5_gram157_right_eq box27686_5_gram158_checked box27686_5_gram159_checked

def box27686_5_gram155 : Tree 12 := .split 15 0x98408471a94084a787a380a38793a341a041984084a780a375a1a471a051 3 7 (-634304358320) box27686_5_gram156 box27686_5_gram157
private theorem box27686_5_gram155_checked : box27686_5_gram155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram154_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram155_run box27686_5_gram155_left_eq box27686_5_gram155_right_eq box27686_5_gram156_checked box27686_5_gram157_checked

private def box27686_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram154_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_5_gram160_run0 : Option (Grid 12) := box27686_5_gram160_run0Rows.map Grid.ofRows
private theorem box27686_5_gram160_run0_eq : (box27686_5_gram154_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_5_gram160_run0 := by decide +kernel

private theorem box27686_5_gram160_run : box27686_5_gram154_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_5_gram160_run0 :=
  box27686_5_gram160_run0_eq

def box27686_5_gram160 : Tree 12 := .close 1 0xa031
private theorem box27686_5_gram160_checked : box27686_5_gram160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram154_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram160_run (by decide +kernel)

def box27686_5_gram154 : Tree 12 := .split 11 0x87938493809198719173974091404031437197417031 1 10 (181320498889141) box27686_5_gram155 box27686_5_gram160
private theorem box27686_5_gram154_checked : box27686_5_gram154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram152_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram154_run box27686_5_gram154_left_eq box27686_5_gram154_right_eq box27686_5_gram155_checked box27686_5_gram160_checked

def box27686_5_gram152 : Tree 12 := .split 8 0xa953954095415073547187a375a37031 1 7 (-134169114948801) box27686_5_gram153 box27686_5_gram154
private theorem box27686_5_gram152_checked : box27686_5_gram152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram142_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram152_run box27686_5_gram152_left_eq box27686_5_gram152_right_eq box27686_5_gram153_checked box27686_5_gram154_checked

def box27686_5_gram142 : Tree 12 := .split 5 0x437575a354a1a451a351 3 7 (-12724333488769) box27686_5_gram143 box27686_5_gram152
theorem box27686_5_gram142_checked : box27686_5_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram112_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram142_run box27686_5_gram142_left_eq box27686_5_gram142_right_eq box27686_5_gram143_checked box27686_5_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

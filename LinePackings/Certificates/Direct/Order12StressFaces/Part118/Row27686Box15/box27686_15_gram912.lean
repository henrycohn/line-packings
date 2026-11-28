module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_15_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram911_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941))).map Grid.toRows)
private def box27686_15_gram912_run0 : Option (Grid 12) := box27686_15_gram912_run0Rows.map Grid.ofRows
private theorem box27686_15_gram912_run0_eq : (box27686_15_gram911_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941)) = box27686_15_gram912_run0 := by decide +kernel

private theorem box27686_15_gram912_run : box27686_15_gram911_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941) = box27686_15_gram912_run0 :=
  box27686_15_gram912_run0_eq

private def box27686_15_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram912_run0 0 0 3 7 (27468391284405) false).map Grid.toRows)
private def box27686_15_gram912_left : Option (Grid 12) := box27686_15_gram912_leftRows.map Grid.ofRows
private theorem box27686_15_gram912_left_eq : splitChild? row27686Orientation.signs box27686_15_gram912_run0 0 0 3 7 (27468391284405) false = box27686_15_gram912_left := by decide +kernel

private def box27686_15_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram912_run0 0 0 3 7 (27468391284405) true).map Grid.toRows)
private def box27686_15_gram912_right : Option (Grid 12) := box27686_15_gram912_rightRows.map Grid.ofRows
private theorem box27686_15_gram912_right_eq : splitChild? row27686Orientation.signs box27686_15_gram912_run0 0 0 3 7 (27468391284405) true = box27686_15_gram912_right := by decide +kernel

private theorem box27686_15_gram913_run : box27686_15_gram912_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram912_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram912_left

private def box27686_15_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram912_left 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram913_left : Option (Grid 12) := box27686_15_gram913_leftRows.map Grid.ofRows
private theorem box27686_15_gram913_left_eq : splitChild? row27686Orientation.signs box27686_15_gram912_left 0 0 1 7 (-79518198899638) false = box27686_15_gram913_left := by decide +kernel

private def box27686_15_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram912_left 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram913_right : Option (Grid 12) := box27686_15_gram913_rightRows.map Grid.ofRows
private theorem box27686_15_gram913_right_eq : splitChild? row27686Orientation.signs box27686_15_gram912_left 0 0 1 7 (-79518198899638) true = box27686_15_gram913_right := by decide +kernel

private def box27686_15_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram913_left.bind (run row27686Orientation.signs 26 0xb7838741817384718741b398b7948493978398739871a940974087a3a0735371a341973140313270914375a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram914_run0 : Option (Grid 12) := box27686_15_gram914_run0Rows.map Grid.ofRows
private theorem box27686_15_gram914_run0_eq : (box27686_15_gram913_left.bind (run row27686Orientation.signs 26 0xb7838741817384718741b398b7948493978398739871a940974087a3a0735371a341973140313270914375a1a471a37143717031)) = box27686_15_gram914_run0 := by decide +kernel

private theorem box27686_15_gram914_run : box27686_15_gram913_left.bind (run row27686Orientation.signs 26 0xb7838741817384718741b398b7948493978398739871a940974087a3a0735371a341973140313270914375a1a471a37143717031) = box27686_15_gram914_run0 :=
  box27686_15_gram914_run0_eq

private def box27686_15_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram914_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram914_left : Option (Grid 12) := box27686_15_gram914_leftRows.map Grid.ofRows
private theorem box27686_15_gram914_left_eq : splitChild? row27686Orientation.signs box27686_15_gram914_run0 0 0 1 10 (125781897624851) false = box27686_15_gram914_left := by decide +kernel

private def box27686_15_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram914_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram914_right : Option (Grid 12) := box27686_15_gram914_rightRows.map Grid.ofRows
private theorem box27686_15_gram914_right_eq : splitChild? row27686Orientation.signs box27686_15_gram914_run0 0 0 1 10 (125781897624851) true = box27686_15_gram914_right := by decide +kernel

private def box27686_15_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram914_left.bind (run row27686Orientation.signs 9 0x80a4a094a983807387a184a1a471a371a341))).map Grid.toRows)
private def box27686_15_gram915_run0 : Option (Grid 12) := box27686_15_gram915_run0Rows.map Grid.ofRows
private theorem box27686_15_gram915_run0_eq : (box27686_15_gram914_left.bind (run row27686Orientation.signs 9 0x80a4a094a983807387a184a1a471a371a341)) = box27686_15_gram915_run0 := by decide +kernel

private theorem box27686_15_gram915_run : box27686_15_gram914_left.bind (run row27686Orientation.signs 9 0x80a4a094a983807387a184a1a471a371a341) = box27686_15_gram915_run0 :=
  box27686_15_gram915_run0_eq

def box27686_15_gram915 : Tree 12 := .close 9 0x80a4a094a983807387a184a1a471a371a341
private theorem box27686_15_gram915_checked : box27686_15_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram914_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram915_run (by decide +kernel)

private def box27686_15_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram914_right.bind (run row27686Orientation.signs 32 0xb253b562b352b532b39852b6b26598a3b2a3b573a2735273b7925371a34192a0a490a940b398b26598a397a392a390a3a983b573a2735273a07375a1a471a341))).map Grid.toRows)
private def box27686_15_gram916_run0 : Option (Grid 12) := box27686_15_gram916_run0Rows.map Grid.ofRows
private theorem box27686_15_gram916_run0_eq : (box27686_15_gram914_right.bind (run row27686Orientation.signs 32 0xb253b562b352b532b39852b6b26598a3b2a3b573a2735273b7925371a34192a0a490a940b398b26598a397a392a390a3a983b573a2735273a07375a1a471a341)) = box27686_15_gram916_run0 := by decide +kernel

private theorem box27686_15_gram916_run : box27686_15_gram914_right.bind (run row27686Orientation.signs 32 0xb253b562b352b532b39852b6b26598a3b2a3b573a2735273b7925371a34192a0a490a940b398b26598a397a392a390a3a983b573a2735273a07375a1a471a341) = box27686_15_gram916_run0 :=
  box27686_15_gram916_run0_eq

def box27686_15_gram916 : Tree 12 := .close 32 0xb253b562b352b532b39852b6b26598a3b2a3b573a2735273b7925371a34192a0a490a940b398b26598a397a392a390a3a983b573a2735273a07375a1a471a341
private theorem box27686_15_gram916_checked : box27686_15_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram914_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram916_run (by decide +kernel)

def box27686_15_gram914 : Tree 12 := .split 26 0xb7838741817384718741b398b7948493978398739871a940974087a3a0735371a341973140313270914375a1a471a37143717031 1 10 (125781897624851) box27686_15_gram915 box27686_15_gram916
private theorem box27686_15_gram914_checked : box27686_15_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram913_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram914_run box27686_15_gram914_left_eq box27686_15_gram914_right_eq box27686_15_gram915_checked box27686_15_gram916_checked

private def box27686_15_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram913_right.bind (run row27686Orientation.signs 23 0x84939840849384738073a940981087a32173a0738073a34150314031327087a39143a471a3716371537143717031))).map Grid.toRows)
private def box27686_15_gram917_run0 : Option (Grid 12) := box27686_15_gram917_run0Rows.map Grid.ofRows
private theorem box27686_15_gram917_run0_eq : (box27686_15_gram913_right.bind (run row27686Orientation.signs 23 0x84939840849384738073a940981087a32173a0738073a34150314031327087a39143a471a3716371537143717031)) = box27686_15_gram917_run0 := by decide +kernel

private theorem box27686_15_gram917_run : box27686_15_gram913_right.bind (run row27686Orientation.signs 23 0x84939840849384738073a940981087a32173a0738073a34150314031327087a39143a471a3716371537143717031) = box27686_15_gram917_run0 :=
  box27686_15_gram917_run0_eq

private def box27686_15_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram917_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram917_left : Option (Grid 12) := box27686_15_gram917_leftRows.map Grid.ofRows
private theorem box27686_15_gram917_left_eq : splitChild? row27686Orientation.signs box27686_15_gram917_run0 0 0 1 10 (125781897624851) false = box27686_15_gram917_left := by decide +kernel

private def box27686_15_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram917_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram917_right : Option (Grid 12) := box27686_15_gram917_rightRows.map Grid.ofRows
private theorem box27686_15_gram917_right_eq : splitChild? row27686Orientation.signs box27686_15_gram917_run0 0 0 1 10 (125781897624851) true = box27686_15_gram917_right := by decide +kernel

private def box27686_15_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram917_left.bind (run row27686Orientation.signs 32 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173a073a65398436352857184715471537170518741a341a9409840321084a787a390a3a983b783527381732173a0735073637287a175a1a471a3718741a3413210))).map Grid.toRows)
private def box27686_15_gram918_run0 : Option (Grid 12) := box27686_15_gram918_run0Rows.map Grid.ofRows
private theorem box27686_15_gram918_run0_eq : (box27686_15_gram917_left.bind (run row27686Orientation.signs 32 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173a073a65398436352857184715471537170518741a341a9409840321084a787a390a3a983b783527381732173a0735073637287a175a1a471a3718741a3413210)) = box27686_15_gram918_run0 := by decide +kernel

private def box27686_15_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram918_run0.bind (run row27686Orientation.signs 32 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173))).map Grid.toRows)
private def box27686_15_gram918_run32 : Option (Grid 12) := box27686_15_gram918_run32Rows.map Grid.ofRows
private theorem box27686_15_gram918_run32_eq : (box27686_15_gram918_run0.bind (run row27686Orientation.signs 32 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173)) = box27686_15_gram918_run32 := by decide +kernel

private def box27686_15_gram918_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram918_run32.bind (run row27686Orientation.signs 4 0x52b6529696a5a685))).map Grid.toRows)
private def box27686_15_gram918_run64 : Option (Grid 12) := box27686_15_gram918_run64Rows.map Grid.ofRows
private theorem box27686_15_gram918_run64_eq : (box27686_15_gram918_run32.bind (run row27686Orientation.signs 4 0x52b6529696a5a685)) = box27686_15_gram918_run64 := by decide +kernel

private theorem box27686_15_gram918_run : box27686_15_gram917_left.bind (run row27686Orientation.signs 68 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173a073a65398436352857184715471537170518741a341a9409840321084a787a390a3a983b783527381732173a0735073637287a175a1a471a3718741a3413210) = box27686_15_gram918_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173a073a65398436352857184715471537170518741a341a9409840321084a787a390a3a983b783527381732173a0735073637287a175a1a471a3718741a3413210 box27686_15_gram918_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173 box27686_15_gram918_run32_eq (box27686_15_gram918_run64_eq))

def box27686_15_gram918 : Tree 12 := .close 68 0x52b6529696a5a685957496a3b2a392a3a6939783b5738573a273635287a196a185718741a341a4903270a94063b996b895b8b39886a561a5b79498a390a38493a983857352738173a073a65398436352857184715471537170518741a341a9409840321084a787a390a3a983b783527381732173a0735073637287a175a1a471a3718741a3413210
private theorem box27686_15_gram918_checked : box27686_15_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram918_run (by decide +kernel)

private def box27686_15_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram917_right.bind (run row27686Orientation.signs 32 0xa965a693956263529671a940954096b861a590a352737692a05197415031a6218621a94098409140321061a592a382a390a38493a983a273827381732173a07380735073a6536352847154715371a0518741a341a9409840321084a7a67597a387a390a3a983527381732173a0735073637287a175a1a471a3413210))).map Grid.toRows)
private def box27686_15_gram919_run0 : Option (Grid 12) := box27686_15_gram919_run0Rows.map Grid.ofRows
private theorem box27686_15_gram919_run0_eq : (box27686_15_gram917_right.bind (run row27686Orientation.signs 32 0xa965a693956263529671a940954096b861a590a352737692a05197415031a6218621a94098409140321061a592a382a390a38493a983a273827381732173a07380735073a6536352847154715371a0518741a341a9409840321084a7a67597a387a390a3a983527381732173a0735073637287a175a1a471a3413210)) = box27686_15_gram919_run0 := by decide +kernel

private def box27686_15_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram919_run0.bind (run row27686Orientation.signs 30 0xa965a693956263529671a940954096b861a590a352737692a05197415031a6218621a94098409140321061a592a382a390a38493a983a27382738173))).map Grid.toRows)
private def box27686_15_gram919_run32 : Option (Grid 12) := box27686_15_gram919_run32Rows.map Grid.ofRows
private theorem box27686_15_gram919_run32_eq : (box27686_15_gram919_run0.bind (run row27686Orientation.signs 30 0xa965a693956263529671a940954096b861a590a352737692a05197415031a6218621a94098409140321061a592a382a390a38493a983a27382738173)) = box27686_15_gram919_run32 := by decide +kernel

private theorem box27686_15_gram919_run : box27686_15_gram917_right.bind (run row27686Orientation.signs 62 0xa965a693956263529671a940954096b861a590a352737692a05197415031a6218621a94098409140321061a592a382a390a38493a983a273827381732173a07380735073a6536352847154715371a0518741a341a9409840321084a7a67597a387a390a3a983527381732173a0735073637287a175a1a471a3413210) = box27686_15_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa965a693956263529671a940954096b861a590a352737692a05197415031a6218621a94098409140321061a592a382a390a38493a983a273827381732173a07380735073a6536352847154715371a0518741a341a9409840321084a7a67597a387a390a3a983527381732173a0735073637287a175a1a471a3413210 box27686_15_gram919_run0_eq (box27686_15_gram919_run32_eq)

def box27686_15_gram919 : Tree 12 := .close 62 0xa965a693956263529671a940954096b861a590a352737692a05197415031a6218621a94098409140321061a592a382a390a38493a983a273827381732173a07380735073a6536352847154715371a0518741a341a9409840321084a7a67597a387a390a3a983527381732173a0735073637287a175a1a471a3413210
private theorem box27686_15_gram919_checked : box27686_15_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram917_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram919_run (by decide +kernel)

def box27686_15_gram917 : Tree 12 := .split 23 0x84939840849384738073a940981087a32173a0738073a34150314031327087a39143a471a3716371537143717031 1 10 (125781897624851) box27686_15_gram918 box27686_15_gram919
private theorem box27686_15_gram917_checked : box27686_15_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram913_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram917_run box27686_15_gram917_left_eq box27686_15_gram917_right_eq box27686_15_gram918_checked box27686_15_gram919_checked

def box27686_15_gram913 : Tree 12 := .split 0 0x0 1 7 (-79518198899638) box27686_15_gram914 box27686_15_gram917
private theorem box27686_15_gram913_checked : box27686_15_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram912_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram913_run box27686_15_gram913_left_eq box27686_15_gram913_right_eq box27686_15_gram914_checked box27686_15_gram917_checked

private def box27686_15_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram912_right.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_15_gram920_run0 : Option (Grid 12) := box27686_15_gram920_run0Rows.map Grid.ofRows
private theorem box27686_15_gram920_run0_eq : (box27686_15_gram912_right.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_15_gram920_run0 := by decide +kernel

private theorem box27686_15_gram920_run : box27686_15_gram912_right.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_15_gram920_run0 :=
  box27686_15_gram920_run0_eq

private def box27686_15_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram920_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram920_left : Option (Grid 12) := box27686_15_gram920_leftRows.map Grid.ofRows
private theorem box27686_15_gram920_left_eq : splitChild? row27686Orientation.signs box27686_15_gram920_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram920_left := by decide +kernel

private def box27686_15_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram920_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram920_right : Option (Grid 12) := box27686_15_gram920_rightRows.map Grid.ofRows
private theorem box27686_15_gram920_right_eq : splitChild? row27686Orientation.signs box27686_15_gram920_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram920_right := by decide +kernel

private def box27686_15_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram920_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a98397839873a07390738471a341a4909740914084a797a387a38793a9835273a07398715371a34140313270a940974087a3a073914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_15_gram921_run0 : Option (Grid 12) := box27686_15_gram921_run0Rows.map Grid.ofRows
private theorem box27686_15_gram921_run0_eq : (box27686_15_gram920_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a98397839873a07390738471a341a4909740914084a797a387a38793a9835273a07398715371a34140313270a940974087a3a073914375a1a471a371437197417031)) = box27686_15_gram921_run0 := by decide +kernel

private def box27686_15_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram921_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a983))).map Grid.toRows)
private def box27686_15_gram921_run32 : Option (Grid 12) := box27686_15_gram921_run32Rows.map Grid.ofRows
private theorem box27686_15_gram921_run32_eq : (box27686_15_gram921_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a983)) = box27686_15_gram921_run32 := by decide +kernel

private def box27686_15_gram921_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram921_run32.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173))).map Grid.toRows)
private def box27686_15_gram921_run64 : Option (Grid 12) := box27686_15_gram921_run64Rows.map Grid.ofRows
private theorem box27686_15_gram921_run64_eq : (box27686_15_gram921_run32.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173)) = box27686_15_gram921_run64 := by decide +kernel

private def box27686_15_gram921_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram921_run64.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3))).map Grid.toRows)
private def box27686_15_gram921_run96 : Option (Grid 12) := box27686_15_gram921_run96Rows.map Grid.ofRows
private theorem box27686_15_gram921_run96_eq : (box27686_15_gram921_run64.bind (run row27686Orientation.signs 27 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3)) = box27686_15_gram921_run96 := by decide +kernel

private theorem box27686_15_gram921_run : box27686_15_gram920_left.bind (run row27686Orientation.signs 123 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a98397839873a07390738471a341a4909740914084a797a387a38793a9835273a07398715371a34140313270a940974087a3a073914375a1a471a371437197417031) = box27686_15_gram921_run96 :=
  run_from_eq row27686Orientation.signs 32 91 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a98397839873a07390738471a341a4909740914084a797a387a38793a9835273a07398715371a34140313270a940974087a3a073914375a1a471a371437197417031 box27686_15_gram921_run0_eq (run_from_eq row27686Orientation.signs 32 59 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a983 box27686_15_gram921_run32_eq (run_from_eq row27686Orientation.signs 32 27 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173 box27686_15_gram921_run64_eq (box27686_15_gram921_run96_eq)))

def box27686_15_gram921 : Tree 12 := .close 123 0xb265b573b273b753b562b352b7327532b7a8b2a8b39852b6b26598a3b573b2738273b792ba32874192a0a9409740b7a852b6b265b2a3b5738173b792ba32b39852b6b26598a3b2a39783b573ba32b7818741903192a0a940b398b19852b6b265917498a387a3b2a392a3a9839783b573a27391738173a0739073ba81b7818741a341a490a9409740b398b198b794917498a387a3b193a98397838173a07390738741a341a490a9409740b398917487a384938193a98397839873a07390738471a341a4909740914084a797a387a38793a9835273a07398715371a34140313270a940974087a3a073914375a1a471a371437197417031
private theorem box27686_15_gram921_checked : box27686_15_gram921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram920_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram921_run (by decide +kernel)

private def box27686_15_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram920_right.bind (run row27686Orientation.signs 31 0x817387418173847187418173874184938471981084a7879380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031))).map Grid.toRows)
private def box27686_15_gram922_run0 : Option (Grid 12) := box27686_15_gram922_run0Rows.map Grid.ofRows
private theorem box27686_15_gram922_run0_eq : (box27686_15_gram920_right.bind (run row27686Orientation.signs 31 0x817387418173847187418173874184938471981084a7879380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031)) = box27686_15_gram922_run0 := by decide +kernel

private theorem box27686_15_gram922_run : box27686_15_gram920_right.bind (run row27686Orientation.signs 31 0x817387418173847187418173874184938471981084a7879380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031) = box27686_15_gram922_run0 :=
  box27686_15_gram922_run0_eq

private def box27686_15_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram922_run0 0 0 1 10 (125781897624851) false).map Grid.toRows)
private def box27686_15_gram922_left : Option (Grid 12) := box27686_15_gram922_leftRows.map Grid.ofRows
private theorem box27686_15_gram922_left_eq : splitChild? row27686Orientation.signs box27686_15_gram922_run0 0 0 1 10 (125781897624851) false = box27686_15_gram922_left := by decide +kernel

private def box27686_15_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram922_run0 0 0 1 10 (125781897624851) true).map Grid.toRows)
private def box27686_15_gram922_right : Option (Grid 12) := box27686_15_gram922_rightRows.map Grid.ofRows
private theorem box27686_15_gram922_right_eq : splitChild? row27686Orientation.signs box27686_15_gram922_run0 0 0 1 10 (125781897624851) true = box27686_15_gram922_right := by decide +kernel

private def box27686_15_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram922_left.bind (run row27686Orientation.signs 32 0x76b3b763b753b79263527632327063b996b8b39886a5b265b794709498a3b2a390a39783b57385735273a65376929672635287a1a091857153718741a341973192a0a490a940b398917498a392a390a3a983b78397839873a27352738173a07387a175a1a471a371a341))).map Grid.toRows)
private def box27686_15_gram923_run0 : Option (Grid 12) := box27686_15_gram923_run0Rows.map Grid.ofRows
private theorem box27686_15_gram923_run0_eq : (box27686_15_gram922_left.bind (run row27686Orientation.signs 32 0x76b3b763b753b79263527632327063b996b8b39886a5b265b794709498a3b2a390a39783b57385735273a65376929672635287a1a091857153718741a341973192a0a490a940b398917498a392a390a3a983b78397839873a27352738173a07387a175a1a471a371a341)) = box27686_15_gram923_run0 := by decide +kernel

private def box27686_15_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram923_run0.bind (run row27686Orientation.signs 21 0x76b3b763b753b79263527632327063b996b8b39886a5b265b794709498a3b2a390a39783b57385735273))).map Grid.toRows)
private def box27686_15_gram923_run32 : Option (Grid 12) := box27686_15_gram923_run32Rows.map Grid.ofRows
private theorem box27686_15_gram923_run32_eq : (box27686_15_gram923_run0.bind (run row27686Orientation.signs 21 0x76b3b763b753b79263527632327063b996b8b39886a5b265b794709498a3b2a390a39783b57385735273)) = box27686_15_gram923_run32 := by decide +kernel

private theorem box27686_15_gram923_run : box27686_15_gram922_left.bind (run row27686Orientation.signs 53 0x76b3b763b753b79263527632327063b996b8b39886a5b265b794709498a3b2a390a39783b57385735273a65376929672635287a1a091857153718741a341973192a0a490a940b398917498a392a390a3a983b78397839873a27352738173a07387a175a1a471a371a341) = box27686_15_gram923_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x76b3b763b753b79263527632327063b996b8b39886a5b265b794709498a3b2a390a39783b57385735273a65376929672635287a1a091857153718741a341973192a0a490a940b398917498a392a390a3a983b78397839873a27352738173a07387a175a1a471a371a341 box27686_15_gram923_run0_eq (box27686_15_gram923_run32_eq)

def box27686_15_gram923 : Tree 12 := .close 53 0x76b3b763b753b79263527632327063b996b8b39886a5b265b794709498a3b2a390a39783b57385735273a65376929672635287a1a091857153718741a341973192a0a490a940b398917498a392a390a3a983b78397839873a27352738173a07387a175a1a471a371a341
private theorem box27686_15_gram923_checked : box27686_15_gram923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram922_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram923_run (by decide +kernel)

private def box27686_15_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram922_right.bind (run row27686Orientation.signs 31 0x97627691967196b861a5917498a37692a621862192a0a940984061a592a390a3a9839783a27382738173a0738073a6536352537187a3527375a1a471a341))).map Grid.toRows)
private def box27686_15_gram924_run0 : Option (Grid 12) := box27686_15_gram924_run0Rows.map Grid.ofRows
private theorem box27686_15_gram924_run0_eq : (box27686_15_gram922_right.bind (run row27686Orientation.signs 31 0x97627691967196b861a5917498a37692a621862192a0a940984061a592a390a3a9839783a27382738173a0738073a6536352537187a3527375a1a471a341)) = box27686_15_gram924_run0 := by decide +kernel

private theorem box27686_15_gram924_run : box27686_15_gram922_right.bind (run row27686Orientation.signs 31 0x97627691967196b861a5917498a37692a621862192a0a940984061a592a390a3a9839783a27382738173a0738073a6536352537187a3527375a1a471a341) = box27686_15_gram924_run0 :=
  box27686_15_gram924_run0_eq

def box27686_15_gram924 : Tree 12 := .close 31 0x97627691967196b861a5917498a37692a621862192a0a940984061a592a390a3a9839783a27382738173a0738073a6536352537187a3527375a1a471a341
private theorem box27686_15_gram924_checked : box27686_15_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram922_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram924_run (by decide +kernel)

def box27686_15_gram922 : Tree 12 := .split 31 0x817387418173847187418173874184938471981084a7879380739871a9409740914087a32173a0736372a3419731403132709143a471a371537143717031 1 10 (125781897624851) box27686_15_gram923 box27686_15_gram924
private theorem box27686_15_gram922_checked : box27686_15_gram922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram920_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram922_run box27686_15_gram922_left_eq box27686_15_gram922_right_eq box27686_15_gram923_checked box27686_15_gram924_checked

def box27686_15_gram920 : Tree 12 := .split 4 0x9140403191434371 1 7 (-79518198899638) box27686_15_gram921 box27686_15_gram922
private theorem box27686_15_gram920_checked : box27686_15_gram920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram912_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram920_run box27686_15_gram920_left_eq box27686_15_gram920_right_eq box27686_15_gram921_checked box27686_15_gram922_checked

def box27686_15_gram912 : Tree 12 := .split 4 0xa34175a1a471a941 3 7 (27468391284405) box27686_15_gram913 box27686_15_gram920
theorem box27686_15_gram912_checked : box27686_15_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram911_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram912_run box27686_15_gram912_left_eq box27686_15_gram912_right_eq box27686_15_gram913_checked box27686_15_gram920_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

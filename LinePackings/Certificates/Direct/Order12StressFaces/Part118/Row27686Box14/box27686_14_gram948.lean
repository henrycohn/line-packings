module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram947_left.bind (run row27686Orientation.signs 13 0x98a3a9409230a0519541a3413270507375a1a471547143717031))).map Grid.toRows)
private def box27686_14_gram948_run0 : Option (Grid 12) := box27686_14_gram948_run0Rows.map Grid.ofRows
private theorem box27686_14_gram948_run0_eq : (box27686_14_gram947_left.bind (run row27686Orientation.signs 13 0x98a3a9409230a0519541a3413270507375a1a471547143717031)) = box27686_14_gram948_run0 := by decide +kernel

private theorem box27686_14_gram948_run : box27686_14_gram947_left.bind (run row27686Orientation.signs 13 0x98a3a9409230a0519541a3413270507375a1a471547143717031) = box27686_14_gram948_run0 :=
  box27686_14_gram948_run0_eq

private def box27686_14_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram948_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram948_left : Option (Grid 12) := box27686_14_gram948_leftRows.map Grid.ofRows
private theorem box27686_14_gram948_left_eq : splitChild? row27686Orientation.signs box27686_14_gram948_run0 0 0 3 7 (27071641644031) false = box27686_14_gram948_left := by decide +kernel

private def box27686_14_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram948_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram948_right : Option (Grid 12) := box27686_14_gram948_rightRows.map Grid.ofRows
private theorem box27686_14_gram948_right_eq : splitChild? row27686Orientation.signs box27686_14_gram948_run0 0 0 3 7 (27071641644031) true = box27686_14_gram948_right := by decide +kernel

private def box27686_14_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram948_left.bind (run row27686Orientation.signs 3 0x97a384a787a3))).map Grid.toRows)
private def box27686_14_gram949_run0 : Option (Grid 12) := box27686_14_gram949_run0Rows.map Grid.ofRows
private theorem box27686_14_gram949_run0_eq : (box27686_14_gram948_left.bind (run row27686Orientation.signs 3 0x97a384a787a3)) = box27686_14_gram949_run0 := by decide +kernel

private theorem box27686_14_gram949_run : box27686_14_gram948_left.bind (run row27686Orientation.signs 3 0x97a384a787a3) = box27686_14_gram949_run0 :=
  box27686_14_gram949_run0_eq

private def box27686_14_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram949_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram949_left : Option (Grid 12) := box27686_14_gram949_leftRows.map Grid.ofRows
private theorem box27686_14_gram949_left_eq : splitChild? row27686Orientation.signs box27686_14_gram949_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram949_left := by decide +kernel

private def box27686_14_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram949_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram949_right : Option (Grid 12) := box27686_14_gram949_rightRows.map Grid.ofRows
private theorem box27686_14_gram949_right_eq : splitChild? row27686Orientation.signs box27686_14_gram949_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram949_right := by decide +kernel

private def box27686_14_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram949_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a852b6b265b5738273b792ba3292a0b7a8b398b375b26587939873b57352735371a0515031b7a8ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a2739073a34140313270984097408073a471847143717031))).map Grid.toRows)
private def box27686_14_gram950_run0 : Option (Grid 12) := box27686_14_gram950_run0Rows.map Grid.ofRows
private theorem box27686_14_gram950_run0_eq : (box27686_14_gram949_left.bind (run row27686Orientation.signs 32 0x52b6b573b562b7a8b2a852b6b265b5738273b792ba3292a0b7a8b398b375b26587939873b57352735371a0515031b7a8ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a2739073a34140313270984097408073a471847143717031)) = box27686_14_gram950_run0 := by decide +kernel

private def box27686_14_gram950_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram950_run0.bind (run row27686Orientation.signs 19 0x52b6b573b562b7a8b2a852b6b265b5738273b792ba3292a0b7a8b398b375b26587939873b573))).map Grid.toRows)
private def box27686_14_gram950_run32 : Option (Grid 12) := box27686_14_gram950_run32Rows.map Grid.ofRows
private theorem box27686_14_gram950_run32_eq : (box27686_14_gram950_run0.bind (run row27686Orientation.signs 19 0x52b6b573b562b7a8b2a852b6b265b5738273b792ba3292a0b7a8b398b375b26587939873b573)) = box27686_14_gram950_run32 := by decide +kernel

private theorem box27686_14_gram950_run : box27686_14_gram949_left.bind (run row27686Orientation.signs 51 0x52b6b573b562b7a8b2a852b6b265b5738273b792ba3292a0b7a8b398b375b26587939873b57352735371a0515031b7a8ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a2739073a34140313270984097408073a471847143717031) = box27686_14_gram950_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x52b6b573b562b7a8b2a852b6b265b5738273b792ba3292a0b7a8b398b375b26587939873b57352735371a0515031b7a8ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a2739073a34140313270984097408073a471847143717031 box27686_14_gram950_run0_eq (box27686_14_gram950_run32_eq)

def box27686_14_gram950 : Tree 12 := .close 51 0x52b6b573b562b7a8b2a852b6b265b5738273b792ba3292a0b7a8b398b375b26587939873b57352735371a0515031b7a8ba83b783a9739740b39875a38793987390735371974087a375a392a3a983a2739073a34140313270984097408073a471847143717031
private theorem box27686_14_gram950_checked : box27686_14_gram950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram949_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram950_run (by decide +kernel)

private def box27686_14_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram949_right.bind (run row27686Orientation.signs 14 0xb3989873974087a340313270984084938073a4718471a37143717031))).map Grid.toRows)
private def box27686_14_gram951_run0 : Option (Grid 12) := box27686_14_gram951_run0Rows.map Grid.ofRows
private theorem box27686_14_gram951_run0_eq : (box27686_14_gram949_right.bind (run row27686Orientation.signs 14 0xb3989873974087a340313270984084938073a4718471a37143717031)) = box27686_14_gram951_run0 := by decide +kernel

private theorem box27686_14_gram951_run : box27686_14_gram949_right.bind (run row27686Orientation.signs 14 0xb3989873974087a340313270984084938073a4718471a37143717031) = box27686_14_gram951_run0 :=
  box27686_14_gram951_run0_eq

private def box27686_14_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram951_run0 0 0 1 10 (171793892884059) false).map Grid.toRows)
private def box27686_14_gram951_left : Option (Grid 12) := box27686_14_gram951_leftRows.map Grid.ofRows
private theorem box27686_14_gram951_left_eq : splitChild? row27686Orientation.signs box27686_14_gram951_run0 0 0 1 10 (171793892884059) false = box27686_14_gram951_left := by decide +kernel

private def box27686_14_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram951_run0 0 0 1 10 (171793892884059) true).map Grid.toRows)
private def box27686_14_gram951_right : Option (Grid 12) := box27686_14_gram951_rightRows.map Grid.ofRows
private theorem box27686_14_gram951_right_eq : splitChild? row27686Orientation.signs box27686_14_gram951_run0 0 0 1 10 (171793892884059) true = box27686_14_gram951_right := by decide +kernel

private def box27686_14_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram951_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671976176219740914096b861a592a390a398739671a651a6218621632192a032a0a940974061a582732173914376a2a051a34150314031a62132a043a761a5a67587a375a381a390a3a2732173a653635232a0a273527363725371a34132a0a940a27375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram952_run0 : Option (Grid 12) := box27686_14_gram952_run0Rows.map Grid.ofRows
private theorem box27686_14_gram952_run0_eq : (box27686_14_gram951_left.bind (run row27686Orientation.signs 32 0x7693967376926372976276919671976176219740914096b861a592a390a398739671a651a6218621632192a032a0a940974061a582732173914376a2a051a34150314031a62132a043a761a5a67587a375a381a390a3a2732173a653635232a0a273527363725371a34132a0a940a27375a1a471a051a341)) = box27686_14_gram952_run0 := by decide +kernel

private def box27686_14_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram952_run0.bind (run row27686Orientation.signs 28 0x7693967376926372976276919671976176219740914096b861a592a390a398739671a651a6218621632192a032a0a940974061a582732173))).map Grid.toRows)
private def box27686_14_gram952_run32 : Option (Grid 12) := box27686_14_gram952_run32Rows.map Grid.ofRows
private theorem box27686_14_gram952_run32_eq : (box27686_14_gram952_run0.bind (run row27686Orientation.signs 28 0x7693967376926372976276919671976176219740914096b861a592a390a398739671a651a6218621632192a032a0a940974061a582732173)) = box27686_14_gram952_run32 := by decide +kernel

private theorem box27686_14_gram952_run : box27686_14_gram951_left.bind (run row27686Orientation.signs 60 0x7693967376926372976276919671976176219740914096b861a592a390a398739671a651a6218621632192a032a0a940974061a582732173914376a2a051a34150314031a62132a043a761a5a67587a375a381a390a3a2732173a653635232a0a273527363725371a34132a0a940a27375a1a471a051a341) = box27686_14_gram952_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x7693967376926372976276919671976176219740914096b861a592a390a398739671a651a6218621632192a032a0a940974061a582732173914376a2a051a34150314031a62132a043a761a5a67587a375a381a390a3a2732173a653635232a0a273527363725371a34132a0a940a27375a1a471a051a341 box27686_14_gram952_run0_eq (box27686_14_gram952_run32_eq)

def box27686_14_gram952 : Tree 12 := .close 60 0x7693967376926372976276919671976176219740914096b861a592a390a398739671a651a6218621632192a032a0a940974061a582732173914376a2a051a34150314031a62132a043a761a5a67587a375a381a390a3a2732173a653635232a0a273527363725371a34132a0a940a27375a1a471a051a341
private theorem box27686_14_gram952_checked : box27686_14_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram951_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram952_run (by decide +kernel)

private def box27686_14_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram951_right.bind (run row27686Orientation.signs 32 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b1939873b573a2738273914387a15371a34132a0a9409740b7a8b3a843a787a375a381a390a3ba83a983b783a973a273a07387a182a1a471a341a031))).map Grid.toRows)
private def box27686_14_gram953_run0 : Option (Grid 12) := box27686_14_gram953_run0Rows.map Grid.ofRows
private theorem box27686_14_gram953_run0_eq : (box27686_14_gram951_right.bind (run row27686Orientation.signs 32 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b1939873b573a2738273914387a15371a34132a0a9409740b7a8b3a843a787a375a381a390a3ba83a983b783a973a273a07387a182a1a471a341a031)) = box27686_14_gram953_run0 := by decide +kernel

private def box27686_14_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram953_run0.bind (run row27686Orientation.signs 8 0xb562b571b7a8b2a8b1a8b198b26552a3))).map Grid.toRows)
private def box27686_14_gram953_run32 : Option (Grid 12) := box27686_14_gram953_run32Rows.map Grid.ofRows
private theorem box27686_14_gram953_run32_eq : (box27686_14_gram953_run0.bind (run row27686Orientation.signs 8 0xb562b571b7a8b2a8b1a8b198b26552a3)) = box27686_14_gram953_run32 := by decide +kernel

private theorem box27686_14_gram953_run : box27686_14_gram951_right.bind (run row27686Orientation.signs 40 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b1939873b573a2738273914387a15371a34132a0a9409740b7a8b3a843a787a375a381a390a3ba83a983b783a973a273a07387a182a1a471a341a031) = box27686_14_gram953_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b1939873b573a2738273914387a15371a34132a0a9409740b7a8b3a843a787a375a381a390a3ba83a983b783a973a273a07387a182a1a471a341a031 box27686_14_gram953_run0_eq (box27686_14_gram953_run32_eq)

def box27686_14_gram953 : Tree 12 := .close 40 0xb562b571b7a8b2a8b1a8b198b26552a381a3ba93b1939873b573a2738273914387a15371a34132a0a9409740b7a8b3a843a787a375a381a390a3ba83a983b783a973a273a07387a182a1a471a341a031
private theorem box27686_14_gram953_checked : box27686_14_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram951_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram953_run (by decide +kernel)

def box27686_14_gram951 : Tree 12 := .split 14 0xb3989873974087a340313270984084938073a4718471a37143717031 1 10 (171793892884059) box27686_14_gram952 box27686_14_gram953
private theorem box27686_14_gram951_checked : box27686_14_gram951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram949_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram951_run box27686_14_gram951_left_eq box27686_14_gram951_right_eq box27686_14_gram952_checked box27686_14_gram953_checked

def box27686_14_gram949 : Tree 12 := .split 3 0x97a384a787a3 1 7 (-102264373771162) box27686_14_gram950 box27686_14_gram951
private theorem box27686_14_gram949_checked : box27686_14_gram949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram948_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram949_run box27686_14_gram949_left_eq box27686_14_gram949_right_eq box27686_14_gram950_checked box27686_14_gram951_checked

private def box27686_14_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram948_right.bind (run row27686Orientation.signs 12 0x403198408073847184a743a787a38493a341403143a797a3))).map Grid.toRows)
private def box27686_14_gram954_run0 : Option (Grid 12) := box27686_14_gram954_run0Rows.map Grid.ofRows
private theorem box27686_14_gram954_run0_eq : (box27686_14_gram948_right.bind (run row27686Orientation.signs 12 0x403198408073847184a743a787a38493a341403143a797a3)) = box27686_14_gram954_run0 := by decide +kernel

private theorem box27686_14_gram954_run : box27686_14_gram948_right.bind (run row27686Orientation.signs 12 0x403198408073847184a743a787a38493a341403143a797a3) = box27686_14_gram954_run0 :=
  box27686_14_gram954_run0_eq

private def box27686_14_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram954_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram954_left : Option (Grid 12) := box27686_14_gram954_leftRows.map Grid.ofRows
private theorem box27686_14_gram954_left_eq : splitChild? row27686Orientation.signs box27686_14_gram954_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram954_left := by decide +kernel

private def box27686_14_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram954_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram954_right : Option (Grid 12) := box27686_14_gram954_rightRows.map Grid.ofRows
private theorem box27686_14_gram954_right_eq : splitChild? row27686Orientation.signs box27686_14_gram954_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram954_right := by decide +kernel

private def box27686_14_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram954_left.bind (run row27686Orientation.signs 32 0xb753b3a2b562b732b2a852b6b265b2a3b573a2738273b792ba325371827192a032a0b7a8b26592a38793ba83b573a273527332a0b7a8b398ba83b7839873a27332a0a9409740b39887a375a387939873a273a07390735371a341403132a0974075a3a273a471437175317031))).map Grid.toRows)
private def box27686_14_gram955_run0 : Option (Grid 12) := box27686_14_gram955_run0Rows.map Grid.ofRows
private theorem box27686_14_gram955_run0_eq : (box27686_14_gram954_left.bind (run row27686Orientation.signs 32 0xb753b3a2b562b732b2a852b6b265b2a3b573a2738273b792ba325371827192a032a0b7a8b26592a38793ba83b573a273527332a0b7a8b398ba83b7839873a27332a0a9409740b39887a375a387939873a273a07390735371a341403132a0974075a3a273a471437175317031)) = box27686_14_gram955_run0 := by decide +kernel

private def box27686_14_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram955_run0.bind (run row27686Orientation.signs 22 0xb753b3a2b562b732b2a852b6b265b2a3b573a2738273b792ba325371827192a032a0b7a8b26592a38793ba83))).map Grid.toRows)
private def box27686_14_gram955_run32 : Option (Grid 12) := box27686_14_gram955_run32Rows.map Grid.ofRows
private theorem box27686_14_gram955_run32_eq : (box27686_14_gram955_run0.bind (run row27686Orientation.signs 22 0xb753b3a2b562b732b2a852b6b265b2a3b573a2738273b792ba325371827192a032a0b7a8b26592a38793ba83)) = box27686_14_gram955_run32 := by decide +kernel

private theorem box27686_14_gram955_run : box27686_14_gram954_left.bind (run row27686Orientation.signs 54 0xb753b3a2b562b732b2a852b6b265b2a3b573a2738273b792ba325371827192a032a0b7a8b26592a38793ba83b573a273527332a0b7a8b398ba83b7839873a27332a0a9409740b39887a375a387939873a273a07390735371a341403132a0974075a3a273a471437175317031) = box27686_14_gram955_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0xb753b3a2b562b732b2a852b6b265b2a3b573a2738273b792ba325371827192a032a0b7a8b26592a38793ba83b573a273527332a0b7a8b398ba83b7839873a27332a0a9409740b39887a375a387939873a273a07390735371a341403132a0974075a3a273a471437175317031 box27686_14_gram955_run0_eq (box27686_14_gram955_run32_eq)

def box27686_14_gram955 : Tree 12 := .close 54 0xb753b3a2b562b732b2a852b6b265b2a3b573a2738273b792ba325371827192a032a0b7a8b26592a38793ba83b573a273527332a0b7a8b398ba83b7839873a27332a0a9409740b39887a375a387939873a273a07390735371a341403132a0974075a3a273a471437175317031
private theorem box27686_14_gram955_checked : box27686_14_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram954_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram955_run (by decide +kernel)

private def box27686_14_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram954_right.bind (run row27686Orientation.signs 32 0xb398819398739740914090a3a9735273917360525371a940974090a3a973974043a787a375a35371a051a34150314031a94043a775a35273a07390735371a3414031974043a775a363725371a3414031327075a3a4716371537143717031))).map Grid.toRows)
private def box27686_14_gram956_run0 : Option (Grid 12) := box27686_14_gram956_run0Rows.map Grid.ofRows
private theorem box27686_14_gram956_run0_eq : (box27686_14_gram954_right.bind (run row27686Orientation.signs 32 0xb398819398739740914090a3a9735273917360525371a940974090a3a973974043a787a375a35371a051a34150314031a94043a775a35273a07390735371a3414031974043a775a363725371a3414031327075a3a4716371537143717031)) = box27686_14_gram956_run0 := by decide +kernel

private def box27686_14_gram956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram956_run0.bind (run row27686Orientation.signs 15 0xb398819398739740914090a3a9735273917360525371a940974090a3a973))).map Grid.toRows)
private def box27686_14_gram956_run32 : Option (Grid 12) := box27686_14_gram956_run32Rows.map Grid.ofRows
private theorem box27686_14_gram956_run32_eq : (box27686_14_gram956_run0.bind (run row27686Orientation.signs 15 0xb398819398739740914090a3a9735273917360525371a940974090a3a973)) = box27686_14_gram956_run32 := by decide +kernel

private theorem box27686_14_gram956_run : box27686_14_gram954_right.bind (run row27686Orientation.signs 47 0xb398819398739740914090a3a9735273917360525371a940974090a3a973974043a787a375a35371a051a34150314031a94043a775a35273a07390735371a3414031974043a775a363725371a3414031327075a3a4716371537143717031) = box27686_14_gram956_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xb398819398739740914090a3a9735273917360525371a940974090a3a973974043a787a375a35371a051a34150314031a94043a775a35273a07390735371a3414031974043a775a363725371a3414031327075a3a4716371537143717031 box27686_14_gram956_run0_eq (box27686_14_gram956_run32_eq)

private def box27686_14_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram956_run32 0 0 1 10 (171793892884059) false).map Grid.toRows)
private def box27686_14_gram956_left : Option (Grid 12) := box27686_14_gram956_leftRows.map Grid.ofRows
private theorem box27686_14_gram956_left_eq : splitChild? row27686Orientation.signs box27686_14_gram956_run32 0 0 1 10 (171793892884059) false = box27686_14_gram956_left := by decide +kernel

private def box27686_14_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram956_run32 0 0 1 10 (171793892884059) true).map Grid.toRows)
private def box27686_14_gram956_right : Option (Grid 12) := box27686_14_gram956_rightRows.map Grid.ofRows
private theorem box27686_14_gram956_right_eq : splitChild? row27686Orientation.signs box27686_14_gram956_run32 0 0 1 10 (171793892884059) true = box27686_14_gram956_right := by decide +kernel

private def box27686_14_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram956_left.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0a940974043a761a5a67587a375a390a3819398739573a27382732173a653635295715371a341403132a0a9409740914043a787a375a390a3a273a471a051a341))).map Grid.toRows)
private def box27686_14_gram957_run0 : Option (Grid 12) := box27686_14_gram957_run0Rows.map Grid.ofRows
private theorem box27686_14_gram957_run0_eq : (box27686_14_gram956_left.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0a940974043a761a5a67587a375a390a3819398739573a27382732173a653635295715371a341403132a0a9409740914043a787a375a390a3a273a471a051a341)) = box27686_14_gram957_run0 := by decide +kernel

private def box27686_14_gram957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram957_run0.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0))).map Grid.toRows)
private def box27686_14_gram957_run32 : Option (Grid 12) := box27686_14_gram957_run32Rows.map Grid.ofRows
private theorem box27686_14_gram957_run32_eq : (box27686_14_gram957_run0.bind (run row27686Orientation.signs 32 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0)) = box27686_14_gram957_run32 := by decide +kernel

private def box27686_14_gram957_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram957_run32.bind (run row27686Orientation.signs 3 0x219696a591a5))).map Grid.toRows)
private def box27686_14_gram957_run64 : Option (Grid 12) := box27686_14_gram957_run64Rows.map Grid.ofRows
private theorem box27686_14_gram957_run64_eq : (box27686_14_gram957_run32.bind (run row27686Orientation.signs 3 0x219696a591a5)) = box27686_14_gram957_run64 := by decide +kernel

private theorem box27686_14_gram957_run : box27686_14_gram956_left.bind (run row27686Orientation.signs 67 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0a940974043a761a5a67587a375a390a3819398739573a27382732173a653635295715371a341403132a0a9409740914043a787a375a390a3a273a471a051a341) = box27686_14_gram957_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0a940974043a761a5a67587a375a390a3819398739573a27382732173a653635295715371a341403132a0a9409740914043a787a375a390a3a273a471a051a341 box27686_14_gram957_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0 box27686_14_gram957_run32_eq (box27686_14_gram957_run64_eq))

def box27686_14_gram957 : Tree 12 := .close 67 0x219696a591a561a5a695a965a693968395732173a9539562967186217621632192a032a0974086b996b896a561a592a39873a27352732173914376a24031a621862196a032a0a940974043a761a5a67587a375a390a3819398739573a27382732173a653635295715371a341403132a0a9409740914043a787a375a390a3a273a471a051a341
private theorem box27686_14_gram957_checked : box27686_14_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram956_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram957_run (by decide +kernel)

private def box27686_14_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram956_right.bind (run row27686Orientation.signs 32 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a6539143635287a185a195715371a341a03196a032a0a9409740b7a8b3a843a7a67587a375a352a381a390a3ba83a983b783a973a27387a180a1a471a051a341a031))).map Grid.toRows)
private def box27686_14_gram958_run0 : Option (Grid 12) := box27686_14_gram958_run0Rows.map Grid.ofRows
private theorem box27686_14_gram958_run0_eq : (box27686_14_gram956_right.bind (run row27686Orientation.signs 32 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a6539143635287a185a195715371a341a03196a032a0a9409740b7a8b3a843a7a67587a375a352a381a390a3ba83a983b783a973a27387a180a1a471a051a341a031)) = box27686_14_gram958_run0 := by decide +kernel

private def box27686_14_gram958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram958_run0.bind (run row27686Orientation.signs 32 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a653))).map Grid.toRows)
private def box27686_14_gram958_run32 : Option (Grid 12) := box27686_14_gram958_run32Rows.map Grid.ofRows
private theorem box27686_14_gram958_run32_eq : (box27686_14_gram958_run0.bind (run row27686Orientation.signs 32 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a653)) = box27686_14_gram958_run32 := by decide +kernel

private def box27686_14_gram958_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram958_run32.bind (run row27686Orientation.signs 2 0xb0626052))).map Grid.toRows)
private def box27686_14_gram958_run64 : Option (Grid 12) := box27686_14_gram958_run64Rows.map Grid.ofRows
private theorem box27686_14_gram958_run64_eq : (box27686_14_gram958_run32.bind (run row27686Orientation.signs 2 0xb0626052)) = box27686_14_gram958_run64 := by decide +kernel

private theorem box27686_14_gram958_run : box27686_14_gram956_right.bind (run row27686Orientation.signs 66 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a6539143635287a185a195715371a341a03196a032a0a9409740b7a8b3a843a7a67587a375a352a381a390a3ba83a983b783a973a27387a180a1a471a051a341a031) = box27686_14_gram958_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a6539143635287a185a195715371a341a03196a032a0a9409740b7a8b3a843a7a67587a375a352a381a390a3ba83a983b783a973a27387a180a1a471a051a341a031 box27686_14_gram958_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a653 box27686_14_gram958_run32_eq (box27686_14_gram958_run64_eq))

def box27686_14_gram958 : Tree 12 := .close 66 0xb0626052b0816081b261805186b985b9b2a8b1a8b598b198b09895b6529661a5b26596a392a352a381a321a390a380a3ba93b193b0839873b57395738573a2738273a6539143635287a185a195715371a341a03196a032a0a9409740b7a8b3a843a7a67587a375a352a381a390a3ba83a983b783a973a27387a180a1a471a051a341a031
private theorem box27686_14_gram958_checked : box27686_14_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram956_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram958_run (by decide +kernel)

def box27686_14_gram956 : Tree 12 := .split 47 0xb398819398739740914090a3a9735273917360525371a940974090a3a973974043a787a375a35371a051a34150314031a94043a775a35273a07390735371a3414031974043a775a363725371a3414031327075a3a4716371537143717031 1 10 (171793892884059) box27686_14_gram957 box27686_14_gram958
private theorem box27686_14_gram956_checked : box27686_14_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram954_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram956_run box27686_14_gram956_left_eq box27686_14_gram956_right_eq box27686_14_gram957_checked box27686_14_gram958_checked

def box27686_14_gram954 : Tree 12 := .split 12 0x403198408073847184a743a787a38493a341403143a797a3 1 7 (-102264373771162) box27686_14_gram955 box27686_14_gram956
private theorem box27686_14_gram954_checked : box27686_14_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram948_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram954_run box27686_14_gram954_left_eq box27686_14_gram954_right_eq box27686_14_gram955_checked box27686_14_gram956_checked

def box27686_14_gram948 : Tree 12 := .split 13 0x98a3a9409230a0519541a3413270507375a1a471547143717031 3 7 (27071641644031) box27686_14_gram949 box27686_14_gram954
theorem box27686_14_gram948_checked : box27686_14_gram948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram947_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram948_run box27686_14_gram948_left_eq box27686_14_gram948_right_eq box27686_14_gram949_checked box27686_14_gram954_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

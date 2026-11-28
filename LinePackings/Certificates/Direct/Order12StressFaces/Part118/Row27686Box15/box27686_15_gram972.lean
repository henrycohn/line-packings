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
private def box27686_15_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram962_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_15_gram972_run0 : Option (Grid 12) := box27686_15_gram972_run0Rows.map Grid.ofRows
private theorem box27686_15_gram972_run0_eq : (box27686_15_gram962_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_15_gram972_run0 := by decide +kernel

private theorem box27686_15_gram972_run : box27686_15_gram962_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_15_gram972_run0 :=
  box27686_15_gram972_run0_eq

private def box27686_15_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram972_run0 0 0 3 7 (51371721832347) false).map Grid.toRows)
private def box27686_15_gram972_left : Option (Grid 12) := box27686_15_gram972_leftRows.map Grid.ofRows
private theorem box27686_15_gram972_left_eq : splitChild? row27686Orientation.signs box27686_15_gram972_run0 0 0 3 7 (51371721832347) false = box27686_15_gram972_left := by decide +kernel

private def box27686_15_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram972_run0 0 0 3 7 (51371721832347) true).map Grid.toRows)
private def box27686_15_gram972_right : Option (Grid 12) := box27686_15_gram972_rightRows.map Grid.ofRows
private theorem box27686_15_gram972_right_eq : splitChild? row27686Orientation.signs box27686_15_gram972_run0 0 0 3 7 (51371721832347) true = box27686_15_gram972_right := by decide +kernel

private def box27686_15_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram972_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371))).map Grid.toRows)
private def box27686_15_gram973_run0 : Option (Grid 12) := box27686_15_gram973_run0Rows.map Grid.ofRows
private theorem box27686_15_gram973_run0_eq : (box27686_15_gram972_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371)) = box27686_15_gram973_run0 := by decide +kernel

private theorem box27686_15_gram973_run : box27686_15_gram972_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371) = box27686_15_gram973_run0 :=
  box27686_15_gram973_run0_eq

private def box27686_15_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram973_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram973_left : Option (Grid 12) := box27686_15_gram973_leftRows.map Grid.ofRows
private theorem box27686_15_gram973_left_eq : splitChild? row27686Orientation.signs box27686_15_gram973_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram973_left := by decide +kernel

private def box27686_15_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram973_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram973_right : Option (Grid 12) := box27686_15_gram973_rightRows.map Grid.ofRows
private theorem box27686_15_gram973_right_eq : splitChild? row27686Orientation.signs box27686_15_gram973_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram973_right := by decide +kernel

private def box27686_15_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram973_left.bind (run row27686Orientation.signs 23 0x984084a7879384939840974084a787a38493927363725371a3414031327098108073914375a1a471437197417031))).map Grid.toRows)
private def box27686_15_gram974_run0 : Option (Grid 12) := box27686_15_gram974_run0Rows.map Grid.ofRows
private theorem box27686_15_gram974_run0_eq : (box27686_15_gram973_left.bind (run row27686Orientation.signs 23 0x984084a7879384939840974084a787a38493927363725371a3414031327098108073914375a1a471437197417031)) = box27686_15_gram974_run0 := by decide +kernel

private theorem box27686_15_gram974_run : box27686_15_gram973_left.bind (run row27686Orientation.signs 23 0x984084a7879384939840974084a787a38493927363725371a3414031327098108073914375a1a471437197417031) = box27686_15_gram974_run0 :=
  box27686_15_gram974_run0_eq

private def box27686_15_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram974_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram974_left : Option (Grid 12) := box27686_15_gram974_leftRows.map Grid.ofRows
private theorem box27686_15_gram974_left_eq : splitChild? row27686Orientation.signs box27686_15_gram974_run0 0 0 1 10 (148913746987458) false = box27686_15_gram974_left := by decide +kernel

private def box27686_15_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram974_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram974_right : Option (Grid 12) := box27686_15_gram974_rightRows.map Grid.ofRows
private theorem box27686_15_gram974_right_eq : splitChild? row27686Orientation.signs box27686_15_gram974_run0 0 0 1 10 (148913746987458) true = box27686_15_gram974_right := by decide +kernel

private def box27686_15_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram974_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a273b792b398b79498a392a3a9839783987387a3a34192a0a940a2735273a07375a1a471a051))).map Grid.toRows)
private def box27686_15_gram975_run0 : Option (Grid 12) := box27686_15_gram975_run0Rows.map Grid.ofRows
private theorem box27686_15_gram975_run0_eq : (box27686_15_gram974_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a273b792b398b79498a392a3a9839783987387a3a34192a0a940a2735273a07375a1a471a051)) = box27686_15_gram975_run0 := by decide +kernel

private theorem box27686_15_gram975_run : box27686_15_gram974_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a273b792b398b79498a392a3a9839783987387a3a34192a0a940a2735273a07375a1a471a051) = box27686_15_gram975_run0 :=
  box27686_15_gram975_run0_eq

def box27686_15_gram975 : Tree 12 := .close 22 0x52b6b2a3b573a273b792b398b79498a392a3a9839783987387a3a34192a0a940a2735273a07375a1a471a051
private theorem box27686_15_gram975_checked : box27686_15_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram974_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram975_run (by decide +kernel)

private def box27686_15_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram974_right.bind (run row27686Orientation.signs 32 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a62132a0a9409740914043a761a587a392a390a3a9839873a2732173a073a65363525371a341403132a0a94043a7a67587a3a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram976_run0 : Option (Grid 12) := box27686_15_gram976_run0Rows.map Grid.ofRows
private theorem box27686_15_gram976_run0_eq : (box27686_15_gram974_right.bind (run row27686Orientation.signs 32 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a62132a0a9409740914043a761a587a392a390a3a9839873a2732173a073a65363525371a341403132a0a94043a7a67587a3a2735273a07375a182a1a471a051a341)) = box27686_15_gram976_run0 := by decide +kernel

private def box27686_15_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram976_run0.bind (run row27686Orientation.signs 32 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a621))).map Grid.toRows)
private def box27686_15_gram976_run32 : Option (Grid 12) := box27686_15_gram976_run32Rows.map Grid.ofRows
private theorem box27686_15_gram976_run32_eq : (box27686_15_gram976_run0.bind (run row27686Orientation.signs 32 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a621)) = box27686_15_gram976_run32 := by decide +kernel

private def box27686_15_gram976_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram976_run32.bind (run row27686Orientation.signs 6 0xa965a693a9839573a3829562))).map Grid.toRows)
private def box27686_15_gram976_run64 : Option (Grid 12) := box27686_15_gram976_run64Rows.map Grid.ofRows
private theorem box27686_15_gram976_run64_eq : (box27686_15_gram976_run32.bind (run row27686Orientation.signs 6 0xa965a693a9839573a3829562)) = box27686_15_gram976_run64 := by decide +kernel

private theorem box27686_15_gram976_run : box27686_15_gram974_right.bind (run row27686Orientation.signs 70 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a62132a0a9409740914043a761a587a392a390a3a9839873a2732173a073a65363525371a341403132a0a94043a7a67587a3a2735273a07375a182a1a471a051a341) = box27686_15_gram976_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a62132a0a9409740914043a761a587a392a390a3a9839873a2732173a073a65363525371a341403132a0a94043a7a67587a3a2735273a07375a182a1a471a051a341 box27686_15_gram976_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a621 box27686_15_gram976_run32_eq (box27686_15_gram976_run64_eq))

def box27686_15_gram976 : Tree 12 := .close 70 0xa965a693a9839573a3829562976182617621632192a086b996b898b661a58273527321739671a651a6218621762132a0a9409740914061a590a381939873a27382732173914376a24031a62132a0a9409740914043a761a587a392a390a3a9839873a2732173a073a65363525371a341403132a0a94043a7a67587a3a2735273a07375a182a1a471a051a341
private theorem box27686_15_gram976_checked : box27686_15_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram974_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram976_run (by decide +kernel)

def box27686_15_gram974 : Tree 12 := .split 23 0x984084a7879384939840974084a787a38493927363725371a3414031327098108073914375a1a471437197417031 1 10 (148913746987458) box27686_15_gram975 box27686_15_gram976
private theorem box27686_15_gram974_checked : box27686_15_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram973_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram974_run box27686_15_gram974_left_eq box27686_15_gram974_right_eq box27686_15_gram975_checked box27686_15_gram976_checked

private def box27686_15_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram973_right.bind (run row27686Orientation.signs 8 0x2173637253714031327075a143717031))).map Grid.toRows)
private def box27686_15_gram977_run0 : Option (Grid 12) := box27686_15_gram977_run0Rows.map Grid.ofRows
private theorem box27686_15_gram977_run0_eq : (box27686_15_gram973_right.bind (run row27686Orientation.signs 8 0x2173637253714031327075a143717031)) = box27686_15_gram977_run0 := by decide +kernel

private theorem box27686_15_gram977_run : box27686_15_gram973_right.bind (run row27686Orientation.signs 8 0x2173637253714031327075a143717031) = box27686_15_gram977_run0 :=
  box27686_15_gram977_run0_eq

private def box27686_15_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram977_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram977_left : Option (Grid 12) := box27686_15_gram977_leftRows.map Grid.ofRows
private theorem box27686_15_gram977_left_eq : splitChild? row27686Orientation.signs box27686_15_gram977_run0 0 0 1 10 (148913746987458) false = box27686_15_gram977_left := by decide +kernel

private def box27686_15_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram977_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram977_right : Option (Grid 12) := box27686_15_gram977_rightRows.map Grid.ofRows
private theorem box27686_15_gram977_right_eq : splitChild? row27686Orientation.signs box27686_15_gram977_run0 0 0 1 10 (148913746987458) true = box27686_15_gram977_right := by decide +kernel

private def box27686_15_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram977_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051a34150314031a62198409740914043a761a597a387a390a38493a983a273a653635284715371a341a940984084a787a380a35273a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_15_gram978_run0 : Option (Grid 12) := box27686_15_gram978_run0Rows.map Grid.ofRows
private theorem box27686_15_gram978_run0_eq : (box27686_15_gram977_left.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051a34150314031a62198409740914043a761a597a387a390a38493a983a273a653635284715371a341a940984084a787a380a35273a07375a1a471a371a051a341)) = box27686_15_gram978_run0 := by decide +kernel

private def box27686_15_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram978_run0.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051))).map Grid.toRows)
private def box27686_15_gram978_run32 : Option (Grid 12) := box27686_15_gram978_run32Rows.map Grid.ofRows
private theorem box27686_15_gram978_run32_eq : (box27686_15_gram978_run0.bind (run row27686Orientation.signs 32 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051)) = box27686_15_gram978_run32 := by decide +kernel

private def box27686_15_gram978_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram978_run32.bind (run row27686Orientation.signs 9 0x817381628732826186b996b898b661a58193))).map Grid.toRows)
private def box27686_15_gram978_run64 : Option (Grid 12) := box27686_15_gram978_run64Rows.map Grid.ofRows
private theorem box27686_15_gram978_run64_eq : (box27686_15_gram978_run32.bind (run row27686Orientation.signs 9 0x817381628732826186b996b898b661a58193)) = box27686_15_gram978_run64 := by decide +kernel

private theorem box27686_15_gram978_run : box27686_15_gram977_left.bind (run row27686Orientation.signs 73 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051a34150314031a62198409740914043a761a597a387a390a38493a983a273a653635284715371a341a940984084a787a380a35273a07375a1a471a371a051a341) = box27686_15_gram978_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051a34150314031a62198409740914043a761a597a387a390a38493a983a273a653635284715371a341a940984084a787a380a35273a07375a1a471a371a051a341 box27686_15_gram978_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051 box27686_15_gram978_run32_eq (box27686_15_gram978_run64_eq))

def box27686_15_gram978 : Tree 12 := .close 73 0x817381628732826186b996b898b661a581939671a6218621762198409740914061a590a3819398738273807384718741a621a9409740914061a597a387a390a384938193a9839873a273914376a28471a051a34150314031a62198409740914043a761a597a387a390a38493a983a273a653635284715371a341a940984084a787a380a35273a07375a1a471a371a051a341
private theorem box27686_15_gram978_checked : box27686_15_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram977_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram978_run (by decide +kernel)

private def box27686_15_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram977_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b961a587a3819398739671a34197319031a62176219740914061a58273914376a24031a621984043a761a587a38493a2738073a65390436352847153719741a3414031984084a743a7a67587a35273807375a182a1a471a341))).map Grid.toRows)
private def box27686_15_gram979_run0 : Option (Grid 12) := box27686_15_gram979_run0Rows.map Grid.ofRows
private theorem box27686_15_gram979_run0_eq : (box27686_15_gram977_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69873967197318621762163219740914086b961a587a3819398739671a34197319031a62176219740914061a58273914376a24031a621984043a761a587a38493a2738073a65390436352847153719741a3414031984084a743a7a67587a35273807375a182a1a471a341)) = box27686_15_gram979_run0 := by decide +kernel

private def box27686_15_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram979_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69873967197318621762163219740914086b961a587a3819398739671a34197319031a621762197409140))).map Grid.toRows)
private def box27686_15_gram979_run32 : Option (Grid 12) := box27686_15_gram979_run32Rows.map Grid.ofRows
private theorem box27686_15_gram979_run32_eq : (box27686_15_gram979_run0.bind (run row27686Orientation.signs 25 0x63b996b8b39898b69873967197318621762163219740914086b961a587a3819398739671a34197319031a621762197409140)) = box27686_15_gram979_run32 := by decide +kernel

private theorem box27686_15_gram979_run : box27686_15_gram977_right.bind (run row27686Orientation.signs 57 0x63b996b8b39898b69873967197318621762163219740914086b961a587a3819398739671a34197319031a62176219740914061a58273914376a24031a621984043a761a587a38493a2738073a65390436352847153719741a3414031984084a743a7a67587a35273807375a182a1a471a341) = box27686_15_gram979_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b996b8b39898b69873967197318621762163219740914086b961a587a3819398739671a34197319031a62176219740914061a58273914376a24031a621984043a761a587a38493a2738073a65390436352847153719741a3414031984084a743a7a67587a35273807375a182a1a471a341 box27686_15_gram979_run0_eq (box27686_15_gram979_run32_eq)

def box27686_15_gram979 : Tree 12 := .close 57 0x63b996b8b39898b69873967197318621762163219740914086b961a587a3819398739671a34197319031a62176219740914061a58273914376a24031a621984043a761a587a38493a2738073a65390436352847153719741a3414031984084a743a7a67587a35273807375a182a1a471a341
private theorem box27686_15_gram979_checked : box27686_15_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram977_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram979_run (by decide +kernel)

def box27686_15_gram977 : Tree 12 := .split 8 0x2173637253714031327075a143717031 1 10 (148913746987458) box27686_15_gram978 box27686_15_gram979
private theorem box27686_15_gram977_checked : box27686_15_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram973_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram977_run box27686_15_gram977_left_eq box27686_15_gram977_right_eq box27686_15_gram978_checked box27686_15_gram979_checked

def box27686_15_gram973 : Tree 12 := .split 5 0x914087a3a34140314371 1 7 (-79518198899638) box27686_15_gram974 box27686_15_gram977
private theorem box27686_15_gram973_checked : box27686_15_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram972_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram973_run box27686_15_gram973_left_eq box27686_15_gram973_right_eq box27686_15_gram974_checked box27686_15_gram977_checked

private theorem box27686_15_gram980_run : box27686_15_gram972_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram972_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram972_right

private def box27686_15_gram980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram972_right 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram980_left : Option (Grid 12) := box27686_15_gram980_leftRows.map Grid.ofRows
private theorem box27686_15_gram980_left_eq : splitChild? row27686Orientation.signs box27686_15_gram972_right 0 0 1 7 (-79518198899638) false = box27686_15_gram980_left := by decide +kernel

private def box27686_15_gram980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram972_right 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram980_right : Option (Grid 12) := box27686_15_gram980_rightRows.map Grid.ofRows
private theorem box27686_15_gram980_right_eq : splitChild? row27686Orientation.signs box27686_15_gram972_right 0 0 1 7 (-79518198899638) true = box27686_15_gram980_right := by decide +kernel

private def box27686_15_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram980_left.bind (run row27686Orientation.signs 19 0x984084938073a940984084a787a3849392732173a0738073a34140313270a471437197317031))).map Grid.toRows)
private def box27686_15_gram981_run0 : Option (Grid 12) := box27686_15_gram981_run0Rows.map Grid.ofRows
private theorem box27686_15_gram981_run0_eq : (box27686_15_gram980_left.bind (run row27686Orientation.signs 19 0x984084938073a940984084a787a3849392732173a0738073a34140313270a471437197317031)) = box27686_15_gram981_run0 := by decide +kernel

private theorem box27686_15_gram981_run : box27686_15_gram980_left.bind (run row27686Orientation.signs 19 0x984084938073a940984084a787a3849392732173a0738073a34140313270a471437197317031) = box27686_15_gram981_run0 :=
  box27686_15_gram981_run0_eq

private def box27686_15_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram981_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram981_left : Option (Grid 12) := box27686_15_gram981_leftRows.map Grid.ofRows
private theorem box27686_15_gram981_left_eq : splitChild? row27686Orientation.signs box27686_15_gram981_run0 0 0 1 10 (148913746987458) false = box27686_15_gram981_left := by decide +kernel

private def box27686_15_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram981_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram981_right : Option (Grid 12) := box27686_15_gram981_rightRows.map Grid.ofRows
private theorem box27686_15_gram981_right_eq : splitChild? row27686Orientation.signs box27686_15_gram981_run0 0 0 1 10 (148913746987458) true = box27686_15_gram981_right := by decide +kernel

private def box27686_15_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram981_left.bind (run row27686Orientation.signs 32 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a341a9409840974087a390a380a3a983a07375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram982_run0 : Option (Grid 12) := box27686_15_gram982_run0Rows.map Grid.ofRows
private theorem box27686_15_gram982_run0_eq : (box27686_15_gram981_left.bind (run row27686Orientation.signs 32 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a341a9409840974087a390a380a3a983a07375a1a471a051a341)) = box27686_15_gram982_run0 := by decide +kernel

private def box27686_15_gram982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram982_run0.bind (run row27686Orientation.signs 8 0x71527532215052b6b2a3ba83b573a273))).map Grid.toRows)
private def box27686_15_gram982_run32 : Option (Grid 12) := box27686_15_gram982_run32Rows.map Grid.ofRows
private theorem box27686_15_gram982_run32_eq : (box27686_15_gram982_run0.bind (run row27686Orientation.signs 8 0x71527532215052b6b2a3ba83b573a273)) = box27686_15_gram982_run32 := by decide +kernel

private theorem box27686_15_gram982_run : box27686_15_gram981_left.bind (run row27686Orientation.signs 40 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a341a9409840974087a390a380a3a983a07375a1a471a051a341) = box27686_15_gram982_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a341a9409840974087a390a380a3a983a07375a1a471a051a341 box27686_15_gram982_run0_eq (box27686_15_gram982_run32_eq)

def box27686_15_gram982 : Tree 12 := .close 40 0x71527532215052b6b2a3ba83b573a2735273b792a341503192a032a0a490a9409740b398b79498a397a390a3a9839873a273a0735371a341a9409840974087a390a380a3a983a07375a1a471a051a341
private theorem box27686_15_gram982_checked : box27686_15_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram981_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram982_run (by decide +kernel)

private def box27686_15_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram981_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b982a761a590a3879381939873827321739671a651a621762132a0a9409740914061a587a390a3a2732173914376a2a341a62132a0a940984084a761a5a27321734031a62132a043a761a5a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram983_run0 : Option (Grid 12) := box27686_15_gram983_run0Rows.map Grid.ofRows
private theorem box27686_15_gram983_run0_eq : (box27686_15_gram981_right.bind (run row27686Orientation.signs 32 0x98b698739671862176219740914086b982a761a590a3879381939873827321739671a651a621762132a0a9409740914061a587a390a3a2732173914376a2a341a62132a0a940984084a761a5a27321734031a62132a043a761a5a67587a3a273a07375a1a471a051a341)) = box27686_15_gram983_run0 := by decide +kernel

private def box27686_15_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram983_run0.bind (run row27686Orientation.signs 21 0x98b698739671862176219740914086b982a761a590a3879381939873827321739671a651a621762132a0))).map Grid.toRows)
private def box27686_15_gram983_run32 : Option (Grid 12) := box27686_15_gram983_run32Rows.map Grid.ofRows
private theorem box27686_15_gram983_run32_eq : (box27686_15_gram983_run0.bind (run row27686Orientation.signs 21 0x98b698739671862176219740914086b982a761a590a3879381939873827321739671a651a621762132a0)) = box27686_15_gram983_run32 := by decide +kernel

private theorem box27686_15_gram983_run : box27686_15_gram981_right.bind (run row27686Orientation.signs 53 0x98b698739671862176219740914086b982a761a590a3879381939873827321739671a651a621762132a0a9409740914061a587a390a3a2732173914376a2a341a62132a0a940984084a761a5a27321734031a62132a043a761a5a67587a3a273a07375a1a471a051a341) = box27686_15_gram983_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b698739671862176219740914086b982a761a590a3879381939873827321739671a651a621762132a0a9409740914061a587a390a3a2732173914376a2a341a62132a0a940984084a761a5a27321734031a62132a043a761a5a67587a3a273a07375a1a471a051a341 box27686_15_gram983_run0_eq (box27686_15_gram983_run32_eq)

def box27686_15_gram983 : Tree 12 := .close 53 0x98b698739671862176219740914086b982a761a590a3879381939873827321739671a651a621762132a0a9409740914061a587a390a3a2732173914376a2a341a62132a0a940984084a761a5a27321734031a62132a043a761a5a67587a3a273a07375a1a471a051a341
private theorem box27686_15_gram983_checked : box27686_15_gram983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram981_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram983_run (by decide +kernel)

def box27686_15_gram981 : Tree 12 := .split 19 0x984084938073a940984084a787a3849392732173a0738073a34140313270a471437197317031 1 10 (148913746987458) box27686_15_gram982 box27686_15_gram983
private theorem box27686_15_gram981_checked : box27686_15_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram980_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram981_run box27686_15_gram981_left_eq box27686_15_gram981_right_eq box27686_15_gram982_checked box27686_15_gram983_checked

private def box27686_15_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram980_right.bind (run row27686Orientation.signs 11 0x637276a2a2732173a0735371a3414031327043717031))).map Grid.toRows)
private def box27686_15_gram984_run0 : Option (Grid 12) := box27686_15_gram984_run0Rows.map Grid.ofRows
private theorem box27686_15_gram984_run0_eq : (box27686_15_gram980_right.bind (run row27686Orientation.signs 11 0x637276a2a2732173a0735371a3414031327043717031)) = box27686_15_gram984_run0 := by decide +kernel

private theorem box27686_15_gram984_run : box27686_15_gram980_right.bind (run row27686Orientation.signs 11 0x637276a2a2732173a0735371a3414031327043717031) = box27686_15_gram984_run0 :=
  box27686_15_gram984_run0_eq

private def box27686_15_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram984_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram984_left : Option (Grid 12) := box27686_15_gram984_leftRows.map Grid.ofRows
private theorem box27686_15_gram984_left_eq : splitChild? row27686Orientation.signs box27686_15_gram984_run0 0 0 1 10 (148913746987458) false = box27686_15_gram984_left := by decide +kernel

private def box27686_15_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram984_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram984_right : Option (Grid 12) := box27686_15_gram984_rightRows.map Grid.ofRows
private theorem box27686_15_gram984_right_eq : splitChild? row27686Orientation.signs box27686_15_gram984_run0 0 0 1 10 (148913746987458) true = box27686_15_gram984_right := by decide +kernel

private def box27686_15_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram984_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073a65363528471a051a34150314031a94098409740914084a743a797a387a384935273a073807391435371a3414031a940984084a743a787a3807387a175a1a471))).map Grid.toRows)
private def box27686_15_gram985_run0 : Option (Grid 12) := box27686_15_gram985_run0Rows.map Grid.ofRows
private theorem box27686_15_gram985_run0_eq : (box27686_15_gram984_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073a65363528471a051a34150314031a94098409740914084a743a797a387a384935273a073807391435371a3414031a940984084a743a787a3807387a175a1a471)) = box27686_15_gram985_run0 := by decide +kernel

private def box27686_15_gram985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram985_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073))).map Grid.toRows)
private def box27686_15_gram985_run32 : Option (Grid 12) := box27686_15_gram985_run32Rows.map Grid.ofRows
private theorem box27686_15_gram985_run32_eq : (box27686_15_gram985_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073)) = box27686_15_gram985_run32 := by decide +kernel

private def box27686_15_gram985_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram985_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596718621))).map Grid.toRows)
private def box27686_15_gram985_run64 : Option (Grid 12) := box27686_15_gram985_run64Rows.map Grid.ofRows
private theorem box27686_15_gram985_run64_eq : (box27686_15_gram985_run32.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6637596718621)) = box27686_15_gram985_run64 := by decide +kernel

private theorem box27686_15_gram985_run : box27686_15_gram984_left.bind (run row27686Orientation.signs 71 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073a65363528471a051a34150314031a94098409740914084a743a797a387a384935273a073807391435371a3414031a940984084a743a787a3807387a175a1a471) = box27686_15_gram985_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073a65363528471a051a34150314031a94098409740914084a743a797a387a384935273a073807391435371a3414031a940984084a743a787a3807387a175a1a471 box27686_15_gram985_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073 box27686_15_gram985_run32_eq (box27686_15_gram985_run64_eq))

def box27686_15_gram985 : Tree 12 := .close 71 0x63b996b8b39898b6637596718621762196b861a58193827376a28741a62186219840974061a590a3819397838273807384718741a621a9409840914061a587a390a384938193a9839873a2738073a65363528471a051a34150314031a94098409740914084a743a797a387a384935273a073807391435371a3414031a940984084a743a787a3807387a175a1a471
private theorem box27686_15_gram985_checked : box27686_15_gram985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram984_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram985_run (by decide +kernel)

private def box27686_15_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram984_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a2732173807391439043a0519741a34150314031a62132a09840914084a743a761a587a3a2738073a653765363525371a34143a7a675527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_15_gram986_run0 : Option (Grid 12) := box27686_15_gram986_run0Rows.map Grid.ofRows
private theorem box27686_15_gram986_run0_eq : (box27686_15_gram984_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a2732173807391439043a0519741a34150314031a62132a09840914084a743a761a587a3a2738073a653765363525371a34143a7a675527375a182a1a471a051a341)) = box27686_15_gram986_run0 := by decide +kernel

private def box27686_15_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram986_run0.bind (run row27686Orientation.signs 32 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a273))).map Grid.toRows)
private def box27686_15_gram986_run32 : Option (Grid 12) := box27686_15_gram986_run32Rows.map Grid.ofRows
private theorem box27686_15_gram986_run32_eq : (box27686_15_gram986_run0.bind (run row27686Orientation.signs 32 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a273)) = box27686_15_gram986_run32 := by decide +kernel

private def box27686_15_gram986_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram986_run32.bind (run row27686Orientation.signs 11 0x409884a798b687329671826197418621762186b998b6))).map Grid.toRows)
private def box27686_15_gram986_run64 : Option (Grid 12) := box27686_15_gram986_run64Rows.map Grid.ofRows
private theorem box27686_15_gram986_run64_eq : (box27686_15_gram986_run32.bind (run row27686Orientation.signs 11 0x409884a798b687329671826197418621762186b998b6)) = box27686_15_gram986_run64 := by decide +kernel

private theorem box27686_15_gram986_run : box27686_15_gram984_right.bind (run row27686Orientation.signs 75 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a2732173807391439043a0519741a34150314031a62132a09840914084a743a761a587a3a2738073a653765363525371a34143a7a675527375a182a1a471a051a341) = box27686_15_gram986_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a2732173807391439043a0519741a34150314031a62132a09840914084a743a761a587a3a2738073a653765363525371a34143a7a675527375a182a1a471a051a341 box27686_15_gram986_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a273 box27686_15_gram986_run32_eq (box27686_15_gram986_run64_eq))

def box27686_15_gram986 : Tree 12 := .close 75 0x409884a798b687329671826197418621762186b998b661a596718261a6514031a6218621762186b996a561a58193a273827321739143967195719741a62132a0a94098409740914084a743a761a587a380a38493a2732173807391439043a0519741a34150314031a62132a09840914084a743a761a587a3a2738073a653765363525371a34143a7a675527375a182a1a471a051a341
private theorem box27686_15_gram986_checked : box27686_15_gram986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram984_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram986_run (by decide +kernel)

def box27686_15_gram984 : Tree 12 := .split 11 0x637276a2a2732173a0735371a3414031327043717031 1 10 (148913746987458) box27686_15_gram985 box27686_15_gram986
private theorem box27686_15_gram984_checked : box27686_15_gram984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram980_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram984_run box27686_15_gram984_left_eq box27686_15_gram984_right_eq box27686_15_gram985_checked box27686_15_gram986_checked

def box27686_15_gram980 : Tree 12 := .split 0 0x0 1 7 (-79518198899638) box27686_15_gram981 box27686_15_gram984
private theorem box27686_15_gram980_checked : box27686_15_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram972_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram980_run box27686_15_gram980_left_eq box27686_15_gram980_right_eq box27686_15_gram981_checked box27686_15_gram984_checked

def box27686_15_gram972 : Tree 12 := .split 3 0xa051507375a1 3 7 (51371721832347) box27686_15_gram973 box27686_15_gram980
theorem box27686_15_gram972_checked : box27686_15_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram962_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram972_run box27686_15_gram972_left_eq box27686_15_gram972_right_eq box27686_15_gram973_checked box27686_15_gram980_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

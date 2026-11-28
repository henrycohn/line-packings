module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram851_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941))).map Grid.toRows)
private def box27686_13_gram852_run0 : Option (Grid 12) := box27686_13_gram852_run0Rows.map Grid.ofRows
private theorem box27686_13_gram852_run0_eq : (box27686_13_gram851_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941)) = box27686_13_gram852_run0 := by decide +kernel

private theorem box27686_13_gram852_run : box27686_13_gram851_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a941) = box27686_13_gram852_run0 :=
  box27686_13_gram852_run0_eq

private def box27686_13_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram852_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram852_left : Option (Grid 12) := box27686_13_gram852_leftRows.map Grid.ofRows
private theorem box27686_13_gram852_left_eq : splitChild? row27686Orientation.signs box27686_13_gram852_run0 0 0 3 7 (26675891256843) false = box27686_13_gram852_left := by decide +kernel

private def box27686_13_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram852_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram852_right : Option (Grid 12) := box27686_13_gram852_rightRows.map Grid.ofRows
private theorem box27686_13_gram852_right_eq : splitChild? row27686Orientation.signs box27686_13_gram852_run0 0 0 3 7 (26675891256843) true = box27686_13_gram852_right := by decide +kernel

private theorem box27686_13_gram853_run : box27686_13_gram852_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram852_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram852_left

private def box27686_13_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram852_left 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram853_left : Option (Grid 12) := box27686_13_gram853_leftRows.map Grid.ofRows
private theorem box27686_13_gram853_left_eq : splitChild? row27686Orientation.signs box27686_13_gram852_left 0 0 1 7 (-78657869258932) false = box27686_13_gram853_left := by decide +kernel

private def box27686_13_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram852_left 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram853_right : Option (Grid 12) := box27686_13_gram853_rightRows.map Grid.ofRows
private theorem box27686_13_gram853_right_eq : splitChild? row27686Orientation.signs box27686_13_gram852_left 0 0 1 7 (-78657869258932) true = box27686_13_gram853_right := by decide +kernel

private def box27686_13_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram853_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741b398917497839873817387a1874197408173874181738741849384718430981087a3a273527380735371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram854_run0 : Option (Grid 12) := box27686_13_gram854_run0Rows.map Grid.ofRows
private theorem box27686_13_gram854_run0_eq : (box27686_13_gram853_left.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741b398917497839873817387a1874197408173874181738741849384718430981087a3a273527380735371a34197314031327087a3914375a1a471a37143717031)) = box27686_13_gram854_run0 := by decide +kernel

private def box27686_13_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram854_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741))).map Grid.toRows)
private def box27686_13_gram854_run32 : Option (Grid 12) := box27686_13_gram854_run32Rows.map Grid.ofRows
private theorem box27686_13_gram854_run32_eq : (box27686_13_gram854_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741)) = box27686_13_gram854_run32 := by decide +kernel

private def box27686_13_gram854_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram854_run32.bind (run row27686Orientation.signs 3 0xb753b562b732))).map Grid.toRows)
private def box27686_13_gram854_run64 : Option (Grid 12) := box27686_13_gram854_run64Rows.map Grid.ofRows
private theorem box27686_13_gram854_run64_eq : (box27686_13_gram854_run32.bind (run row27686Orientation.signs 3 0xb753b562b732)) = box27686_13_gram854_run64 := by decide +kernel

private theorem box27686_13_gram854_run : box27686_13_gram853_left.bind (run row27686Orientation.signs 67 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741b398917497839873817387a1874197408173874181738741849384718430981087a3a273527380735371a34197314031327087a3914375a1a471a37143717031) = box27686_13_gram854_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741b398917497839873817387a1874197408173874181738741849384718430981087a3a273527380735371a34197314031327087a3914375a1a471a37143717031 box27686_13_gram854_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741 box27686_13_gram854_run32_eq (box27686_13_gram854_run64_eq))

def box27686_13_gram854 : Tree 12 := .close 67 0xb753b562b732b3a8b2a852b6b265b573ba32b781b2a8b398b198b265917497839873b573827387a1ba81b7818741b398b198b7949174b193978398739173817387a184718741b398917497839873817387a1874197408173874181738741849384718430981087a3a273527380735371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_13_gram854_checked : box27686_13_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram853_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram854_run (by decide +kernel)

private def box27686_13_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram853_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173807384718741321084938473817321739741a94091409810321087a32173a073807395435471a3414031327087a3914387a175a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_13_gram855_run0 : Option (Grid 12) := box27686_13_gram855_run0Rows.map Grid.ofRows
private theorem box27686_13_gram855_run0_eq : (box27686_13_gram853_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173807384718741321084938473817321739741a94091409810321087a32173a073807395435471a3414031327087a3914387a175a1a471a3716371537143717031)) = box27686_13_gram855_run0 := by decide +kernel

private def box27686_13_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram855_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173))).map Grid.toRows)
private def box27686_13_gram855_run32 : Option (Grid 12) := box27686_13_gram855_run32Rows.map Grid.ofRows
private theorem box27686_13_gram855_run32_eq : (box27686_13_gram855_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173)) = box27686_13_gram855_run32 := by decide +kernel

private def box27686_13_gram855_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram855_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a6213210))).map Grid.toRows)
private def box27686_13_gram855_run64 : Option (Grid 12) := box27686_13_gram855_run64Rows.map Grid.ofRows
private theorem box27686_13_gram855_run64_eq : (box27686_13_gram855_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a6213210)) = box27686_13_gram855_run64 := by decide +kernel

private def box27686_13_gram855_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram855_run64.bind (run row27686Orientation.signs 23 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a27382735273817321737692))).map Grid.toRows)
private def box27686_13_gram855_run96 : Option (Grid 12) := box27686_13_gram855_run96Rows.map Grid.ofRows
private theorem box27686_13_gram855_run96_eq : (box27686_13_gram855_run64.bind (run row27686Orientation.signs 23 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a27382735273817321737692)) = box27686_13_gram855_run96 := by decide +kernel

private theorem box27686_13_gram855_run : box27686_13_gram853_right.bind (run row27686Orientation.signs 119 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173807384718741321084938473817321739741a94091409810321087a32173a073807395435471a3414031327087a3914387a175a1a471a3716371537143717031) = box27686_13_gram855_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173807384718741321084938473817321739741a94091409810321087a32173a073807395435471a3414031327087a3914387a175a1a471a3716371537143717031 box27686_13_gram855_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173 box27686_13_gram855_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a6213210 box27686_13_gram855_run64_eq (box27686_13_gram855_run96_eq)))

private def box27686_13_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram855_run96 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram855_left : Option (Grid 12) := box27686_13_gram855_leftRows.map Grid.ofRows
private theorem box27686_13_gram855_left_eq : splitChild? row27686Orientation.signs box27686_13_gram855_run96 0 0 1 10 (125100074796425) false = box27686_13_gram855_left := by decide +kernel

private def box27686_13_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram855_run96 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram855_right : Option (Grid 12) := box27686_13_gram855_rightRows.map Grid.ofRows
private theorem box27686_13_gram855_right_eq : splitChild? row27686Orientation.signs box27686_13_gram855_run96 0 0 1 10 (125100074796425) true = box27686_13_gram855_right := by decide +kernel

private def box27686_13_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram855_left.bind (run row27686Orientation.signs 1 0x6321))).map Grid.toRows)
private def box27686_13_gram856_run0 : Option (Grid 12) := box27686_13_gram856_run0Rows.map Grid.ofRows
private theorem box27686_13_gram856_run0_eq : (box27686_13_gram855_left.bind (run row27686Orientation.signs 1 0x6321)) = box27686_13_gram856_run0 := by decide +kernel

private theorem box27686_13_gram856_run : box27686_13_gram855_left.bind (run row27686Orientation.signs 1 0x6321) = box27686_13_gram856_run0 :=
  box27686_13_gram856_run0_eq

def box27686_13_gram856 : Tree 12 := .close 1 0x6321
private theorem box27686_13_gram856_checked : box27686_13_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram855_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram856_run (by decide +kernel)

private def box27686_13_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram855_right.bind (run row27686Orientation.signs 1 0x6321))).map Grid.toRows)
private def box27686_13_gram857_run0 : Option (Grid 12) := box27686_13_gram857_run0Rows.map Grid.ofRows
private theorem box27686_13_gram857_run0_eq : (box27686_13_gram855_right.bind (run row27686Orientation.signs 1 0x6321)) = box27686_13_gram857_run0 := by decide +kernel

private theorem box27686_13_gram857_run : box27686_13_gram855_right.bind (run row27686Orientation.signs 1 0x6321) = box27686_13_gram857_run0 :=
  box27686_13_gram857_run0_eq

def box27686_13_gram857 : Tree 12 := .close 1 0x6321
private theorem box27686_13_gram857_checked : box27686_13_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram855_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram857_run (by decide +kernel)

def box27686_13_gram855 : Tree 12 := .split 119 0x63b996b8b39898b696a561a5a6939562967186216321321086b996b861a592a382a3a273827352738173217376929671a62186219840321086b996b861a592a382a3217376a2967184718741a62186219840321061a582a3a27382738173217376536352847187418041a621321061a5a2735273817321738741a621321061a5a27381732173a621321061a5a2732173a6536352874132108493a983978352738173217363728741984032102173807384718741321084938473817321739741a94091409810321087a32173a073807395435471a3414031327087a3914387a175a1a471a3716371537143717031 1 10 (125100074796425) box27686_13_gram856 box27686_13_gram857
private theorem box27686_13_gram855_checked : box27686_13_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram853_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram855_run box27686_13_gram855_left_eq box27686_13_gram855_right_eq box27686_13_gram856_checked box27686_13_gram857_checked

def box27686_13_gram853 : Tree 12 := .split 0 0x0 1 7 (-78657869258932) box27686_13_gram854 box27686_13_gram855
private theorem box27686_13_gram853_checked : box27686_13_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram852_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram853_run box27686_13_gram853_left_eq box27686_13_gram853_right_eq box27686_13_gram854_checked box27686_13_gram855_checked

private def box27686_13_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram852_right.bind (run row27686Orientation.signs 3 0x914040314371))).map Grid.toRows)
private def box27686_13_gram858_run0 : Option (Grid 12) := box27686_13_gram858_run0Rows.map Grid.ofRows
private theorem box27686_13_gram858_run0_eq : (box27686_13_gram852_right.bind (run row27686Orientation.signs 3 0x914040314371)) = box27686_13_gram858_run0 := by decide +kernel

private theorem box27686_13_gram858_run : box27686_13_gram852_right.bind (run row27686Orientation.signs 3 0x914040314371) = box27686_13_gram858_run0 :=
  box27686_13_gram858_run0_eq

private def box27686_13_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram858_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram858_left : Option (Grid 12) := box27686_13_gram858_leftRows.map Grid.ofRows
private theorem box27686_13_gram858_left_eq : splitChild? row27686Orientation.signs box27686_13_gram858_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram858_left := by decide +kernel

private def box27686_13_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram858_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram858_right : Option (Grid 12) := box27686_13_gram858_rightRows.map Grid.ofRows
private theorem box27686_13_gram858_right_eq : splitChild? row27686Orientation.signs box27686_13_gram858_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram858_right := by decide +kernel

private def box27686_13_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram858_left.bind (run row27686Orientation.signs 32 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193a9839873a073907398718471a34192a0a490a940974091408430a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram859_run0 : Option (Grid 12) := box27686_13_gram859_run0Rows.map Grid.ofRows
private theorem box27686_13_gram859_run0_eq : (box27686_13_gram858_left.bind (run row27686Orientation.signs 32 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193a9839873a073907398718471a34192a0a490a940974091408430a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031)) = box27686_13_gram859_run0 := by decide +kernel

private def box27686_13_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram859_run0.bind (run row27686Orientation.signs 32 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193))).map Grid.toRows)
private def box27686_13_gram859_run32 : Option (Grid 12) := box27686_13_gram859_run32Rows.map Grid.ofRows
private theorem box27686_13_gram859_run32_eq : (box27686_13_gram859_run0.bind (run row27686Orientation.signs 32 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193)) = box27686_13_gram859_run32 := by decide +kernel

private def box27686_13_gram859_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram859_run32.bind (run row27686Orientation.signs 9 0x21b621a5b273b753b792b562b162b3526152))).map Grid.toRows)
private def box27686_13_gram859_run64 : Option (Grid 12) := box27686_13_gram859_run64Rows.map Grid.ofRows
private theorem box27686_13_gram859_run64_eq : (box27686_13_gram859_run32.bind (run row27686Orientation.signs 9 0x21b621a5b273b753b792b562b162b3526152)) = box27686_13_gram859_run64 := by decide +kernel

private theorem box27686_13_gram859_run : box27686_13_gram858_left.bind (run row27686Orientation.signs 73 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193a9839873a073907398718471a34192a0a490a940974091408430a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031) = box27686_13_gram859_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193a9839873a073907398718471a34192a0a490a940974091408430a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031 box27686_13_gram859_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193 box27686_13_gram859_run32_eq (box27686_13_gram859_run64_eq))

def box27686_13_gram859 : Tree 12 := .close 73 0x21b621a5b273b753b792b562b162b35261527532b7a8b39852b6b265b2a392a39873b573a27387a1ba81b78187419740b398b198917498a3b193a983978381738741a341a490a940b398b79487a384938193a9839873a073907398718471a34192a0a490a940974091408430a983978352732173a073807398715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_13_gram859_checked : box27686_13_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram859_run (by decide +kernel)

private def box27686_13_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram858_right.bind (run row27686Orientation.signs 23 0x817380738741817384718741849384a0a9408430981087a3a0738073a3414031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram860_run0 : Option (Grid 12) := box27686_13_gram860_run0Rows.map Grid.ofRows
private theorem box27686_13_gram860_run0_eq : (box27686_13_gram858_right.bind (run row27686Orientation.signs 23 0x817380738741817384718741849384a0a9408430981087a3a0738073a3414031327087a39143a471a37143717031)) = box27686_13_gram860_run0 := by decide +kernel

private theorem box27686_13_gram860_run : box27686_13_gram858_right.bind (run row27686Orientation.signs 23 0x817380738741817384718741849384a0a9408430981087a3a0738073a3414031327087a39143a471a37143717031) = box27686_13_gram860_run0 :=
  box27686_13_gram860_run0_eq

private def box27686_13_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram860_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram860_left : Option (Grid 12) := box27686_13_gram860_leftRows.map Grid.ofRows
private theorem box27686_13_gram860_left_eq : splitChild? row27686Orientation.signs box27686_13_gram860_run0 0 0 1 10 (125100074796425) false = box27686_13_gram860_left := by decide +kernel

private def box27686_13_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram860_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram860_right : Option (Grid 12) := box27686_13_gram860_rightRows.map Grid.ofRows
private theorem box27686_13_gram860_right_eq : splitChild? row27686Orientation.signs box27686_13_gram860_run0 0 0 1 10 (125100074796425) true = box27686_13_gram860_right := by decide +kernel

private def box27686_13_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram860_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b7925371a341973192a032a0a940b39890a4b794a094917498a3a9839783a273a073984387a175a184a1a471a371a341))).map Grid.toRows)
private def box27686_13_gram861_run0 : Option (Grid 12) := box27686_13_gram861_run0Rows.map Grid.ofRows
private theorem box27686_13_gram861_run0_eq : (box27686_13_gram860_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b7925371a341973192a032a0a940b39890a4b794a094917498a3a9839783a273a073984387a175a184a1a471a371a341)) = box27686_13_gram861_run0 := by decide +kernel

private theorem box27686_13_gram861_run : box27686_13_gram860_left.bind (run row27686Orientation.signs 29 0x52b6b2a3b573a2735273b7925371a341973192a032a0a940b39890a4b794a094917498a3a9839783a273a073984387a175a184a1a471a371a341) = box27686_13_gram861_run0 :=
  box27686_13_gram861_run0_eq

def box27686_13_gram861 : Tree 12 := .close 29 0x52b6b2a3b573a2735273b7925371a341973192a032a0a940b39890a4b794a094917498a3a9839783a273a073984387a175a184a1a471a371a341
private theorem box27686_13_gram861_checked : box27686_13_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram860_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram861_run (by decide +kernel)

private def box27686_13_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram860_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba81b7818741b398b19898a3b193a9409140b398b79498a397a3a983a2735273a07375a1a3419840))).map Grid.toRows)
private def box27686_13_gram862_run0 : Option (Grid 12) := box27686_13_gram862_run0Rows.map Grid.ofRows
private theorem box27686_13_gram862_run0_eq : (box27686_13_gram860_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba81b7818741b398b19898a3b193a9409140b398b79498a397a3a983a2735273a07375a1a3419840)) = box27686_13_gram862_run0 := by decide +kernel

private theorem box27686_13_gram862_run : box27686_13_gram860_right.bind (run row27686Orientation.signs 23 0x52b6b2a3b573ba81b7818741b398b19898a3b193a9409140b398b79498a397a3a983a2735273a07375a1a3419840) = box27686_13_gram862_run0 :=
  box27686_13_gram862_run0_eq

def box27686_13_gram862 : Tree 12 := .close 23 0x52b6b2a3b573ba81b7818741b398b19898a3b193a9409140b398b79498a397a3a983a2735273a07375a1a3419840
private theorem box27686_13_gram862_checked : box27686_13_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram860_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram862_run (by decide +kernel)

def box27686_13_gram860 : Tree 12 := .split 23 0x817380738741817384718741849384a0a9408430981087a3a0738073a3414031327087a39143a471a37143717031 1 10 (125100074796425) box27686_13_gram861 box27686_13_gram862
private theorem box27686_13_gram860_checked : box27686_13_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram858_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram860_run box27686_13_gram860_left_eq box27686_13_gram860_right_eq box27686_13_gram861_checked box27686_13_gram862_checked

def box27686_13_gram858 : Tree 12 := .split 3 0x914040314371 1 7 (-78657869258932) box27686_13_gram859 box27686_13_gram860
private theorem box27686_13_gram858_checked : box27686_13_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram852_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram858_run box27686_13_gram858_left_eq box27686_13_gram858_right_eq box27686_13_gram859_checked box27686_13_gram860_checked

def box27686_13_gram852 : Tree 12 := .split 4 0xa34175a1a471a941 3 7 (26675891256843) box27686_13_gram853 box27686_13_gram858
theorem box27686_13_gram852_checked : box27686_13_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram851_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram852_run box27686_13_gram852_left_eq box27686_13_gram852_right_eq box27686_13_gram853_checked box27686_13_gram858_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

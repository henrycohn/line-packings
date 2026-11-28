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
private def box27686_13_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram369_left.bind (run row27686Orientation.signs 2 0xa9419230))).map Grid.toRows)
private def box27686_13_gram370_run0 : Option (Grid 12) := box27686_13_gram370_run0Rows.map Grid.ofRows
private theorem box27686_13_gram370_run0_eq : (box27686_13_gram369_left.bind (run row27686Orientation.signs 2 0xa9419230)) = box27686_13_gram370_run0 := by decide +kernel

private theorem box27686_13_gram370_run : box27686_13_gram369_left.bind (run row27686Orientation.signs 2 0xa9419230) = box27686_13_gram370_run0 :=
  box27686_13_gram370_run0_eq

private def box27686_13_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram370_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram370_left : Option (Grid 12) := box27686_13_gram370_leftRows.map Grid.ofRows
private theorem box27686_13_gram370_left_eq : splitChild? row27686Orientation.signs box27686_13_gram370_run0 0 0 3 7 (2716152159483) false = box27686_13_gram370_left := by decide +kernel

private def box27686_13_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram370_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram370_right : Option (Grid 12) := box27686_13_gram370_rightRows.map Grid.ofRows
private theorem box27686_13_gram370_right_eq : splitChild? row27686Orientation.signs box27686_13_gram370_run0 0 0 3 7 (2716152159483) true = box27686_13_gram370_right := by decide +kernel

private def box27686_13_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram370_left.bind (run row27686Orientation.signs 12 0x2130321075a3217353712130321075a32173a37153712130))).map Grid.toRows)
private def box27686_13_gram371_run0 : Option (Grid 12) := box27686_13_gram371_run0Rows.map Grid.ofRows
private theorem box27686_13_gram371_run0_eq : (box27686_13_gram370_left.bind (run row27686Orientation.signs 12 0x2130321075a3217353712130321075a32173a37153712130)) = box27686_13_gram371_run0 := by decide +kernel

private theorem box27686_13_gram371_run : box27686_13_gram370_left.bind (run row27686Orientation.signs 12 0x2130321075a3217353712130321075a32173a37153712130) = box27686_13_gram371_run0 :=
  box27686_13_gram371_run0_eq

private def box27686_13_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram371_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram371_left : Option (Grid 12) := box27686_13_gram371_leftRows.map Grid.ofRows
private theorem box27686_13_gram371_left_eq : splitChild? row27686Orientation.signs box27686_13_gram371_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram371_left := by decide +kernel

private def box27686_13_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram371_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram371_right : Option (Grid 12) := box27686_13_gram371_rightRows.map Grid.ofRows
private theorem box27686_13_gram371_right_eq : splitChild? row27686Orientation.signs box27686_13_gram371_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram371_right := by decide +kernel

private def box27686_13_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram371_left.bind (run row27686Orientation.signs 32 0x527321738741321021733210849321739840321075a32173847153716320321075a384938473217380736052983150314031a940321087a352732173a0735073914375a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_13_gram372_run0 : Option (Grid 12) := box27686_13_gram372_run0Rows.map Grid.ofRows
private theorem box27686_13_gram372_run0_eq : (box27686_13_gram371_left.bind (run row27686Orientation.signs 32 0x527321738741321021733210849321739840321075a32173847153716320321075a384938473217380736052983150314031a940321087a352732173a0735073914375a1a471a3715371437170313210)) = box27686_13_gram372_run0 := by decide +kernel

private def box27686_13_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram372_run0.bind (run row27686Orientation.signs 8 0x52732173874132102173321084932173))).map Grid.toRows)
private def box27686_13_gram372_run32 : Option (Grid 12) := box27686_13_gram372_run32Rows.map Grid.ofRows
private theorem box27686_13_gram372_run32_eq : (box27686_13_gram372_run0.bind (run row27686Orientation.signs 8 0x52732173874132102173321084932173)) = box27686_13_gram372_run32 := by decide +kernel

private theorem box27686_13_gram372_run : box27686_13_gram371_left.bind (run row27686Orientation.signs 40 0x527321738741321021733210849321739840321075a32173847153716320321075a384938473217380736052983150314031a940321087a352732173a0735073914375a1a471a3715371437170313210) = box27686_13_gram372_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x527321738741321021733210849321739840321075a32173847153716320321075a384938473217380736052983150314031a940321087a352732173a0735073914375a1a471a3715371437170313210 box27686_13_gram372_run0_eq (box27686_13_gram372_run32_eq)

private def box27686_13_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram372_run32 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram372_left : Option (Grid 12) := box27686_13_gram372_leftRows.map Grid.ofRows
private theorem box27686_13_gram372_left_eq : splitChild? row27686Orientation.signs box27686_13_gram372_run32 0 0 1 10 (125100074796425) false = box27686_13_gram372_left := by decide +kernel

private def box27686_13_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram372_run32 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram372_right : Option (Grid 12) := box27686_13_gram372_rightRows.map Grid.ofRows
private theorem box27686_13_gram372_right_eq : splitChild? row27686Orientation.signs box27686_13_gram372_run32 0 0 1 10 (125100074796425) true = box27686_13_gram372_right := by decide +kernel

private def box27686_13_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram372_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b398a68598a3a98398738573635296a1857153718741a34197318621a94061a5a675a094917497a387a382a3a983a273827352738173a653635287a175a1a471a3713210))).map Grid.toRows)
private def box27686_13_gram373_run0 : Option (Grid 12) := box27686_13_gram373_run0Rows.map Grid.ofRows
private theorem box27686_13_gram373_run0_eq : (box27686_13_gram372_left.bind (run row27686Orientation.signs 32 0x63a996b863b8b398a68598a3a98398738573635296a1857153718741a34197318621a94061a5a675a094917497a387a382a3a983a273827352738173a653635287a175a1a471a3713210)) = box27686_13_gram373_run0 := by decide +kernel

private def box27686_13_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram373_run0.bind (run row27686Orientation.signs 5 0x63a996b863b8b398a685))).map Grid.toRows)
private def box27686_13_gram373_run32 : Option (Grid 12) := box27686_13_gram373_run32Rows.map Grid.ofRows
private theorem box27686_13_gram373_run32_eq : (box27686_13_gram373_run0.bind (run row27686Orientation.signs 5 0x63a996b863b8b398a685)) = box27686_13_gram373_run32 := by decide +kernel

private theorem box27686_13_gram373_run : box27686_13_gram372_left.bind (run row27686Orientation.signs 37 0x63a996b863b8b398a68598a3a98398738573635296a1857153718741a34197318621a94061a5a675a094917497a387a382a3a983a273827352738173a653635287a175a1a471a3713210) = box27686_13_gram373_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63a996b863b8b398a68598a3a98398738573635296a1857153718741a34197318621a94061a5a675a094917497a387a382a3a983a273827352738173a653635287a175a1a471a3713210 box27686_13_gram373_run0_eq (box27686_13_gram373_run32_eq)

def box27686_13_gram373 : Tree 12 := .close 37 0x63a996b863b8b398a68598a3a98398738573635296a1857153718741a34197318621a94061a5a675a094917497a387a382a3a983a273827352738173a653635287a175a1a471a3713210
private theorem box27686_13_gram373_checked : box27686_13_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram372_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram373_run (by decide +kernel)

private def box27686_13_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram372_right.bind (run row27686Orientation.signs 32 0xa651a6906190961060a996b861a5a675917490a3978360527632a0515031a6218621a9409840961061a5917487a382a390a3a9839783a2738273817380736352605284715371a341a041a62161a587a3a273527321735073a653635275a1a471a3713210))).map Grid.toRows)
private def box27686_13_gram374_run0 : Option (Grid 12) := box27686_13_gram374_run0Rows.map Grid.ofRows
private theorem box27686_13_gram374_run0_eq : (box27686_13_gram372_right.bind (run row27686Orientation.signs 32 0xa651a6906190961060a996b861a5a675917490a3978360527632a0515031a6218621a9409840961061a5917487a382a390a3a9839783a2738273817380736352605284715371a341a041a62161a587a3a273527321735073a653635275a1a471a3713210)) = box27686_13_gram374_run0 := by decide +kernel

private def box27686_13_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram374_run0.bind (run row27686Orientation.signs 18 0xa651a6906190961060a996b861a5a675917490a3978360527632a0515031a6218621a940))).map Grid.toRows)
private def box27686_13_gram374_run32 : Option (Grid 12) := box27686_13_gram374_run32Rows.map Grid.ofRows
private theorem box27686_13_gram374_run32_eq : (box27686_13_gram374_run0.bind (run row27686Orientation.signs 18 0xa651a6906190961060a996b861a5a675917490a3978360527632a0515031a6218621a940)) = box27686_13_gram374_run32 := by decide +kernel

private theorem box27686_13_gram374_run : box27686_13_gram372_right.bind (run row27686Orientation.signs 50 0xa651a6906190961060a996b861a5a675917490a3978360527632a0515031a6218621a9409840961061a5917487a382a390a3a9839783a2738273817380736352605284715371a341a041a62161a587a3a273527321735073a653635275a1a471a3713210) = box27686_13_gram374_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa651a6906190961060a996b861a5a675917490a3978360527632a0515031a6218621a9409840961061a5917487a382a390a3a9839783a2738273817380736352605284715371a341a041a62161a587a3a273527321735073a653635275a1a471a3713210 box27686_13_gram374_run0_eq (box27686_13_gram374_run32_eq)

def box27686_13_gram374 : Tree 12 := .close 50 0xa651a6906190961060a996b861a5a675917490a3978360527632a0515031a6218621a9409840961061a5917487a382a390a3a9839783a2738273817380736352605284715371a341a041a62161a587a3a273527321735073a653635275a1a471a3713210
private theorem box27686_13_gram374_checked : box27686_13_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram374_run (by decide +kernel)

def box27686_13_gram372 : Tree 12 := .split 40 0x527321738741321021733210849321739840321075a32173847153716320321075a384938473217380736052983150314031a940321087a352732173a0735073914375a1a471a3715371437170313210 1 10 (125100074796425) box27686_13_gram373 box27686_13_gram374
private theorem box27686_13_gram372_checked : box27686_13_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram371_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram372_run box27686_13_gram372_left_eq box27686_13_gram372_right_eq box27686_13_gram373_checked box27686_13_gram374_checked

private def box27686_13_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram371_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a52173213032108573217376a25371a62121303210a27361525273217342314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_13_gram375_run0 : Option (Grid 12) := box27686_13_gram375_run0Rows.map Grid.ofRows
private theorem box27686_13_gram375_run0_eq : (box27686_13_gram371_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a6212130321061a52173213032108573217376a25371a62121303210a27361525273217342314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210)) = box27686_13_gram375_run0 := by decide +kernel

private def box27686_13_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram375_run0.bind (run row27686Orientation.signs 9 0x61a5a2732173a6212130321061a521732130))).map Grid.toRows)
private def box27686_13_gram375_run32 : Option (Grid 12) := box27686_13_gram375_run32Rows.map Grid.ofRows
private theorem box27686_13_gram375_run32_eq : (box27686_13_gram375_run0.bind (run row27686Orientation.signs 9 0x61a5a2732173a6212130321061a521732130)) = box27686_13_gram375_run32 := by decide +kernel

private theorem box27686_13_gram375_run : box27686_13_gram371_right.bind (run row27686Orientation.signs 41 0x61a5a2732173a6212130321061a52173213032108573217376a25371a62121303210a27361525273217342314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210) = box27686_13_gram375_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x61a5a2732173a6212130321061a52173213032108573217376a25371a62121303210a27361525273217342314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210 box27686_13_gram375_run0_eq (box27686_13_gram375_run32_eq)

private def box27686_13_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram375_run32 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram375_left : Option (Grid 12) := box27686_13_gram375_leftRows.map Grid.ofRows
private theorem box27686_13_gram375_left_eq : splitChild? row27686Orientation.signs box27686_13_gram375_run32 0 0 1 10 (125100074796425) false = box27686_13_gram375_left := by decide +kernel

private def box27686_13_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram375_run32 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram375_right : Option (Grid 12) := box27686_13_gram375_rightRows.map Grid.ofRows
private theorem box27686_13_gram375_right_eq : splitChild? row27686Orientation.signs box27686_13_gram375_run32 0 0 1 10 (125100074796425) true = box27686_13_gram375_right := by decide +kernel

private def box27686_13_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram375_left.bind (run row27686Orientation.signs 32 0x409898b696a5957495a3a693a983978380736352967184715471637153719741a62186217621a940984091402130321084a761a587a382a390a380a38493a983a273827352738173a07380739853954387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_13_gram376_run0 : Option (Grid 12) := box27686_13_gram376_run0Rows.map Grid.ofRows
private theorem box27686_13_gram376_run0_eq : (box27686_13_gram375_left.bind (run row27686Orientation.signs 32 0x409898b696a5957495a3a693a983978380736352967184715471637153719741a62186217621a940984091402130321084a761a587a382a390a380a38493a983a273827352738173a07380739853954387a175a154a1a471a371a621)) = box27686_13_gram376_run0 := by decide +kernel

private def box27686_13_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram376_run0.bind (run row27686Orientation.signs 14 0x409898b696a5957495a3a693a9839783807363529671847154716371))).map Grid.toRows)
private def box27686_13_gram376_run32 : Option (Grid 12) := box27686_13_gram376_run32Rows.map Grid.ofRows
private theorem box27686_13_gram376_run32_eq : (box27686_13_gram376_run0.bind (run row27686Orientation.signs 14 0x409898b696a5957495a3a693a9839783807363529671847154716371)) = box27686_13_gram376_run32 := by decide +kernel

private theorem box27686_13_gram376_run : box27686_13_gram375_left.bind (run row27686Orientation.signs 46 0x409898b696a5957495a3a693a983978380736352967184715471637153719741a62186217621a940984091402130321084a761a587a382a390a380a38493a983a273827352738173a07380739853954387a175a154a1a471a371a621) = box27686_13_gram376_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b696a5957495a3a693a983978380736352967184715471637153719741a62186217621a940984091402130321084a761a587a382a390a380a38493a983a273827352738173a07380739853954387a175a154a1a471a371a621 box27686_13_gram376_run0_eq (box27686_13_gram376_run32_eq)

def box27686_13_gram376 : Tree 12 := .close 46 0x409898b696a5957495a3a693a983978380736352967184715471637153719741a62186217621a940984091402130321084a761a587a382a390a380a38493a983a273827352738173a07380739853954387a175a154a1a471a371a621
private theorem box27686_13_gram376_checked : box27686_13_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram375_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram376_run (by decide +kernel)

private def box27686_13_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram375_right.bind (run row27686Orientation.signs 32 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a05197417621a940984091402130321084a764a561a597a387a375a390a380a38493a98352732173a073807350739853954387a175a154a1a471a3716371a62121303210))).map Grid.toRows)
private def box27686_13_gram377_run0 : Option (Grid 12) := box27686_13_gram377_run0Rows.map Grid.ofRows
private theorem box27686_13_gram377_run0_eq : (box27686_13_gram375_right.bind (run row27686Orientation.signs 32 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a05197417621a940984091402130321084a764a561a597a387a375a390a380a38493a98352732173a073807350739853954387a175a154a1a471a3716371a62121303210)) = box27686_13_gram377_run0 := by decide +kernel

private def box27686_13_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram377_run0.bind (run row27686Orientation.signs 32 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a0519741))).map Grid.toRows)
private def box27686_13_gram377_run32 : Option (Grid 12) := box27686_13_gram377_run32Rows.map Grid.ofRows
private theorem box27686_13_gram377_run32_eq : (box27686_13_gram377_run0.bind (run row27686Orientation.signs 32 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a0519741)) = box27686_13_gram377_run32 := by decide +kernel

private def box27686_13_gram377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram377_run32.bind (run row27686Orientation.signs 8 0x976497a376a3a6936493a98396836492))).map Grid.toRows)
private def box27686_13_gram377_run64 : Option (Grid 12) := box27686_13_gram377_run64Rows.map Grid.ofRows
private theorem box27686_13_gram377_run64_eq : (box27686_13_gram377_run32.bind (run row27686Orientation.signs 8 0x976497a376a3a6936493a98396836492)) = box27686_13_gram377_run64 := by decide +kernel

private theorem box27686_13_gram377_run : box27686_13_gram375_right.bind (run row27686Orientation.signs 72 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a05197417621a940984091402130321084a764a561a597a387a375a390a380a38493a98352732173a073807350739853954387a175a154a1a471a3716371a62121303210) = box27686_13_gram377_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a05197417621a940984091402130321084a764a561a597a387a375a390a380a38493a98352732173a073807350739853954387a175a154a1a471a3716371a62121303210 box27686_13_gram377_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a0519741 box27686_13_gram377_run32_eq (box27686_13_gram377_run64_eq))

def box27686_13_gram377 : Tree 12 := .close 72 0x976497a376a3a6936493a98396836492a3826471637198618261a621862176216321a9409840961086b996b898b686a561a592a3a693a9838573a27382738173635260529671847153714271a05197417621a940984091402130321084a764a561a597a387a375a390a380a38493a98352732173a073807350739853954387a175a154a1a471a3716371a62121303210
private theorem box27686_13_gram377_checked : box27686_13_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram375_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram377_run (by decide +kernel)

def box27686_13_gram375 : Tree 12 := .split 41 0x61a5a2732173a6212130321061a52173213032108573217376a25371a62121303210a27361525273217342314031a94021306320321087a375a32173a073914387a175a1a471a37153714371703121303210 1 10 (125100074796425) box27686_13_gram376 box27686_13_gram377
private theorem box27686_13_gram375_checked : box27686_13_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram371_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram375_run box27686_13_gram375_left_eq box27686_13_gram375_right_eq box27686_13_gram376_checked box27686_13_gram377_checked

def box27686_13_gram371 : Tree 12 := .split 12 0x2130321075a3217353712130321075a32173a37153712130 1 7 (-78657869258932) box27686_13_gram372 box27686_13_gram375
private theorem box27686_13_gram371_checked : box27686_13_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram370_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram371_run box27686_13_gram371_left_eq box27686_13_gram371_right_eq box27686_13_gram372_checked box27686_13_gram375_checked

private theorem box27686_13_gram378_run : box27686_13_gram370_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram370_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram370_right

private def box27686_13_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram370_right 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram378_left : Option (Grid 12) := box27686_13_gram378_leftRows.map Grid.ofRows
private theorem box27686_13_gram378_left_eq : splitChild? row27686Orientation.signs box27686_13_gram370_right 0 0 1 7 (-78657869258932) false = box27686_13_gram378_left := by decide +kernel

private def box27686_13_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram370_right 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram378_right : Option (Grid 12) := box27686_13_gram378_rightRows.map Grid.ofRows
private theorem box27686_13_gram378_right_eq : splitChild? row27686Orientation.signs box27686_13_gram370_right 0 0 1 7 (-78657869258932) true = box27686_13_gram378_right := by decide +kernel

private def box27686_13_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram378_left.bind (run row27686Orientation.signs 25 0x81738741849381738741a9409840849384715371981075a384732173a073807363724031327087a39143a471a37143717031))).map Grid.toRows)
private def box27686_13_gram379_run0 : Option (Grid 12) := box27686_13_gram379_run0Rows.map Grid.ofRows
private theorem box27686_13_gram379_run0_eq : (box27686_13_gram378_left.bind (run row27686Orientation.signs 25 0x81738741849381738741a9409840849384715371981075a384732173a073807363724031327087a39143a471a37143717031)) = box27686_13_gram379_run0 := by decide +kernel

private theorem box27686_13_gram379_run : box27686_13_gram378_left.bind (run row27686Orientation.signs 25 0x81738741849381738741a9409840849384715371981075a384732173a073807363724031327087a39143a471a37143717031) = box27686_13_gram379_run0 :=
  box27686_13_gram379_run0_eq

private def box27686_13_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram379_run0 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram379_left : Option (Grid 12) := box27686_13_gram379_leftRows.map Grid.ofRows
private theorem box27686_13_gram379_left_eq : splitChild? row27686Orientation.signs box27686_13_gram379_run0 0 0 1 10 (125100074796425) false = box27686_13_gram379_left := by decide +kernel

private def box27686_13_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram379_run0 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram379_right : Option (Grid 12) := box27686_13_gram379_rightRows.map Grid.ofRows
private theorem box27686_13_gram379_right_eq : splitChild? row27686Orientation.signs box27686_13_gram379_run0 0 0 1 10 (125100074796425) true = box27686_13_gram379_right := by decide +kernel

private def box27686_13_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram379_left.bind (run row27686Orientation.signs 25 0xa084a073807387a184a180917051a341a490914050a990a4a09495749174a98397838173507387a175a154a1a471a371a341))).map Grid.toRows)
private def box27686_13_gram380_run0 : Option (Grid 12) := box27686_13_gram380_run0Rows.map Grid.ofRows
private theorem box27686_13_gram380_run0_eq : (box27686_13_gram379_left.bind (run row27686Orientation.signs 25 0xa084a073807387a184a180917051a341a490914050a990a4a09495749174a98397838173507387a175a154a1a471a371a341)) = box27686_13_gram380_run0 := by decide +kernel

private theorem box27686_13_gram380_run : box27686_13_gram379_left.bind (run row27686Orientation.signs 25 0xa084a073807387a184a180917051a341a490914050a990a4a09495749174a98397838173507387a175a154a1a471a371a341) = box27686_13_gram380_run0 :=
  box27686_13_gram380_run0_eq

def box27686_13_gram380 : Tree 12 := .close 25 0xa084a073807387a184a180917051a341a490914050a990a4a09495749174a98397838173507387a175a154a1a471a371a341
private theorem box27686_13_gram380_checked : box27686_13_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram379_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram380_run (by decide +kernel)

private def box27686_13_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram379_right.bind (run row27686Orientation.signs 32 0x6431649061906450961063b961a960a996b8b39864a561a5917498a390a3978363526052a0515031a6218621a940984061a587a382a3827352738173a07380735073a6536352847154715371a341a67587a390a3a983a273527375a1a471a341))).map Grid.toRows)
private def box27686_13_gram381_run0 : Option (Grid 12) := box27686_13_gram381_run0Rows.map Grid.ofRows
private theorem box27686_13_gram381_run0_eq : (box27686_13_gram379_right.bind (run row27686Orientation.signs 32 0x6431649061906450961063b961a960a996b8b39864a561a5917498a390a3978363526052a0515031a6218621a940984061a587a382a3827352738173a07380735073a6536352847154715371a341a67587a390a3a983a273527375a1a471a341)) = box27686_13_gram381_run0 := by decide +kernel

private def box27686_13_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram381_run0.bind (run row27686Orientation.signs 16 0x6431649061906450961063b961a960a996b8b39864a561a5917498a390a39783))).map Grid.toRows)
private def box27686_13_gram381_run32 : Option (Grid 12) := box27686_13_gram381_run32Rows.map Grid.ofRows
private theorem box27686_13_gram381_run32_eq : (box27686_13_gram381_run0.bind (run row27686Orientation.signs 16 0x6431649061906450961063b961a960a996b8b39864a561a5917498a390a39783)) = box27686_13_gram381_run32 := by decide +kernel

private theorem box27686_13_gram381_run : box27686_13_gram379_right.bind (run row27686Orientation.signs 48 0x6431649061906450961063b961a960a996b8b39864a561a5917498a390a3978363526052a0515031a6218621a940984061a587a382a3827352738173a07380735073a6536352847154715371a341a67587a390a3a983a273527375a1a471a341) = box27686_13_gram381_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x6431649061906450961063b961a960a996b8b39864a561a5917498a390a3978363526052a0515031a6218621a940984061a587a382a3827352738173a07380735073a6536352847154715371a341a67587a390a3a983a273527375a1a471a341 box27686_13_gram381_run0_eq (box27686_13_gram381_run32_eq)

def box27686_13_gram381 : Tree 12 := .close 48 0x6431649061906450961063b961a960a996b8b39864a561a5917498a390a3978363526052a0515031a6218621a940984061a587a382a3827352738173a07380735073a6536352847154715371a341a67587a390a3a983a273527375a1a471a341
private theorem box27686_13_gram381_checked : box27686_13_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram379_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram381_run (by decide +kernel)

def box27686_13_gram379 : Tree 12 := .split 25 0x81738741849381738741a9409840849384715371981075a384732173a073807363724031327087a39143a471a37143717031 1 10 (125100074796425) box27686_13_gram380 box27686_13_gram381
private theorem box27686_13_gram379_checked : box27686_13_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram378_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram379_run box27686_13_gram379_left_eq box27686_13_gram379_right_eq box27686_13_gram380_checked box27686_13_gram381_checked

private def box27686_13_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram378_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a62132108493a2732173a940984032102173615221303210849384735273217380735371983140312130321087a375a32173a073914387a175a1a471a3715371437170312130))).map Grid.toRows)
private def box27686_13_gram382_run0 : Option (Grid 12) := box27686_13_gram382_run0Rows.map Grid.ofRows
private theorem box27686_13_gram382_run0_eq : (box27686_13_gram378_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a62132108493a2732173a940984032102173615221303210849384735273217380735371983140312130321087a375a32173a073914387a175a1a471a3715371437170312130)) = box27686_13_gram382_run0 := by decide +kernel

private def box27686_13_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram382_run0.bind (run row27686Orientation.signs 20 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a62132108493))).map Grid.toRows)
private def box27686_13_gram382_run32 : Option (Grid 12) := box27686_13_gram382_run32Rows.map Grid.ofRows
private theorem box27686_13_gram382_run32_eq : (box27686_13_gram382_run0.bind (run row27686Orientation.signs 20 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a62132108493)) = box27686_13_gram382_run32 := by decide +kernel

private theorem box27686_13_gram382_run : box27686_13_gram378_right.bind (run row27686Orientation.signs 52 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a62132108493a2732173a940984032102173615221303210849384735273217380735371983140312130321087a375a32173a073914387a175a1a471a3715371437170312130) = box27686_13_gram382_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a62132108493a2732173a940984032102173615221303210849384735273217380735371983140312130321087a375a32173a073914387a175a1a471a3715371437170312130 box27686_13_gram382_run0_eq (box27686_13_gram382_run32_eq)

private def box27686_13_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram382_run32 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram382_left : Option (Grid 12) := box27686_13_gram382_leftRows.map Grid.ofRows
private theorem box27686_13_gram382_left_eq : splitChild? row27686Orientation.signs box27686_13_gram382_run32 0 0 1 10 (125100074796425) false = box27686_13_gram382_left := by decide +kernel

private def box27686_13_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram382_run32 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram382_right : Option (Grid 12) := box27686_13_gram382_rightRows.map Grid.ofRows
private theorem box27686_13_gram382_right_eq : splitChild? row27686Orientation.signs box27686_13_gram382_run32 0 0 1 10 (125100074796425) true = box27686_13_gram382_right := by decide +kernel

private def box27686_13_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram382_left.bind (run row27686Orientation.signs 32 0x409898b696a5a685957495a3a98397839873857380739671857184715471537197418621a9409840914084a761a597a387a382a390a380a3a9838273765375a1a471a371a621))).map Grid.toRows)
private def box27686_13_gram383_run0 : Option (Grid 12) := box27686_13_gram383_run0Rows.map Grid.ofRows
private theorem box27686_13_gram383_run0_eq : (box27686_13_gram382_left.bind (run row27686Orientation.signs 32 0x409898b696a5a685957495a3a98397839873857380739671857184715471537197418621a9409840914084a761a597a387a382a390a380a3a9838273765375a1a471a371a621)) = box27686_13_gram383_run0 := by decide +kernel

private def box27686_13_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram383_run0.bind (run row27686Orientation.signs 3 0x409898b696a5))).map Grid.toRows)
private def box27686_13_gram383_run32 : Option (Grid 12) := box27686_13_gram383_run32Rows.map Grid.ofRows
private theorem box27686_13_gram383_run32_eq : (box27686_13_gram383_run0.bind (run row27686Orientation.signs 3 0x409898b696a5)) = box27686_13_gram383_run32 := by decide +kernel

private theorem box27686_13_gram383_run : box27686_13_gram382_left.bind (run row27686Orientation.signs 35 0x409898b696a5a685957495a3a98397839873857380739671857184715471537197418621a9409840914084a761a597a387a382a390a380a3a9838273765375a1a471a371a621) = box27686_13_gram383_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b696a5a685957495a3a98397839873857380739671857184715471537197418621a9409840914084a761a597a387a382a390a380a3a9838273765375a1a471a371a621 box27686_13_gram383_run0_eq (box27686_13_gram383_run32_eq)

def box27686_13_gram383 : Tree 12 := .close 35 0x409898b696a5a685957495a3a98397839873857380739671857184715471537197418621a9409840914084a761a597a387a382a390a380a3a9838273765375a1a471a371a621
private theorem box27686_13_gram383_checked : box27686_13_gram383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram382_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram383_run (by decide +kernel)

private def box27686_13_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram382_right.bind (run row27686Orientation.signs 32 0x409898b68073967184717051974180415031862176219840914086b996b861a587a382a390a38493a9839783a273827381732173807387a1967184715371a0519741a341a6218621a94098409140321084a761a597a387a390a380a3a983a273827381732173a0738073507376a287a175a1a471a371a6213210))).map Grid.toRows)
private def box27686_13_gram384_run0 : Option (Grid 12) := box27686_13_gram384_run0Rows.map Grid.ofRows
private theorem box27686_13_gram384_run0_eq : (box27686_13_gram382_right.bind (run row27686Orientation.signs 32 0x409898b68073967184717051974180415031862176219840914086b996b861a587a382a390a38493a9839783a273827381732173807387a1967184715371a0519741a341a6218621a94098409140321084a761a597a387a390a380a3a983a273827381732173a0738073507376a287a175a1a471a371a6213210)) = box27686_13_gram384_run0 := by decide +kernel

private def box27686_13_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram384_run0.bind (run row27686Orientation.signs 29 0x409898b68073967184717051974180415031862176219840914086b996b861a587a382a390a38493a9839783a273827381732173807387a19671))).map Grid.toRows)
private def box27686_13_gram384_run32 : Option (Grid 12) := box27686_13_gram384_run32Rows.map Grid.ofRows
private theorem box27686_13_gram384_run32_eq : (box27686_13_gram384_run0.bind (run row27686Orientation.signs 29 0x409898b68073967184717051974180415031862176219840914086b996b861a587a382a390a38493a9839783a273827381732173807387a19671)) = box27686_13_gram384_run32 := by decide +kernel

private theorem box27686_13_gram384_run : box27686_13_gram382_right.bind (run row27686Orientation.signs 61 0x409898b68073967184717051974180415031862176219840914086b996b861a587a382a390a38493a9839783a273827381732173807387a1967184715371a0519741a341a6218621a94098409140321084a761a597a387a390a380a3a983a273827381732173a0738073507376a287a175a1a471a371a6213210) = box27686_13_gram384_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409898b68073967184717051974180415031862176219840914086b996b861a587a382a390a38493a9839783a273827381732173807387a1967184715371a0519741a341a6218621a94098409140321084a761a597a387a390a380a3a983a273827381732173a0738073507376a287a175a1a471a371a6213210 box27686_13_gram384_run0_eq (box27686_13_gram384_run32_eq)

def box27686_13_gram384 : Tree 12 := .close 61 0x409898b68073967184717051974180415031862176219840914086b996b861a587a382a390a38493a9839783a273827381732173807387a1967184715371a0519741a341a6218621a94098409140321084a761a597a387a390a380a3a983a273827381732173a0738073507376a287a175a1a471a371a6213210
private theorem box27686_13_gram384_checked : box27686_13_gram384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram382_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram384_run (by decide +kernel)

def box27686_13_gram382 : Tree 12 := .split 52 0x61a5a2732173a621321061a5a2732173a621321061a52173a621321061a5a2732173a62132108493a2732173a940984032102173615221303210849384735273217380735371983140312130321087a375a32173a073914387a175a1a471a3715371437170312130 1 10 (125100074796425) box27686_13_gram383 box27686_13_gram384
private theorem box27686_13_gram382_checked : box27686_13_gram382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram378_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram382_run box27686_13_gram382_left_eq box27686_13_gram382_right_eq box27686_13_gram383_checked box27686_13_gram384_checked

def box27686_13_gram378 : Tree 12 := .split 0 0x0 1 7 (-78657869258932) box27686_13_gram379 box27686_13_gram382
private theorem box27686_13_gram378_checked : box27686_13_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram370_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram378_run box27686_13_gram378_left_eq box27686_13_gram378_right_eq box27686_13_gram379_checked box27686_13_gram382_checked

def box27686_13_gram370 : Tree 12 := .split 2 0xa9419230 3 7 (2716152159483) box27686_13_gram371 box27686_13_gram378
theorem box27686_13_gram370_checked : box27686_13_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram369_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram370_run box27686_13_gram370_left_eq box27686_13_gram370_right_eq box27686_13_gram371_checked box27686_13_gram378_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

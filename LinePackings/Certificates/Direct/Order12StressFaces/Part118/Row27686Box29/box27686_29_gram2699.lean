module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2699_run : box27686_29_gram2698_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2698_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2698_left

private def box27686_29_gram2699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2698_left 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram2699_left : Option (Grid 12) := box27686_29_gram2699_leftRows.map Grid.ofRows
private theorem box27686_29_gram2699_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2698_left 0 0 1 7 (-95511602917857) false = box27686_29_gram2699_left := by decide +kernel

private def box27686_29_gram2699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2698_left 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram2699_right : Option (Grid 12) := box27686_29_gram2699_rightRows.map Grid.ofRows
private theorem box27686_29_gram2699_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2698_left 0 0 1 7 (-95511602917857) true = box27686_29_gram2699_right := by decide +kernel

private def box27686_29_gram2700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2699_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_29_gram2700_run0 : Option (Grid 12) := box27686_29_gram2700_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2700_run0_eq : (box27686_29_gram2699_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_29_gram2700_run0 := by decide +kernel

private theorem box27686_29_gram2700_run : box27686_29_gram2699_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_29_gram2700_run0 :=
  box27686_29_gram2700_run0_eq

def box27686_29_gram2700 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_29_gram2700_checked : box27686_29_gram2700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2699_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2700_run (by decide +kernel)

private def box27686_29_gram2701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2699_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram2701_run0 : Option (Grid 12) := box27686_29_gram2701_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2701_run0_eq : (box27686_29_gram2699_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram2701_run0 := by decide +kernel

private theorem box27686_29_gram2701_run : box27686_29_gram2699_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram2701_run0 :=
  box27686_29_gram2701_run0_eq

private def box27686_29_gram2701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2701_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram2701_left : Option (Grid 12) := box27686_29_gram2701_leftRows.map Grid.ofRows
private theorem box27686_29_gram2701_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2701_run0 0 0 3 7 (80115272322727) false = box27686_29_gram2701_left := by decide +kernel

private def box27686_29_gram2701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2701_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram2701_right : Option (Grid 12) := box27686_29_gram2701_rightRows.map Grid.ofRows
private theorem box27686_29_gram2701_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2701_run0 0 0 3 7 (80115272322727) true = box27686_29_gram2701_right := by decide +kernel

private def box27686_29_gram2702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2701_left.bind (run row27686Orientation.signs 2 0x97419173))).map Grid.toRows)
private def box27686_29_gram2702_run0 : Option (Grid 12) := box27686_29_gram2702_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2702_run0_eq : (box27686_29_gram2701_left.bind (run row27686Orientation.signs 2 0x97419173)) = box27686_29_gram2702_run0 := by decide +kernel

private theorem box27686_29_gram2702_run : box27686_29_gram2701_left.bind (run row27686Orientation.signs 2 0x97419173) = box27686_29_gram2702_run0 :=
  box27686_29_gram2702_run0_eq

private def box27686_29_gram2702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2702_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2702_left : Option (Grid 12) := box27686_29_gram2702_leftRows.map Grid.ofRows
private theorem box27686_29_gram2702_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2702_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2702_left := by decide +kernel

private def box27686_29_gram2702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2702_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2702_right : Option (Grid 12) := box27686_29_gram2702_rightRows.map Grid.ofRows
private theorem box27686_29_gram2702_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2702_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2702_right := by decide +kernel

private def box27686_29_gram2703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2702_left.bind (run row27686Orientation.signs 3 0xa05150737051))).map Grid.toRows)
private def box27686_29_gram2703_run0 : Option (Grid 12) := box27686_29_gram2703_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2703_run0_eq : (box27686_29_gram2702_left.bind (run row27686Orientation.signs 3 0xa05150737051)) = box27686_29_gram2703_run0 := by decide +kernel

private theorem box27686_29_gram2703_run : box27686_29_gram2702_left.bind (run row27686Orientation.signs 3 0xa05150737051) = box27686_29_gram2703_run0 :=
  box27686_29_gram2703_run0_eq

private def box27686_29_gram2703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2703_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2703_left : Option (Grid 12) := box27686_29_gram2703_leftRows.map Grid.ofRows
private theorem box27686_29_gram2703_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2703_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2703_left := by decide +kernel

private def box27686_29_gram2703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2703_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2703_right : Option (Grid 12) := box27686_29_gram2703_rightRows.map Grid.ofRows
private theorem box27686_29_gram2703_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2703_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2703_right := by decide +kernel

private def box27686_29_gram2704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2703_left.bind (run row27686Orientation.signs 32 0x87318190981090a8917490749783807387a18731819391739174978387a187a0819380739143435198a0a940984087a3a07380735471a341403184a787a3917375a1a471a371437175317031))).map Grid.toRows)
private def box27686_29_gram2704_run0 : Option (Grid 12) := box27686_29_gram2704_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2704_run0_eq : (box27686_29_gram2703_left.bind (run row27686Orientation.signs 32 0x87318190981090a8917490749783807387a18731819391739174978387a187a0819380739143435198a0a940984087a3a07380735471a341403184a787a3917375a1a471a371437175317031)) = box27686_29_gram2704_run0 := by decide +kernel

private def box27686_29_gram2704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2704_run0.bind (run row27686Orientation.signs 6 0x87318190981090a891749074))).map Grid.toRows)
private def box27686_29_gram2704_run32 : Option (Grid 12) := box27686_29_gram2704_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2704_run32_eq : (box27686_29_gram2704_run0.bind (run row27686Orientation.signs 6 0x87318190981090a891749074)) = box27686_29_gram2704_run32 := by decide +kernel

private theorem box27686_29_gram2704_run : box27686_29_gram2703_left.bind (run row27686Orientation.signs 38 0x87318190981090a8917490749783807387a18731819391739174978387a187a0819380739143435198a0a940984087a3a07380735471a341403184a787a3917375a1a471a371437175317031) = box27686_29_gram2704_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x87318190981090a8917490749783807387a18731819391739174978387a187a0819380739143435198a0a940984087a3a07380735471a341403184a787a3917375a1a471a371437175317031 box27686_29_gram2704_run0_eq (box27686_29_gram2704_run32_eq)

def box27686_29_gram2704 : Tree 12 := .close 38 0x87318190981090a8917490749783807387a18731819391739174978387a187a0819380739143435198a0a940984087a3a07380735471a341403184a787a3917375a1a471a371437175317031
private theorem box27686_29_gram2704_checked : box27686_29_gram2704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2703_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2704_run (by decide +kernel)

private def box27686_29_gram2705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2703_right.bind (run row27686Orientation.signs 18 0x87a198408493819398a084a0a9408073403187a3a073914375a184a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram2705_run0 : Option (Grid 12) := box27686_29_gram2705_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2705_run0_eq : (box27686_29_gram2703_right.bind (run row27686Orientation.signs 18 0x87a198408493819398a084a0a9408073403187a3a073914375a184a1a471a37143717031)) = box27686_29_gram2705_run0 := by decide +kernel

private theorem box27686_29_gram2705_run : box27686_29_gram2703_right.bind (run row27686Orientation.signs 18 0x87a198408493819398a084a0a9408073403187a3a073914375a184a1a471a37143717031) = box27686_29_gram2705_run0 :=
  box27686_29_gram2705_run0_eq

private def box27686_29_gram2705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2705_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2705_left : Option (Grid 12) := box27686_29_gram2705_leftRows.map Grid.ofRows
private theorem box27686_29_gram2705_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2705_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2705_left := by decide +kernel

private def box27686_29_gram2705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2705_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2705_right : Option (Grid 12) := box27686_29_gram2705_rightRows.map Grid.ofRows
private theorem box27686_29_gram2705_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2705_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2705_right := by decide +kernel

private def box27686_29_gram2706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2705_left.bind (run row27686Orientation.signs 32 0xb0626052b28182718731b198b09852b6b26581939873b5739173b562b781b2818741973190318490b398b198b1849174b7939783b18398738273807387a184a1874190319740b3988193917391749783b083987352732173904387a15031403184a0327097408493819380739143537143717031))).map Grid.toRows)
private def box27686_29_gram2706_run0 : Option (Grid 12) := box27686_29_gram2706_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2706_run0_eq : (box27686_29_gram2705_left.bind (run row27686Orientation.signs 32 0xb0626052b28182718731b198b09852b6b26581939873b5739173b562b781b2818741973190318490b398b198b1849174b7939783b18398738273807387a184a1874190319740b3988193917391749783b083987352732173904387a15031403184a0327097408493819380739143537143717031)) = box27686_29_gram2706_run0 := by decide +kernel

private def box27686_29_gram2706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2706_run0.bind (run row27686Orientation.signs 26 0xb0626052b28182718731b198b09852b6b26581939873b5739173b562b781b2818741973190318490b398b198b1849174b7939783))).map Grid.toRows)
private def box27686_29_gram2706_run32 : Option (Grid 12) := box27686_29_gram2706_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2706_run32_eq : (box27686_29_gram2706_run0.bind (run row27686Orientation.signs 26 0xb0626052b28182718731b198b09852b6b26581939873b5739173b562b781b2818741973190318490b398b198b1849174b7939783)) = box27686_29_gram2706_run32 := by decide +kernel

private theorem box27686_29_gram2706_run : box27686_29_gram2705_left.bind (run row27686Orientation.signs 58 0xb0626052b28182718731b198b09852b6b26581939873b5739173b562b781b2818741973190318490b398b198b1849174b7939783b18398738273807387a184a1874190319740b3988193917391749783b083987352732173904387a15031403184a0327097408493819380739143537143717031) = box27686_29_gram2706_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb0626052b28182718731b198b09852b6b26581939873b5739173b562b781b2818741973190318490b398b198b1849174b7939783b18398738273807387a184a1874190319740b3988193917391749783b083987352732173904387a15031403184a0327097408493819380739143537143717031 box27686_29_gram2706_run0_eq (box27686_29_gram2706_run32_eq)

def box27686_29_gram2706 : Tree 12 := .close 58 0xb0626052b28182718731b198b09852b6b26581939873b5739173b562b781b2818741973190318490b398b198b1849174b7939783b18398738273807387a184a1874190319740b3988193917391749783b083987352732173904387a15031403184a0327097408493819380739143537143717031
private theorem box27686_29_gram2706_checked : box27686_29_gram2706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2705_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2706_run (by decide +kernel)

private def box27686_29_gram2707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2705_right.bind (run row27686Orientation.signs 32 0x87a187317194819397839873917387a18741973191748193978387a1917481939783917387a1917481939783917387a1874184a0849381939783a07380739143a37143717031))).map Grid.toRows)
private def box27686_29_gram2707_run0 : Option (Grid 12) := box27686_29_gram2707_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2707_run0_eq : (box27686_29_gram2705_right.bind (run row27686Orientation.signs 32 0x87a187317194819397839873917387a18741973191748193978387a1917481939783917387a1917481939783917387a1874184a0849381939783a07380739143a37143717031)) = box27686_29_gram2707_run0 := by decide +kernel

private def box27686_29_gram2707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2707_run0.bind (run row27686Orientation.signs 3 0x87a187317194))).map Grid.toRows)
private def box27686_29_gram2707_run32 : Option (Grid 12) := box27686_29_gram2707_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2707_run32_eq : (box27686_29_gram2707_run0.bind (run row27686Orientation.signs 3 0x87a187317194)) = box27686_29_gram2707_run32 := by decide +kernel

private theorem box27686_29_gram2707_run : box27686_29_gram2705_right.bind (run row27686Orientation.signs 35 0x87a187317194819397839873917387a18741973191748193978387a1917481939783917387a1917481939783917387a1874184a0849381939783a07380739143a37143717031) = box27686_29_gram2707_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87a187317194819397839873917387a18741973191748193978387a1917481939783917387a1917481939783917387a1874184a0849381939783a07380739143a37143717031 box27686_29_gram2707_run0_eq (box27686_29_gram2707_run32_eq)

def box27686_29_gram2707 : Tree 12 := .close 35 0x87a187317194819397839873917387a18741973191748193978387a1917481939783917387a1917481939783917387a1874184a0849381939783a07380739143a37143717031
private theorem box27686_29_gram2707_checked : box27686_29_gram2707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2705_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2707_run (by decide +kernel)

def box27686_29_gram2705 : Tree 12 := .split 18 0x87a198408493819398a084a0a9408073403187a3a073914375a184a1a471a37143717031 3 7 (74241901894555) box27686_29_gram2706 box27686_29_gram2707
private theorem box27686_29_gram2705_checked : box27686_29_gram2705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2703_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2705_run box27686_29_gram2705_left_eq box27686_29_gram2705_right_eq box27686_29_gram2706_checked box27686_29_gram2707_checked

def box27686_29_gram2703 : Tree 12 := .split 3 0xa05150737051 1 7 (-84480856542188) box27686_29_gram2704 box27686_29_gram2705
private theorem box27686_29_gram2703_checked : box27686_29_gram2703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2702_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2703_run box27686_29_gram2703_left_eq box27686_29_gram2703_right_eq box27686_29_gram2704_checked box27686_29_gram2705_checked

private def box27686_29_gram2708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2702_right.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_29_gram2708_run0 : Option (Grid 12) := box27686_29_gram2708_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2708_run0_eq : (box27686_29_gram2702_right.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_29_gram2708_run0 := by decide +kernel

private theorem box27686_29_gram2708_run : box27686_29_gram2702_right.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_29_gram2708_run0 :=
  box27686_29_gram2708_run0_eq

private def box27686_29_gram2708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2708_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2708_left : Option (Grid 12) := box27686_29_gram2708_leftRows.map Grid.ofRows
private theorem box27686_29_gram2708_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2708_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2708_left := by decide +kernel

private def box27686_29_gram2708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2708_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2708_right : Option (Grid 12) := box27686_29_gram2708_rightRows.map Grid.ofRows
private theorem box27686_29_gram2708_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2708_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2708_right := by decide +kernel

private def box27686_29_gram2709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2708_left.bind (run row27686Orientation.signs 32 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a375765375a1a47154716371537143713271705175317031))).map Grid.toRows)
private def box27686_29_gram2709_run0 : Option (Grid 12) := box27686_29_gram2709_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2709_run0_eq : (box27686_29_gram2708_left.bind (run row27686Orientation.signs 32 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a375765375a1a47154716371537143713271705175317031)) = box27686_29_gram2709_run0 := by decide +kernel

private def box27686_29_gram2709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2709_run0.bind (run row27686Orientation.signs 32 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270))).map Grid.toRows)
private def box27686_29_gram2709_run32 : Option (Grid 12) := box27686_29_gram2709_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2709_run32_eq : (box27686_29_gram2709_run0.bind (run row27686Orientation.signs 32 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270)) = box27686_29_gram2709_run32 := by decide +kernel

private def box27686_29_gram2709_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2709_run32.bind (run row27686Orientation.signs 15 0x409898b6807396718621762187a084a082a0984086b996b861a596758273))).map Grid.toRows)
private def box27686_29_gram2709_run64 : Option (Grid 12) := box27686_29_gram2709_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2709_run64_eq : (box27686_29_gram2709_run32.bind (run row27686Orientation.signs 15 0x409898b6807396718621762187a084a082a0984086b996b861a596758273)) = box27686_29_gram2709_run64 := by decide +kernel

private theorem box27686_29_gram2709_run : box27686_29_gram2708_left.bind (run row27686Orientation.signs 79 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a375765375a1a47154716371537143713271705175317031) = box27686_29_gram2709_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a375765375a1a47154716371537143713271705175317031 box27686_29_gram2709_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270 box27686_29_gram2709_run32_eq (box27686_29_gram2709_run64_eq))

def box27686_29_gram2709 : Tree 12 := .close 79 0x409898b6807396718621762187a084a082a0984086b996b861a5967582738073984396718741a6218621762187a084a082a0974061758273807387414031762187a084a02130849381939873a27380739543615276329571a35198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a375765375a1a47154716371537143713271705175317031
private theorem box27686_29_gram2709_checked : box27686_29_gram2709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2708_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2709_run (by decide +kernel)

private def box27686_29_gram2710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2708_right.bind (run row27686Orientation.signs 18 0x76536372a0513270984070515031403184a787a3807375a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram2710_run0 : Option (Grid 12) := box27686_29_gram2710_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2710_run0_eq : (box27686_29_gram2708_right.bind (run row27686Orientation.signs 18 0x76536372a0513270984070515031403184a787a3807375a1a471a3716371537143717031)) = box27686_29_gram2710_run0 := by decide +kernel

private theorem box27686_29_gram2710_run : box27686_29_gram2708_right.bind (run row27686Orientation.signs 18 0x76536372a0513270984070515031403184a787a3807375a1a471a3716371537143717031) = box27686_29_gram2710_run0 :=
  box27686_29_gram2710_run0_eq

private def box27686_29_gram2710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2710_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2710_left : Option (Grid 12) := box27686_29_gram2710_leftRows.map Grid.ofRows
private theorem box27686_29_gram2710_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2710_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2710_left := by decide +kernel

private def box27686_29_gram2710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2710_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2710_right : Option (Grid 12) := box27686_29_gram2710_rightRows.map Grid.ofRows
private theorem box27686_29_gram2710_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2710_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2710_right := by decide +kernel

private def box27686_29_gram2711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2710_left.bind (run row27686Orientation.signs 18 0x8193987398a0a940974021738073914350314031327043a787a36372a371537143717031))).map Grid.toRows)
private def box27686_29_gram2711_run0 : Option (Grid 12) := box27686_29_gram2711_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2711_run0_eq : (box27686_29_gram2710_left.bind (run row27686Orientation.signs 18 0x8193987398a0a940974021738073914350314031327043a787a36372a371537143717031)) = box27686_29_gram2711_run0 := by decide +kernel

private theorem box27686_29_gram2711_run : box27686_29_gram2710_left.bind (run row27686Orientation.signs 18 0x8193987398a0a940974021738073914350314031327043a787a36372a371537143717031) = box27686_29_gram2711_run0 :=
  box27686_29_gram2711_run0_eq

private def box27686_29_gram2711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2711_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2711_left : Option (Grid 12) := box27686_29_gram2711_leftRows.map Grid.ofRows
private theorem box27686_29_gram2711_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2711_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2711_left := by decide +kernel

private def box27686_29_gram2711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2711_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2711_right : Option (Grid 12) := box27686_29_gram2711_rightRows.map Grid.ofRows
private theorem box27686_29_gram2711_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2711_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2711_right := by decide +kernel

private def box27686_29_gram2712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2711_left.bind (run row27686Orientation.signs 32 0x98b6967598a38621762121a0a94086b996b861a598a396a397838273635287a1a0515031a6218621a94086b961a598a396a381935273a6537653984395439143904363529571537184a021a0a94043a7a675a983a27382735273807387a175a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2712_run0 : Option (Grid 12) := box27686_29_gram2712_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2712_run0_eq : (box27686_29_gram2711_left.bind (run row27686Orientation.signs 32 0x98b6967598a38621762121a0a94086b996b861a598a396a397838273635287a1a0515031a6218621a94086b961a598a396a381935273a6537653984395439143904363529571537184a021a0a94043a7a675a983a27382735273807387a175a154a182a1a471a371a051)) = box27686_29_gram2712_run0 := by decide +kernel

private def box27686_29_gram2712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2712_run0.bind (run row27686Orientation.signs 21 0x98b6967598a38621762121a0a94086b996b861a598a396a397838273635287a1a0515031a6218621a940))).map Grid.toRows)
private def box27686_29_gram2712_run32 : Option (Grid 12) := box27686_29_gram2712_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2712_run32_eq : (box27686_29_gram2712_run0.bind (run row27686Orientation.signs 21 0x98b6967598a38621762121a0a94086b996b861a598a396a397838273635287a1a0515031a6218621a940)) = box27686_29_gram2712_run32 := by decide +kernel

private theorem box27686_29_gram2712_run : box27686_29_gram2711_left.bind (run row27686Orientation.signs 53 0x98b6967598a38621762121a0a94086b996b861a598a396a397838273635287a1a0515031a6218621a94086b961a598a396a381935273a6537653984395439143904363529571537184a021a0a94043a7a675a983a27382735273807387a175a154a182a1a471a371a051) = box27686_29_gram2712_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b6967598a38621762121a0a94086b996b861a598a396a397838273635287a1a0515031a6218621a94086b961a598a396a381935273a6537653984395439143904363529571537184a021a0a94043a7a675a983a27382735273807387a175a154a182a1a471a371a051 box27686_29_gram2712_run0_eq (box27686_29_gram2712_run32_eq)

def box27686_29_gram2712 : Tree 12 := .close 53 0x98b6967598a38621762121a0a94086b996b861a598a396a397838273635287a1a0515031a6218621a94086b961a598a396a381935273a6537653984395439143904363529571537184a021a0a94043a7a675a983a27382735273807387a175a154a182a1a471a371a051
private theorem box27686_29_gram2712_checked : box27686_29_gram2712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2711_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2712_run (by decide +kernel)

private def box27686_29_gram2713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2711_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a34150314031a62121a03270a940974043a761a58193a2735273a073a653765391439043635253717051a341403143a7a67587a3527375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2713_run0 : Option (Grid 12) := box27686_29_gram2713_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2713_run0_eq : (box27686_29_gram2711_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a34150314031a62121a03270a940974043a761a58193a2735273a073a653765391439043635253717051a341403143a7a67587a3527375a154a182a1a471a371a051)) = box27686_29_gram2713_run0 := by decide +kernel

private def box27686_29_gram2713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2713_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a341))).map Grid.toRows)
private def box27686_29_gram2713_run32 : Option (Grid 12) := box27686_29_gram2713_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2713_run32_eq : (box27686_29_gram2713_run0.bind (run row27686Orientation.signs 32 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a341)) = box27686_29_gram2713_run32 := by decide +kernel

private def box27686_29_gram2713_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2713_run32.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_29_gram2713_run64 : Option (Grid 12) := box27686_29_gram2713_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2713_run64_eq : (box27686_29_gram2713_run32.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_29_gram2713_run64 := by decide +kernel

private theorem box27686_29_gram2713_run : box27686_29_gram2711_right.bind (run row27686Orientation.signs 67 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a34150314031a62121a03270a940974043a761a58193a2735273a073a653765391439043635253717051a341403143a7a67587a3527375a154a182a1a471a371a051) = box27686_29_gram2713_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a34150314031a62121a03270a940974043a761a58193a2735273a073a653765391439043635253717051a341403143a7a67587a3527375a154a182a1a471a371a051 box27686_29_gram2713_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a341 box27686_29_gram2713_run32_eq (box27686_29_gram2713_run64_eq))

def box27686_29_gram2713 : Tree 12 := .close 67 0x862186b996b898b661a596758193827398439543914387a195715431a6218621762184a021a0974086b943a761a596a381939873a2738273807391439043635287a1a051a34150314031a62121a03270a940974043a761a58193a2735273a073a653765391439043635253717051a341403143a7a67587a3527375a154a182a1a471a371a051
private theorem box27686_29_gram2713_checked : box27686_29_gram2713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2711_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2713_run (by decide +kernel)

def box27686_29_gram2711 : Tree 12 := .split 18 0x8193987398a0a940974021738073914350314031327043a787a36372a371537143717031 1 10 (136203488554297) box27686_29_gram2712 box27686_29_gram2713
private theorem box27686_29_gram2711_checked : box27686_29_gram2711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2710_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2711_run box27686_29_gram2711_left_eq box27686_29_gram2711_right_eq box27686_29_gram2712_checked box27686_29_gram2713_checked

private def box27686_29_gram2714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2710_right.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273527380737653954391439043635295719531543140313270a9409840974084a743a787a384935273a0738073914363725471a371637153713271705175317031))).map Grid.toRows)
private def box27686_29_gram2714_run0 : Option (Grid 12) := box27686_29_gram2714_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2714_run0_eq : (box27686_29_gram2710_right.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273527380737653954391439043635295719531543140313270a9409840974084a743a787a384935273a0738073914363725471a371637153713271705175317031)) = box27686_29_gram2714_run0 := by decide +kernel

private def box27686_29_gram2714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2714_run0.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273))).map Grid.toRows)
private def box27686_29_gram2714_run32 : Option (Grid 12) := box27686_29_gram2714_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2714_run32_eq : (box27686_29_gram2714_run0.bind (run row27686Orientation.signs 32 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273)) = box27686_29_gram2714_run32 := by decide +kernel

private def box27686_29_gram2714_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2714_run32.bind (run row27686Orientation.signs 14 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a5))).map Grid.toRows)
private def box27686_29_gram2714_run64 : Option (Grid 12) := box27686_29_gram2714_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2714_run64_eq : (box27686_29_gram2714_run32.bind (run row27686Orientation.signs 14 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a5)) = box27686_29_gram2714_run64 := by decide +kernel

private theorem box27686_29_gram2714_run : box27686_29_gram2710_right.bind (run row27686Orientation.signs 78 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273527380737653954391439043635295719531543140313270a9409840974084a743a787a384935273a0738073914363725471a371637153713271705175317031) = box27686_29_gram2714_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273527380737653954391439043635295719531543140313270a9409840974084a743a787a384935273a0738073914363725471a371637153713271705175317031 box27686_29_gram2714_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273 box27686_29_gram2714_run32_eq (box27686_29_gram2714_run64_eq))

def box27686_29_gram2714 : Tree 12 := .close 78 0x529696a595a392a3a693a9839283a273a382826186b996b898b661a563759671a6218621762186b996b861a596718261a6218621762186b99675617596717621617576219840819361527632957198a084a082a0974021308493a273527380737653954391439043635295719531543140313270a9409840974084a743a787a384935273a0738073914363725471a371637153713271705175317031
private theorem box27686_29_gram2714_checked : box27686_29_gram2714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2710_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2714_run (by decide +kernel)

def box27686_29_gram2710 : Tree 12 := .split 18 0x76536372a0513270984070515031403184a787a3807375a1a471a3716371537143717031 3 7 (74241901894555) box27686_29_gram2711 box27686_29_gram2714
private theorem box27686_29_gram2710_checked : box27686_29_gram2710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2708_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2710_run box27686_29_gram2710_left_eq box27686_29_gram2710_right_eq box27686_29_gram2711_checked box27686_29_gram2714_checked

def box27686_29_gram2708 : Tree 12 := .split 3 0x5073705175a1 1 7 (-84480856542188) box27686_29_gram2709 box27686_29_gram2710
private theorem box27686_29_gram2708_checked : box27686_29_gram2708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2702_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2708_run box27686_29_gram2708_left_eq box27686_29_gram2708_right_eq box27686_29_gram2709_checked box27686_29_gram2710_checked

def box27686_29_gram2702 : Tree 12 := .split 2 0x97419173 1 10 (130578416770589) box27686_29_gram2703 box27686_29_gram2708
private theorem box27686_29_gram2702_checked : box27686_29_gram2702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2701_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2702_run box27686_29_gram2702_left_eq box27686_29_gram2702_right_eq box27686_29_gram2703_checked box27686_29_gram2708_checked

private def box27686_29_gram2715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2701_right.bind (run row27686Orientation.signs 7 0x3210217350733271705197317531))).map Grid.toRows)
private def box27686_29_gram2715_run0 : Option (Grid 12) := box27686_29_gram2715_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2715_run0_eq : (box27686_29_gram2701_right.bind (run row27686Orientation.signs 7 0x3210217350733271705197317531)) = box27686_29_gram2715_run0 := by decide +kernel

private theorem box27686_29_gram2715_run : box27686_29_gram2701_right.bind (run row27686Orientation.signs 7 0x3210217350733271705197317531) = box27686_29_gram2715_run0 :=
  box27686_29_gram2715_run0_eq

private def box27686_29_gram2715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2715_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2715_left : Option (Grid 12) := box27686_29_gram2715_leftRows.map Grid.ofRows
private theorem box27686_29_gram2715_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2715_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2715_left := by decide +kernel

private def box27686_29_gram2715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2715_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2715_right : Option (Grid 12) := box27686_29_gram2715_rightRows.map Grid.ofRows
private theorem box27686_29_gram2715_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2715_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2715_right := by decide +kernel

private def box27686_29_gram2716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2715_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_29_gram2716_run0 : Option (Grid 12) := box27686_29_gram2716_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2716_run0_eq : (box27686_29_gram2715_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_29_gram2716_run0 := by decide +kernel

private theorem box27686_29_gram2716_run : box27686_29_gram2715_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_29_gram2716_run0 :=
  box27686_29_gram2716_run0_eq

private def box27686_29_gram2716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2716_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2716_left : Option (Grid 12) := box27686_29_gram2716_leftRows.map Grid.ofRows
private theorem box27686_29_gram2716_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2716_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2716_left := by decide +kernel

private def box27686_29_gram2716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2716_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2716_right : Option (Grid 12) := box27686_29_gram2716_rightRows.map Grid.ofRows
private theorem box27686_29_gram2716_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2716_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2716_right := by decide +kernel

private def box27686_29_gram2717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2716_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_29_gram2717_run0 : Option (Grid 12) := box27686_29_gram2717_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2717_run0_eq : (box27686_29_gram2716_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_29_gram2717_run0 := by decide +kernel

private theorem box27686_29_gram2717_run : box27686_29_gram2716_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_29_gram2717_run0 :=
  box27686_29_gram2717_run0_eq

def box27686_29_gram2717 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_29_gram2717_checked : box27686_29_gram2717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2716_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2717_run (by decide +kernel)

private def box27686_29_gram2718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2716_right.bind (run row27686Orientation.signs 27 0x8073957187a07653914363724351503198a03270a9409740807376536372547153717051403187a3a07375a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram2718_run0 : Option (Grid 12) := box27686_29_gram2718_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2718_run0_eq : (box27686_29_gram2716_right.bind (run row27686Orientation.signs 27 0x8073957187a07653914363724351503198a03270a9409740807376536372547153717051403187a3a07375a1a471a371637143717031)) = box27686_29_gram2718_run0 := by decide +kernel

private theorem box27686_29_gram2718_run : box27686_29_gram2716_right.bind (run row27686Orientation.signs 27 0x8073957187a07653914363724351503198a03270a9409740807376536372547153717051403187a3a07375a1a471a371637143717031) = box27686_29_gram2718_run0 :=
  box27686_29_gram2718_run0_eq

private def box27686_29_gram2718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2718_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram2718_left : Option (Grid 12) := box27686_29_gram2718_leftRows.map Grid.ofRows
private theorem box27686_29_gram2718_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2718_run0 0 0 3 7 (85988642750899) false = box27686_29_gram2718_left := by decide +kernel

private def box27686_29_gram2718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2718_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram2718_right : Option (Grid 12) := box27686_29_gram2718_rightRows.map Grid.ofRows
private theorem box27686_29_gram2718_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2718_run0 0 0 3 7 (85988642750899) true = box27686_29_gram2718_right := by decide +kernel

private def box27686_29_gram2719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2718_left.bind (run row27686Orientation.signs 32 0x86b996b89675862176219840617582738741762184a097402130978380736152763287a140313270213087a3849381935273a0737653954391436372a371437170313270))).map Grid.toRows)
private def box27686_29_gram2719_run0 : Option (Grid 12) := box27686_29_gram2719_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2719_run0_eq : (box27686_29_gram2718_left.bind (run row27686Orientation.signs 32 0x86b996b89675862176219840617582738741762184a097402130978380736152763287a140313270213087a3849381935273a0737653954391436372a371437170313270)) = box27686_29_gram2719_run0 := by decide +kernel

private def box27686_29_gram2719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2719_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_29_gram2719_run32 : Option (Grid 12) := box27686_29_gram2719_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2719_run32_eq : (box27686_29_gram2719_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_29_gram2719_run32 := by decide +kernel

private theorem box27686_29_gram2719_run : box27686_29_gram2718_left.bind (run row27686Orientation.signs 34 0x86b996b89675862176219840617582738741762184a097402130978380736152763287a140313270213087a3849381935273a0737653954391436372a371437170313270) = box27686_29_gram2719_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b89675862176219840617582738741762184a097402130978380736152763287a140313270213087a3849381935273a0737653954391436372a371437170313270 box27686_29_gram2719_run0_eq (box27686_29_gram2719_run32_eq)

def box27686_29_gram2719 : Tree 12 := .close 34 0x86b996b89675862176219840617582738741762184a097402130978380736152763287a140313270213087a3849381935273a0737653954391436372a371437170313270
private theorem box27686_29_gram2719_checked : box27686_29_gram2719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2718_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2719_run (by decide +kernel)

private def box27686_29_gram2720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2718_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762187a084a082a09740213086b99675617596a380739843954363529571a2714031762187a084a03270615097402130a67584938193a983a2735273a0738073607391437632a37163715371437132717531703187a0))).map Grid.toRows)
private def box27686_29_gram2720_run0 : Option (Grid 12) := box27686_29_gram2720_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2720_run0_eq : (box27686_29_gram2718_right.bind (run row27686Orientation.signs 32 0x98b69675978398438621762187a084a082a09740213086b99675617596a380739843954363529571a2714031762187a084a03270615097402130a67584938193a983a2735273a0738073607391437632a37163715371437132717531703187a0)) = box27686_29_gram2720_run0 := by decide +kernel

private def box27686_29_gram2720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2720_run0.bind (run row27686Orientation.signs 16 0x98b69675978398438621762187a084a082a09740213086b99675617596a38073))).map Grid.toRows)
private def box27686_29_gram2720_run32 : Option (Grid 12) := box27686_29_gram2720_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2720_run32_eq : (box27686_29_gram2720_run0.bind (run row27686Orientation.signs 16 0x98b69675978398438621762187a084a082a09740213086b99675617596a38073)) = box27686_29_gram2720_run32 := by decide +kernel

private theorem box27686_29_gram2720_run : box27686_29_gram2718_right.bind (run row27686Orientation.signs 48 0x98b69675978398438621762187a084a082a09740213086b99675617596a380739843954363529571a2714031762187a084a03270615097402130a67584938193a983a2735273a0738073607391437632a37163715371437132717531703187a0) = box27686_29_gram2720_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b69675978398438621762187a084a082a09740213086b99675617596a380739843954363529571a2714031762187a084a03270615097402130a67584938193a983a2735273a0738073607391437632a37163715371437132717531703187a0 box27686_29_gram2720_run0_eq (box27686_29_gram2720_run32_eq)

def box27686_29_gram2720 : Tree 12 := .close 48 0x98b69675978398438621762187a084a082a09740213086b99675617596a380739843954363529571a2714031762187a084a03270615097402130a67584938193a983a2735273a0738073607391437632a37163715371437132717531703187a0
private theorem box27686_29_gram2720_checked : box27686_29_gram2720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2718_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2720_run (by decide +kernel)

def box27686_29_gram2718 : Tree 12 := .split 27 0x8073957187a07653914363724351503198a03270a9409740807376536372547153717051403187a3a07375a1a471a371637143717031 3 7 (85988642750899) box27686_29_gram2719 box27686_29_gram2720
private theorem box27686_29_gram2718_checked : box27686_29_gram2718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2716_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2718_run box27686_29_gram2718_left_eq box27686_29_gram2718_right_eq box27686_29_gram2719_checked box27686_29_gram2720_checked

def box27686_29_gram2716 : Tree 12 := .split 1 0xa051 1 7 (-84480856542188) box27686_29_gram2717 box27686_29_gram2718
private theorem box27686_29_gram2716_checked : box27686_29_gram2716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2715_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2716_run box27686_29_gram2716_left_eq box27686_29_gram2716_right_eq box27686_29_gram2717_checked box27686_29_gram2718_checked

private def box27686_29_gram2721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2715_right.bind (run row27686Orientation.signs 5 0x637284a787a175a1a471))).map Grid.toRows)
private def box27686_29_gram2721_run0 : Option (Grid 12) := box27686_29_gram2721_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2721_run0_eq : (box27686_29_gram2715_right.bind (run row27686Orientation.signs 5 0x637284a787a175a1a471)) = box27686_29_gram2721_run0 := by decide +kernel

private theorem box27686_29_gram2721_run : box27686_29_gram2715_right.bind (run row27686Orientation.signs 5 0x637284a787a175a1a471) = box27686_29_gram2721_run0 :=
  box27686_29_gram2721_run0_eq

private def box27686_29_gram2721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2721_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2721_left : Option (Grid 12) := box27686_29_gram2721_leftRows.map Grid.ofRows
private theorem box27686_29_gram2721_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2721_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2721_left := by decide +kernel

private def box27686_29_gram2721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2721_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2721_right : Option (Grid 12) := box27686_29_gram2721_rightRows.map Grid.ofRows
private theorem box27686_29_gram2721_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2721_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2721_right := by decide +kernel

private def box27686_29_gram2722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2721_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_29_gram2722_run0 : Option (Grid 12) := box27686_29_gram2722_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2722_run0_eq : (box27686_29_gram2721_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_29_gram2722_run0 := by decide +kernel

private theorem box27686_29_gram2722_run : box27686_29_gram2721_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_29_gram2722_run0 :=
  box27686_29_gram2722_run0_eq

def box27686_29_gram2722 : Tree 12 := .close 2 0xa7517531
private theorem box27686_29_gram2722_checked : box27686_29_gram2722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2721_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2722_run (by decide +kernel)

private def box27686_29_gram2723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2721_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a4515431403198409740213043a787a380a38493a273765391436352a3514351a0515031403132705273637254715371705150313270765375a1a47163715371437170517031))).map Grid.toRows)
private def box27686_29_gram2723_run0 : Option (Grid 12) := box27686_29_gram2723_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2723_run0_eq : (box27686_29_gram2721_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a4515431403198409740213043a787a380a38493a273765391436352a3514351a0515031403132705273637254715371705150313270765375a1a47163715371437170517031)) = box27686_29_gram2723_run0 := by decide +kernel

private def box27686_29_gram2723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2723_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a45154314031))).map Grid.toRows)
private def box27686_29_gram2723_run32 : Option (Grid 12) := box27686_29_gram2723_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2723_run32_eq : (box27686_29_gram2723_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a45154314031)) = box27686_29_gram2723_run32 := by decide +kernel

private def box27686_29_gram2723_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2723_run32.bind (run row27686Orientation.signs 17 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a596758073))).map Grid.toRows)
private def box27686_29_gram2723_run64 : Option (Grid 12) := box27686_29_gram2723_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2723_run64_eq : (box27686_29_gram2723_run32.bind (run row27686Orientation.signs 17 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a596758073)) = box27686_29_gram2723_run64 := by decide +kernel

private theorem box27686_29_gram2723_run : box27686_29_gram2721_right.bind (run row27686Orientation.signs 81 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a4515431403198409740213043a787a380a38493a273765391436352a3514351a0515031403132705273637254715371705150313270765375a1a47163715371437170517031) = box27686_29_gram2723_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a4515431403198409740213043a787a380a38493a273765391436352a3514351a0515031403132705273637254715371705150313270765375a1a47163715371437170517031 box27686_29_gram2723_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a45154314031 box27686_29_gram2723_run32_eq (box27686_29_gram2723_run64_eq))

def box27686_29_gram2723 : Tree 12 := .close 81 0x63b996b8b39898b66375984396718621762184a082a086b996b898b661a5967580739843a67195718621762187a084a082a086b9967561758193807398439543762198a087a084a0a940974043a76175849380739143615276329571a4515431403198409740213043a787a380a38493a273765391436352a3514351a0515031403132705273637254715371705150313270765375a1a47163715371437170517031
private theorem box27686_29_gram2723_checked : box27686_29_gram2723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2721_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2723_run (by decide +kernel)

def box27686_29_gram2721 : Tree 12 := .split 5 0x637284a787a175a1a471 1 7 (-84480856542188) box27686_29_gram2722 box27686_29_gram2723
private theorem box27686_29_gram2721_checked : box27686_29_gram2721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2715_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2721_run box27686_29_gram2721_left_eq box27686_29_gram2721_right_eq box27686_29_gram2722_checked box27686_29_gram2723_checked

def box27686_29_gram2715 : Tree 12 := .split 7 0x3210217350733271705197317531 1 10 (130578416770589) box27686_29_gram2716 box27686_29_gram2721
private theorem box27686_29_gram2715_checked : box27686_29_gram2715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2701_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2715_run box27686_29_gram2715_left_eq box27686_29_gram2715_right_eq box27686_29_gram2716_checked box27686_29_gram2721_checked

def box27686_29_gram2701 : Tree 12 := .split 1 0x75a1 3 7 (80115272322727) box27686_29_gram2702 box27686_29_gram2715
private theorem box27686_29_gram2701_checked : box27686_29_gram2701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2699_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2701_run box27686_29_gram2701_left_eq box27686_29_gram2701_right_eq box27686_29_gram2702_checked box27686_29_gram2715_checked

def box27686_29_gram2699 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram2700 box27686_29_gram2701
theorem box27686_29_gram2699_checked : box27686_29_gram2699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2698_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2699_run box27686_29_gram2699_left_eq box27686_29_gram2699_right_eq box27686_29_gram2700_checked box27686_29_gram2701_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

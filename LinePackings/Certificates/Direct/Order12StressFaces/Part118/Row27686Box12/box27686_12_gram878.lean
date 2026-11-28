module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram870_right.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_12_gram878_run0 : Option (Grid 12) := box27686_12_gram878_run0Rows.map Grid.ofRows
private theorem box27686_12_gram878_run0_eq : (box27686_12_gram870_right.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_12_gram878_run0 := by decide +kernel

private theorem box27686_12_gram878_run : box27686_12_gram870_right.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_12_gram878_run0 :=
  box27686_12_gram878_run0_eq

private def box27686_12_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram878_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram878_left : Option (Grid 12) := box27686_12_gram878_leftRows.map Grid.ofRows
private theorem box27686_12_gram878_left_eq : splitChild? row27686Orientation.signs box27686_12_gram878_run0 0 0 3 7 (50268882868830) false = box27686_12_gram878_left := by decide +kernel

private def box27686_12_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram878_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram878_right : Option (Grid 12) := box27686_12_gram878_rightRows.map Grid.ofRows
private theorem box27686_12_gram878_right_eq : splitChild? row27686Orientation.signs box27686_12_gram878_run0 0 0 3 7 (50268882868830) true = box27686_12_gram878_right := by decide +kernel

private def box27686_12_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram878_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_12_gram879_run0 : Option (Grid 12) := box27686_12_gram879_run0Rows.map Grid.ofRows
private theorem box27686_12_gram879_run0_eq : (box27686_12_gram878_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_12_gram879_run0 := by decide +kernel

private theorem box27686_12_gram879_run : box27686_12_gram878_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_12_gram879_run0 :=
  box27686_12_gram879_run0_eq

private def box27686_12_gram879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram879_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram879_left : Option (Grid 12) := box27686_12_gram879_leftRows.map Grid.ofRows
private theorem box27686_12_gram879_left_eq : splitChild? row27686Orientation.signs box27686_12_gram879_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram879_left := by decide +kernel

private def box27686_12_gram879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram879_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram879_right : Option (Grid 12) := box27686_12_gram879_rightRows.map Grid.ofRows
private theorem box27686_12_gram879_right_eq : splitChild? row27686Orientation.signs box27686_12_gram879_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram879_right := by decide +kernel

private def box27686_12_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram879_left.bind (run row27686Orientation.signs 29 0x984084a787938493807376a2a9409840974084a787a3a2732173a073807363725371a3414031327087a3849375a1a471a3716371437197317031))).map Grid.toRows)
private def box27686_12_gram880_run0 : Option (Grid 12) := box27686_12_gram880_run0Rows.map Grid.ofRows
private theorem box27686_12_gram880_run0_eq : (box27686_12_gram879_left.bind (run row27686Orientation.signs 29 0x984084a787938493807376a2a9409840974084a787a3a2732173a073807363725371a3414031327087a3849375a1a471a3716371437197317031)) = box27686_12_gram880_run0 := by decide +kernel

private theorem box27686_12_gram880_run : box27686_12_gram879_left.bind (run row27686Orientation.signs 29 0x984084a787938493807376a2a9409840974084a787a3a2732173a073807363725371a3414031327087a3849375a1a471a3716371437197317031) = box27686_12_gram880_run0 :=
  box27686_12_gram880_run0_eq

private def box27686_12_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram880_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram880_left : Option (Grid 12) := box27686_12_gram880_leftRows.map Grid.ofRows
private theorem box27686_12_gram880_left_eq : splitChild? row27686Orientation.signs box27686_12_gram880_run0 0 0 1 10 (148025120143701) false = box27686_12_gram880_left := by decide +kernel

private def box27686_12_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram880_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram880_right : Option (Grid 12) := box27686_12_gram880_rightRows.map Grid.ofRows
private theorem box27686_12_gram880_right_eq : splitChild? row27686Orientation.signs box27686_12_gram880_run0 0 0 1 10 (148025120143701) true = box27686_12_gram880_right := by decide +kernel

private def box27686_12_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram880_left.bind (run row27686Orientation.signs 32 0x21b6b1a56175ba65b2a3ba93b193ba83a673b573b792763292a0a9409740914063b9b39861a5917498a397a396a390a3a9839873a273a073a6537692967263525371a34192a0a9409740a675b79497a387a392a390a3a983a2735273a07375a1a471a371a051))).map Grid.toRows)
private def box27686_12_gram881_run0 : Option (Grid 12) := box27686_12_gram881_run0Rows.map Grid.ofRows
private theorem box27686_12_gram881_run0_eq : (box27686_12_gram880_left.bind (run row27686Orientation.signs 32 0x21b6b1a56175ba65b2a3ba93b193ba83a673b573b792763292a0a9409740914063b9b39861a5917498a397a396a390a3a9839873a273a073a6537692967263525371a34192a0a9409740a675b79497a387a392a390a3a983a2735273a07375a1a471a371a051)) = box27686_12_gram881_run0 := by decide +kernel

private def box27686_12_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram881_run0.bind (run row27686Orientation.signs 19 0x21b6b1a56175ba65b2a3ba93b193ba83a673b573b792763292a0a9409740914063b9b39861a5))).map Grid.toRows)
private def box27686_12_gram881_run32 : Option (Grid 12) := box27686_12_gram881_run32Rows.map Grid.ofRows
private theorem box27686_12_gram881_run32_eq : (box27686_12_gram881_run0.bind (run row27686Orientation.signs 19 0x21b6b1a56175ba65b2a3ba93b193ba83a673b573b792763292a0a9409740914063b9b39861a5)) = box27686_12_gram881_run32 := by decide +kernel

private theorem box27686_12_gram881_run : box27686_12_gram880_left.bind (run row27686Orientation.signs 51 0x21b6b1a56175ba65b2a3ba93b193ba83a673b573b792763292a0a9409740914063b9b39861a5917498a397a396a390a3a9839873a273a073a6537692967263525371a34192a0a9409740a675b79497a387a392a390a3a983a2735273a07375a1a471a371a051) = box27686_12_gram881_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x21b6b1a56175ba65b2a3ba93b193ba83a673b573b792763292a0a9409740914063b9b39861a5917498a397a396a390a3a9839873a273a073a6537692967263525371a34192a0a9409740a675b79497a387a392a390a3a983a2735273a07375a1a471a371a051 box27686_12_gram881_run0_eq (box27686_12_gram881_run32_eq)

def box27686_12_gram881 : Tree 12 := .close 51 0x21b6b1a56175ba65b2a3ba93b193ba83a673b573b792763292a0a9409740914063b9b39861a5917498a397a396a390a3a9839873a273a073a6537692967263525371a34192a0a9409740a675b79497a387a392a390a3a983a2735273a07375a1a471a371a051
private theorem box27686_12_gram881_checked : box27686_12_gram881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram880_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram881_run (by decide +kernel)

private def box27686_12_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram880_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826186217621974086b982a796a561a590a387938193a98398739573827321738073914376a296729571a62132a0a9409740914061a587a392a390a3a983a2732173a6537692967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram882_run0 : Option (Grid 12) := box27686_12_gram882_run0Rows.map Grid.ofRows
private theorem box27686_12_gram882_run0_eq : (box27686_12_gram880_right.bind (run row27686Orientation.signs 32 0x409884a798b687329671826186217621974086b982a796a561a590a387938193a98398739573827321738073914376a296729571a62132a0a9409740914061a587a392a390a3a983a2732173a6537692967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341)) = box27686_12_gram882_run0 := by decide +kernel

private def box27686_12_gram882_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram882_run0.bind (run row27686Orientation.signs 29 0x409884a798b687329671826186217621974086b982a796a561a590a387938193a98398739573827321738073914376a296729571a62132a0a940))).map Grid.toRows)
private def box27686_12_gram882_run32 : Option (Grid 12) := box27686_12_gram882_run32Rows.map Grid.ofRows
private theorem box27686_12_gram882_run32_eq : (box27686_12_gram882_run0.bind (run row27686Orientation.signs 29 0x409884a798b687329671826186217621974086b982a796a561a590a387938193a98398739573827321738073914376a296729571a62132a0a940)) = box27686_12_gram882_run32 := by decide +kernel

private theorem box27686_12_gram882_run : box27686_12_gram880_right.bind (run row27686Orientation.signs 61 0x409884a798b687329671826186217621974086b982a796a561a590a387938193a98398739573827321738073914376a296729571a62132a0a9409740914061a587a392a390a3a983a2732173a6537692967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341) = box27686_12_gram882_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x409884a798b687329671826186217621974086b982a796a561a590a387938193a98398739573827321738073914376a296729571a62132a0a9409740914061a587a392a390a3a983a2732173a6537692967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341 box27686_12_gram882_run0_eq (box27686_12_gram882_run32_eq)

def box27686_12_gram882 : Tree 12 := .close 61 0x409884a798b687329671826186217621974086b982a796a561a590a387938193a98398739573827321738073914376a296729571a62132a0a9409740914061a587a392a390a3a983a2732173a6537692967263525371a341403192a032a0a940974043a7a67592a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_12_gram882_checked : box27686_12_gram882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram880_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram882_run (by decide +kernel)

def box27686_12_gram880 : Tree 12 := .split 29 0x984084a787938493807376a2a9409840974084a787a3a2732173a073807363725371a3414031327087a3849375a1a471a3716371437197317031 1 10 (148025120143701) box27686_12_gram881 box27686_12_gram882
private theorem box27686_12_gram880_checked : box27686_12_gram880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram879_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram880_run box27686_12_gram880_left_eq box27686_12_gram880_right_eq box27686_12_gram881_checked box27686_12_gram882_checked

private def box27686_12_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram879_right.bind (run row27686Orientation.signs 17 0x84939731984021738073637250314031327084a787a39143a471a371537143717031))).map Grid.toRows)
private def box27686_12_gram883_run0 : Option (Grid 12) := box27686_12_gram883_run0Rows.map Grid.ofRows
private theorem box27686_12_gram883_run0_eq : (box27686_12_gram879_right.bind (run row27686Orientation.signs 17 0x84939731984021738073637250314031327084a787a39143a471a371537143717031)) = box27686_12_gram883_run0 := by decide +kernel

private theorem box27686_12_gram883_run : box27686_12_gram879_right.bind (run row27686Orientation.signs 17 0x84939731984021738073637250314031327084a787a39143a471a371537143717031) = box27686_12_gram883_run0 :=
  box27686_12_gram883_run0_eq

private def box27686_12_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram883_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram883_left : Option (Grid 12) := box27686_12_gram883_leftRows.map Grid.ofRows
private theorem box27686_12_gram883_left_eq : splitChild? row27686Orientation.signs box27686_12_gram883_run0 0 0 1 10 (148025120143701) false = box27686_12_gram883_left := by decide +kernel

private def box27686_12_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram883_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram883_right : Option (Grid 12) := box27686_12_gram883_rightRows.map Grid.ofRows
private theorem box27686_12_gram883_right_eq : splitChild? row27686Orientation.signs box27686_12_gram883_run0 0 0 1 10 (148025120143701) true = box27686_12_gram883_right := by decide +kernel

private def box27686_12_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram883_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862176219840974061a581938273807376a284718741a6219840914061a597a387a390a384938193a9839873a2738073a653635284715371a341a94098409740914084a787a380a35273a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_12_gram884_run0 : Option (Grid 12) := box27686_12_gram884_run0Rows.map Grid.ofRows
private theorem box27686_12_gram884_run0_eq : (box27686_12_gram883_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663759671862176219840974061a581938273807376a284718741a6219840914061a597a387a390a384938193a9839873a2738073a653635284715371a341a94098409740914084a787a380a35273a07375a1a471a371a051a341)) = box27686_12_gram884_run0 := by decide +kernel

private def box27686_12_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram884_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b663759671862176219840974061a581938273807376a284718741))).map Grid.toRows)
private def box27686_12_gram884_run32 : Option (Grid 12) := box27686_12_gram884_run32Rows.map Grid.ofRows
private theorem box27686_12_gram884_run32_eq : (box27686_12_gram884_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b663759671862176219840974061a581938273807376a284718741)) = box27686_12_gram884_run32 := by decide +kernel

private theorem box27686_12_gram884_run : box27686_12_gram883_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b663759671862176219840974061a581938273807376a284718741a6219840914061a597a387a390a384938193a9839873a2738073a653635284715371a341a94098409740914084a787a380a35273a07375a1a471a371a051a341) = box27686_12_gram884_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b663759671862176219840974061a581938273807376a284718741a6219840914061a597a387a390a384938193a9839873a2738073a653635284715371a341a94098409740914084a787a380a35273a07375a1a471a371a051a341 box27686_12_gram884_run0_eq (box27686_12_gram884_run32_eq)

def box27686_12_gram884 : Tree 12 := .close 49 0x63b996b8b39898b663759671862176219840974061a581938273807376a284718741a6219840914061a597a387a390a384938193a9839873a2738073a653635284715371a341a94098409740914084a787a380a35273a07375a1a471a371a051a341
private theorem box27686_12_gram884_checked : box27686_12_gram884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram883_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram884_run (by decide +kernel)

private def box27686_12_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram883_right.bind (run row27686Orientation.signs 32 0x7062769160916081976186b996b898b661a596719731a6218621762161a598738273217391437692a62192a032a098409740914043a761a587a392a390a38493a2738073a653635284715371a341403132a0a940984084a743a7a67587a3a2735273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram885_run0 : Option (Grid 12) := box27686_12_gram885_run0Rows.map Grid.ofRows
private theorem box27686_12_gram885_run0_eq : (box27686_12_gram883_right.bind (run row27686Orientation.signs 32 0x7062769160916081976186b996b898b661a596719731a6218621762161a598738273217391437692a62192a032a098409740914043a761a587a392a390a38493a2738073a653635284715371a341403132a0a940984084a743a7a67587a3a2735273a07375a182a1a471a051a341)) = box27686_12_gram885_run0 := by decide +kernel

private def box27686_12_gram885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram885_run0.bind (run row27686Orientation.signs 23 0x7062769160916081976186b996b898b661a596719731a6218621762161a598738273217391437692a62192a032a0))).map Grid.toRows)
private def box27686_12_gram885_run32 : Option (Grid 12) := box27686_12_gram885_run32Rows.map Grid.ofRows
private theorem box27686_12_gram885_run32_eq : (box27686_12_gram885_run0.bind (run row27686Orientation.signs 23 0x7062769160916081976186b996b898b661a596719731a6218621762161a598738273217391437692a62192a032a0)) = box27686_12_gram885_run32 := by decide +kernel

private theorem box27686_12_gram885_run : box27686_12_gram883_right.bind (run row27686Orientation.signs 55 0x7062769160916081976186b996b898b661a596719731a6218621762161a598738273217391437692a62192a032a098409740914043a761a587a392a390a38493a2738073a653635284715371a341403132a0a940984084a743a7a67587a3a2735273a07375a182a1a471a051a341) = box27686_12_gram885_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x7062769160916081976186b996b898b661a596719731a6218621762161a598738273217391437692a62192a032a098409740914043a761a587a392a390a38493a2738073a653635284715371a341403132a0a940984084a743a7a67587a3a2735273a07375a182a1a471a051a341 box27686_12_gram885_run0_eq (box27686_12_gram885_run32_eq)

def box27686_12_gram885 : Tree 12 := .close 55 0x7062769160916081976186b996b898b661a596719731a6218621762161a598738273217391437692a62192a032a098409740914043a761a587a392a390a38493a2738073a653635284715371a341403132a0a940984084a743a7a67587a3a2735273a07375a182a1a471a051a341
private theorem box27686_12_gram885_checked : box27686_12_gram885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram883_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram885_run (by decide +kernel)

def box27686_12_gram883 : Tree 12 := .split 17 0x84939731984021738073637250314031327084a787a39143a471a371537143717031 1 10 (148025120143701) box27686_12_gram884 box27686_12_gram885
private theorem box27686_12_gram883_checked : box27686_12_gram883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram879_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram883_run box27686_12_gram883_left_eq box27686_12_gram883_right_eq box27686_12_gram884_checked box27686_12_gram885_checked

def box27686_12_gram879 : Tree 12 := .split 2 0x91434371 1 7 (-78228204475853) box27686_12_gram880 box27686_12_gram883
private theorem box27686_12_gram879_checked : box27686_12_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram878_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram879_run box27686_12_gram879_left_eq box27686_12_gram879_right_eq box27686_12_gram880_checked box27686_12_gram883_checked

private def box27686_12_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram878_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_12_gram886_run0 : Option (Grid 12) := box27686_12_gram886_run0Rows.map Grid.ofRows
private theorem box27686_12_gram886_run0_eq : (box27686_12_gram878_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_12_gram886_run0 := by decide +kernel

private theorem box27686_12_gram886_run : box27686_12_gram878_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_12_gram886_run0 :=
  box27686_12_gram886_run0_eq

private def box27686_12_gram886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram886_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram886_left : Option (Grid 12) := box27686_12_gram886_leftRows.map Grid.ofRows
private theorem box27686_12_gram886_left_eq : splitChild? row27686Orientation.signs box27686_12_gram886_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram886_left := by decide +kernel

private def box27686_12_gram886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram886_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram886_right : Option (Grid 12) := box27686_12_gram886_rightRows.map Grid.ofRows
private theorem box27686_12_gram886_right_eq : splitChild? row27686Orientation.signs box27686_12_gram886_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram886_right := by decide +kernel

private def box27686_12_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram886_left.bind (run row27686Orientation.signs 20 0x6372984084a7807376a2a94087a3a2735371a051a34150314031327075a1a4715371437197417031))).map Grid.toRows)
private def box27686_12_gram887_run0 : Option (Grid 12) := box27686_12_gram887_run0Rows.map Grid.ofRows
private theorem box27686_12_gram887_run0_eq : (box27686_12_gram886_left.bind (run row27686Orientation.signs 20 0x6372984084a7807376a2a94087a3a2735371a051a34150314031327075a1a4715371437197417031)) = box27686_12_gram887_run0 := by decide +kernel

private theorem box27686_12_gram887_run : box27686_12_gram886_left.bind (run row27686Orientation.signs 20 0x6372984084a7807376a2a94087a3a2735371a051a34150314031327075a1a4715371437197417031) = box27686_12_gram887_run0 :=
  box27686_12_gram887_run0_eq

private def box27686_12_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram887_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram887_left : Option (Grid 12) := box27686_12_gram887_leftRows.map Grid.ofRows
private theorem box27686_12_gram887_left_eq : splitChild? row27686Orientation.signs box27686_12_gram887_run0 0 0 1 10 (148025120143701) false = box27686_12_gram887_left := by decide +kernel

private def box27686_12_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram887_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram887_right : Option (Grid 12) := box27686_12_gram887_rightRows.map Grid.ofRows
private theorem box27686_12_gram887_right_eq : splitChild? row27686Orientation.signs box27686_12_gram887_run0 0 0 1 10 (148025120143701) true = box27686_12_gram887_right := by decide +kernel

private def box27686_12_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram887_left.bind (run row27686Orientation.signs 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_12_gram888_run0 : Option (Grid 12) := box27686_12_gram888_run0Rows.map Grid.ofRows
private theorem box27686_12_gram888_run0_eq : (box27686_12_gram887_left.bind (run row27686Orientation.signs 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a051a341)) = box27686_12_gram888_run0 := by decide +kernel

private theorem box27686_12_gram888_run : box27686_12_gram887_left.bind (run row27686Orientation.signs 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a051a341) = box27686_12_gram888_run0 :=
  box27686_12_gram888_run0_eq

def box27686_12_gram888 : Tree 12 := .close 17 0x93a898a3a9839873a341a9409840974084a797a387a390a3a983a073a471a051a341
private theorem box27686_12_gram888_checked : box27686_12_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram887_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram888_run (by decide +kernel)

private def box27686_12_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram887_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a5819398739573827396729571a621862192a032a0a9409740914082a761a587a390a387938193a9839873a27382732173a653914363525371a341403132a0a94098409740914084a743a7a67587a390a3a983a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram889_run0 : Option (Grid 12) := box27686_12_gram889_run0Rows.map Grid.ofRows
private theorem box27686_12_gram889_run0_eq : (box27686_12_gram887_right.bind (run row27686Orientation.signs 32 0x8162826186b996b896a561a5819398739573827396729571a621862192a032a0a9409740914082a761a587a390a387938193a9839873a27382732173a653914363525371a341403132a0a94098409740914084a743a7a67587a390a3a983a2735273a07375a1a471a051a341)) = box27686_12_gram889_run0 := by decide +kernel

private def box27686_12_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram889_run0.bind (run row27686Orientation.signs 22 0x8162826186b996b896a561a5819398739573827396729571a621862192a032a0a9409740914082a761a587a3))).map Grid.toRows)
private def box27686_12_gram889_run32 : Option (Grid 12) := box27686_12_gram889_run32Rows.map Grid.ofRows
private theorem box27686_12_gram889_run32_eq : (box27686_12_gram889_run0.bind (run row27686Orientation.signs 22 0x8162826186b996b896a561a5819398739573827396729571a621862192a032a0a9409740914082a761a587a3)) = box27686_12_gram889_run32 := by decide +kernel

private theorem box27686_12_gram889_run : box27686_12_gram887_right.bind (run row27686Orientation.signs 54 0x8162826186b996b896a561a5819398739573827396729571a621862192a032a0a9409740914082a761a587a390a387938193a9839873a27382732173a653914363525371a341403132a0a94098409740914084a743a7a67587a390a3a983a2735273a07375a1a471a051a341) = box27686_12_gram889_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x8162826186b996b896a561a5819398739573827396729571a621862192a032a0a9409740914082a761a587a390a387938193a9839873a27382732173a653914363525371a341403132a0a94098409740914084a743a7a67587a390a3a983a2735273a07375a1a471a051a341 box27686_12_gram889_run0_eq (box27686_12_gram889_run32_eq)

def box27686_12_gram889 : Tree 12 := .close 54 0x8162826186b996b896a561a5819398739573827396729571a621862192a032a0a9409740914082a761a587a390a387938193a9839873a27382732173a653914363525371a341403132a0a94098409740914084a743a7a67587a390a3a983a2735273a07375a1a471a051a341
private theorem box27686_12_gram889_checked : box27686_12_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram887_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram889_run (by decide +kernel)

def box27686_12_gram887 : Tree 12 := .split 20 0x6372984084a7807376a2a94087a3a2735371a051a34150314031327075a1a4715371437197417031 1 10 (148025120143701) box27686_12_gram888 box27686_12_gram889
private theorem box27686_12_gram887_checked : box27686_12_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram886_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram887_run box27686_12_gram887_left_eq box27686_12_gram887_right_eq box27686_12_gram888_checked box27686_12_gram889_checked

private def box27686_12_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram886_right.bind (run row27686Orientation.signs 20 0x849363729840974084a787a32173a0738073765363725371a3414031327075a1a471437197317031))).map Grid.toRows)
private def box27686_12_gram890_run0 : Option (Grid 12) := box27686_12_gram890_run0Rows.map Grid.ofRows
private theorem box27686_12_gram890_run0_eq : (box27686_12_gram886_right.bind (run row27686Orientation.signs 20 0x849363729840974084a787a32173a0738073765363725371a3414031327075a1a471437197317031)) = box27686_12_gram890_run0 := by decide +kernel

private theorem box27686_12_gram890_run : box27686_12_gram886_right.bind (run row27686Orientation.signs 20 0x849363729840974084a787a32173a0738073765363725371a3414031327075a1a471437197317031) = box27686_12_gram890_run0 :=
  box27686_12_gram890_run0_eq

private def box27686_12_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram890_run0 0 0 1 10 (148025120143701) false).map Grid.toRows)
private def box27686_12_gram890_left : Option (Grid 12) := box27686_12_gram890_leftRows.map Grid.ofRows
private theorem box27686_12_gram890_left_eq : splitChild? row27686Orientation.signs box27686_12_gram890_run0 0 0 1 10 (148025120143701) false = box27686_12_gram890_left := by decide +kernel

private def box27686_12_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram890_run0 0 0 1 10 (148025120143701) true).map Grid.toRows)
private def box27686_12_gram890_right : Option (Grid 12) := box27686_12_gram890_rightRows.map Grid.ofRows
private theorem box27686_12_gram890_right_eq : splitChild? row27686Orientation.signs box27686_12_gram890_run0 0 0 1 10 (148025120143701) true = box27686_12_gram890_right := by decide +kernel

private def box27686_12_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram890_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984061a582a390a384938193978398738273807391437692967284718741a341a62192a0a9409740914043a761a597a387a392a390a384938193a9839873a273a6539143635284715371a3414031a940984084a743a787a380a3527375a1a471a371a051a341))).map Grid.toRows)
private def box27686_12_gram891_run0 : Option (Grid 12) := box27686_12_gram891_run0Rows.map Grid.ofRows
private theorem box27686_12_gram891_run0_eq : (box27686_12_gram890_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984061a582a390a384938193978398738273807391437692967284718741a341a62192a0a9409740914043a761a597a387a392a390a384938193a9839873a273a6539143635284715371a3414031a940984084a743a787a380a3527375a1a471a371a051a341)) = box27686_12_gram891_run0 := by decide +kernel

private def box27686_12_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram891_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b66375967186217621984061a582a390a384938193978398738273807391437692967284718741a341a62192a0a940))).map Grid.toRows)
private def box27686_12_gram891_run32 : Option (Grid 12) := box27686_12_gram891_run32Rows.map Grid.ofRows
private theorem box27686_12_gram891_run32_eq : (box27686_12_gram891_run0.bind (run row27686Orientation.signs 27 0x63b996b8b39898b66375967186217621984061a582a390a384938193978398738273807391437692967284718741a341a62192a0a940)) = box27686_12_gram891_run32 := by decide +kernel

private theorem box27686_12_gram891_run : box27686_12_gram890_left.bind (run row27686Orientation.signs 59 0x63b996b8b39898b66375967186217621984061a582a390a384938193978398738273807391437692967284718741a341a62192a0a9409740914043a761a597a387a392a390a384938193a9839873a273a6539143635284715371a3414031a940984084a743a787a380a3527375a1a471a371a051a341) = box27686_12_gram891_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b996b8b39898b66375967186217621984061a582a390a384938193978398738273807391437692967284718741a341a62192a0a9409740914043a761a597a387a392a390a384938193a9839873a273a6539143635284715371a3414031a940984084a743a787a380a3527375a1a471a371a051a341 box27686_12_gram891_run0_eq (box27686_12_gram891_run32_eq)

def box27686_12_gram891 : Tree 12 := .close 59 0x63b996b8b39898b66375967186217621984061a582a390a384938193978398738273807391437692967284718741a341a62192a0a9409740914043a761a597a387a392a390a384938193a9839873a273a6539143635284715371a3414031a940984084a743a787a380a3527375a1a471a371a051a341
private theorem box27686_12_gram891_checked : box27686_12_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram890_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram891_run (by decide +kernel)

private def box27686_12_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram890_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b998b661a587a38193987382732173914396718261a6519741a341a6218621762132a098409740914043a761a587a38493a27382732173807391439043a3414031a62132a0984084a743a761a587a3a273a653765363525371a34143a7a675527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_12_gram892_run0 : Option (Grid 12) := box27686_12_gram892_run0Rows.map Grid.ofRows
private theorem box27686_12_gram892_run0_eq : (box27686_12_gram890_right.bind (run row27686Orientation.signs 32 0x98b6987396718621762186b998b661a587a38193987382732173914396718261a6519741a341a6218621762132a098409740914043a761a587a38493a27382732173807391439043a3414031a62132a0984084a743a761a587a3a273a653765363525371a34143a7a675527375a182a1a471a051a341)) = box27686_12_gram892_run0 := by decide +kernel

private def box27686_12_gram892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram892_run0.bind (run row27686Orientation.signs 27 0x98b6987396718621762186b998b661a587a38193987382732173914396718261a6519741a341a6218621762132a098409740914043a7))).map Grid.toRows)
private def box27686_12_gram892_run32 : Option (Grid 12) := box27686_12_gram892_run32Rows.map Grid.ofRows
private theorem box27686_12_gram892_run32_eq : (box27686_12_gram892_run0.bind (run row27686Orientation.signs 27 0x98b6987396718621762186b998b661a587a38193987382732173914396718261a6519741a341a6218621762132a098409740914043a7)) = box27686_12_gram892_run32 := by decide +kernel

private theorem box27686_12_gram892_run : box27686_12_gram890_right.bind (run row27686Orientation.signs 59 0x98b6987396718621762186b998b661a587a38193987382732173914396718261a6519741a341a6218621762132a098409740914043a761a587a38493a27382732173807391439043a3414031a62132a0984084a743a761a587a3a273a653765363525371a34143a7a675527375a182a1a471a051a341) = box27686_12_gram892_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b6987396718621762186b998b661a587a38193987382732173914396718261a6519741a341a6218621762132a098409740914043a761a587a38493a27382732173807391439043a3414031a62132a0984084a743a761a587a3a273a653765363525371a34143a7a675527375a182a1a471a051a341 box27686_12_gram892_run0_eq (box27686_12_gram892_run32_eq)

def box27686_12_gram892 : Tree 12 := .close 59 0x98b6987396718621762186b998b661a587a38193987382732173914396718261a6519741a341a6218621762132a098409740914043a761a587a38493a27382732173807391439043a3414031a62132a0984084a743a761a587a3a273a653765363525371a34143a7a675527375a182a1a471a051a341
private theorem box27686_12_gram892_checked : box27686_12_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram890_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram892_run (by decide +kernel)

def box27686_12_gram890 : Tree 12 := .split 20 0x849363729840974084a787a32173a0738073765363725371a3414031327075a1a471437197317031 1 10 (148025120143701) box27686_12_gram891 box27686_12_gram892
private theorem box27686_12_gram890_checked : box27686_12_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram886_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram890_run box27686_12_gram890_left_eq box27686_12_gram890_right_eq box27686_12_gram891_checked box27686_12_gram892_checked

def box27686_12_gram886 : Tree 12 := .split 2 0x91434371 1 7 (-78228204475853) box27686_12_gram887 box27686_12_gram890
private theorem box27686_12_gram886_checked : box27686_12_gram886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram878_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram886_run box27686_12_gram886_left_eq box27686_12_gram886_right_eq box27686_12_gram887_checked box27686_12_gram890_checked

def box27686_12_gram878 : Tree 12 := .split 3 0xa051507375a1 3 7 (50268882868830) box27686_12_gram879 box27686_12_gram886
theorem box27686_12_gram878_checked : box27686_12_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram870_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram878_run box27686_12_gram878_left_eq box27686_12_gram878_right_eq box27686_12_gram879_checked box27686_12_gram886_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

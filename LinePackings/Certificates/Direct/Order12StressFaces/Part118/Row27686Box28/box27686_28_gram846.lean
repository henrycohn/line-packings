module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram845_left.bind (run row27686Orientation.signs 5 0x40313270537143717031))).map Grid.toRows)
private def box27686_28_gram846_run0 : Option (Grid 12) := box27686_28_gram846_run0Rows.map Grid.ofRows
private theorem box27686_28_gram846_run0_eq : (box27686_28_gram845_left.bind (run row27686Orientation.signs 5 0x40313270537143717031)) = box27686_28_gram846_run0 := by decide +kernel

private theorem box27686_28_gram846_run : box27686_28_gram845_left.bind (run row27686Orientation.signs 5 0x40313270537143717031) = box27686_28_gram846_run0 :=
  box27686_28_gram846_run0_eq

private def box27686_28_gram846_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram846_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram846_left : Option (Grid 12) := box27686_28_gram846_leftRows.map Grid.ofRows
private theorem box27686_28_gram846_left_eq : splitChild? row27686Orientation.signs box27686_28_gram846_run0 0 0 1 10 (129970111187522) false = box27686_28_gram846_left := by decide +kernel

private def box27686_28_gram846_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram846_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram846_right : Option (Grid 12) := box27686_28_gram846_rightRows.map Grid.ofRows
private theorem box27686_28_gram846_right_eq : splitChild? row27686Orientation.signs box27686_28_gram846_run0 0 0 1 10 (129970111187522) true = box27686_28_gram846_right := by decide +kernel

private def box27686_28_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram846_left.bind (run row27686Orientation.signs 32 0x87416320b39898738173605287413270974090a38493a9835273a05170515031a940984097a387a3a0738073507384715371a341a94084a7a67587a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram847_run0 : Option (Grid 12) := box27686_28_gram847_run0Rows.map Grid.ofRows
private theorem box27686_28_gram847_run0_eq : (box27686_28_gram846_left.bind (run row27686Orientation.signs 32 0x87416320b39898738173605287413270974090a38493a9835273a05170515031a940984097a387a3a0738073507384715371a341a94084a7a67587a3a07387a175a1a471a371)) = box27686_28_gram847_run0 := by decide +kernel

private def box27686_28_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram847_run0.bind (run row27686Orientation.signs 3 0x87416320b398))).map Grid.toRows)
private def box27686_28_gram847_run32 : Option (Grid 12) := box27686_28_gram847_run32Rows.map Grid.ofRows
private theorem box27686_28_gram847_run32_eq : (box27686_28_gram847_run0.bind (run row27686Orientation.signs 3 0x87416320b398)) = box27686_28_gram847_run32 := by decide +kernel

private theorem box27686_28_gram847_run : box27686_28_gram846_left.bind (run row27686Orientation.signs 35 0x87416320b39898738173605287413270974090a38493a9835273a05170515031a940984097a387a3a0738073507384715371a341a94084a7a67587a3a07387a175a1a471a371) = box27686_28_gram847_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x87416320b39898738173605287413270974090a38493a9835273a05170515031a940984097a387a3a0738073507384715371a341a94084a7a67587a3a07387a175a1a471a371 box27686_28_gram847_run0_eq (box27686_28_gram847_run32_eq)

private def box27686_28_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram847_run32 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram847_left : Option (Grid 12) := box27686_28_gram847_leftRows.map Grid.ofRows
private theorem box27686_28_gram847_left_eq : splitChild? row27686Orientation.signs box27686_28_gram847_run32 0 0 3 7 (3312937759040) false = box27686_28_gram847_left := by decide +kernel

private def box27686_28_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram847_run32 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram847_right : Option (Grid 12) := box27686_28_gram847_rightRows.map Grid.ofRows
private theorem box27686_28_gram847_right_eq : splitChild? row27686Orientation.signs box27686_28_gram847_run32 0 0 3 7 (3312937759040) true = box27686_28_gram847_right := by decide +kernel

private def box27686_28_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram847_left.bind (run row27686Orientation.signs 32 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a6537653635270518741a3415031403186213270a940b39861a5b79497a387a382a390a38493a983b7839873a2738273527381732173a0735073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram848_run0 : Option (Grid 12) := box27686_28_gram848_run0Rows.map Grid.ofRows
private theorem box27686_28_gram848_run0_eq : (box27686_28_gram847_left.bind (run row27686Orientation.signs 32 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a6537653635270518741a3415031403186213270a940b39861a5b79497a387a382a390a38493a983b7839873a2738273527381732173a0735073a6536352a3715371437170313270)) = box27686_28_gram848_run0 := by decide +kernel

private def box27686_28_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram848_run0.bind (run row27686Orientation.signs 32 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a653765363527051))).map Grid.toRows)
private def box27686_28_gram848_run32 : Option (Grid 12) := box27686_28_gram848_run32Rows.map Grid.ofRows
private theorem box27686_28_gram848_run32_eq : (box27686_28_gram848_run0.bind (run row27686Orientation.signs 32 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a653765363527051)) = box27686_28_gram848_run32 := by decide +kernel

private def box27686_28_gram848_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram848_run32.bind (run row27686Orientation.signs 26 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a273827352738173))).map Grid.toRows)
private def box27686_28_gram848_run64 : Option (Grid 12) := box27686_28_gram848_run64Rows.map Grid.ofRows
private theorem box27686_28_gram848_run64_eq : (box27686_28_gram848_run32.bind (run row27686Orientation.signs 26 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a273827352738173)) = box27686_28_gram848_run64 := by decide +kernel

private theorem box27686_28_gram848_run : box27686_28_gram847_left.bind (run row27686Orientation.signs 90 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a6537653635270518741a3415031403186213270a940b39861a5b79497a387a382a390a38493a983b7839873a2738273527381732173a0735073a6536352a3715371437170313270) = box27686_28_gram848_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a6537653635270518741a3415031403186213270a940b39861a5b79497a387a382a390a38493a983b7839873a2738273527381732173a0735073a6536352a3715371437170313270 box27686_28_gram848_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a653765363527051 box27686_28_gram848_run32_eq (box27686_28_gram848_run64_eq))

def box27686_28_gram848 : Tree 12 := .close 90 0x76b3b7a37693ba739673b763b7927692b382a382b3526352826186b963b996b8b39861a5b26598a396a3b573a2738273527381732173a653b79263529671862192a03270a940974063b996b8b39861a5b265917498a387a392a390a39873b573a2738273527381732173a073a6537653635270518741a3415031403186213270a940b39861a5b79497a387a382a390a38493a983b7839873a2738273527381732173a0735073a6536352a3715371437170313270
private theorem box27686_28_gram848_checked : box27686_28_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram847_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram848_run (by decide +kernel)

private def box27686_28_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram847_right.bind (run row27686Orientation.signs 32 0x529696a5a69395626352957192a0a940974096b8917498a392a390a39783a27352739173403186213270a94061a587a382a390a3a9839873a273827381732173a073a6536352a37163715371437170313270))).map Grid.toRows)
private def box27686_28_gram849_run0 : Option (Grid 12) := box27686_28_gram849_run0Rows.map Grid.ofRows
private theorem box27686_28_gram849_run0_eq : (box27686_28_gram847_right.bind (run row27686Orientation.signs 32 0x529696a5a69395626352957192a0a940974096b8917498a392a390a39783a27352739173403186213270a94061a587a382a390a3a9839873a273827381732173a073a6536352a37163715371437170313270)) = box27686_28_gram849_run0 := by decide +kernel

private def box27686_28_gram849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram849_run0.bind (run row27686Orientation.signs 9 0x529696a5a69395626352957192a0a9409740))).map Grid.toRows)
private def box27686_28_gram849_run32 : Option (Grid 12) := box27686_28_gram849_run32Rows.map Grid.ofRows
private theorem box27686_28_gram849_run32_eq : (box27686_28_gram849_run0.bind (run row27686Orientation.signs 9 0x529696a5a69395626352957192a0a9409740)) = box27686_28_gram849_run32 := by decide +kernel

private theorem box27686_28_gram849_run : box27686_28_gram847_right.bind (run row27686Orientation.signs 41 0x529696a5a69395626352957192a0a940974096b8917498a392a390a39783a27352739173403186213270a94061a587a382a390a3a9839873a273827381732173a073a6536352a37163715371437170313270) = box27686_28_gram849_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a5a69395626352957192a0a940974096b8917498a392a390a39783a27352739173403186213270a94061a587a382a390a3a9839873a273827381732173a073a6536352a37163715371437170313270 box27686_28_gram849_run0_eq (box27686_28_gram849_run32_eq)

def box27686_28_gram849 : Tree 12 := .close 41 0x529696a5a69395626352957192a0a940974096b8917498a392a390a39783a27352739173403186213270a94061a587a382a390a3a9839873a273827381732173a073a6536352a37163715371437170313270
private theorem box27686_28_gram849_checked : box27686_28_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram847_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram849_run (by decide +kernel)

def box27686_28_gram847 : Tree 12 := .split 35 0x87416320b39898738173605287413270974090a38493a9835273a05170515031a940984097a387a3a0738073507384715371a341a94084a7a67587a3a07387a175a1a471a371 3 7 (3312937759040) box27686_28_gram848 box27686_28_gram849
private theorem box27686_28_gram847_checked : box27686_28_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram846_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram847_run box27686_28_gram847_left_eq box27686_28_gram847_right_eq box27686_28_gram848_checked box27686_28_gram849_checked

private def box27686_28_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram846_right.bind (run row27686Orientation.signs 22 0x98408493807360528471503187a352735371a341a94084a7a67587a3a0739853954387a175a154a1a471a341))).map Grid.toRows)
private def box27686_28_gram850_run0 : Option (Grid 12) := box27686_28_gram850_run0Rows.map Grid.ofRows
private theorem box27686_28_gram850_run0_eq : (box27686_28_gram846_right.bind (run row27686Orientation.signs 22 0x98408493807360528471503187a352735371a341a94084a7a67587a3a0739853954387a175a154a1a471a341)) = box27686_28_gram850_run0 := by decide +kernel

private theorem box27686_28_gram850_run : box27686_28_gram846_right.bind (run row27686Orientation.signs 22 0x98408493807360528471503187a352735371a341a94084a7a67587a3a0739853954387a175a154a1a471a341) = box27686_28_gram850_run0 :=
  box27686_28_gram850_run0_eq

private def box27686_28_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram850_run0 0 0 3 7 (3312937759040) false).map Grid.toRows)
private def box27686_28_gram850_left : Option (Grid 12) := box27686_28_gram850_leftRows.map Grid.ofRows
private theorem box27686_28_gram850_left_eq : splitChild? row27686Orientation.signs box27686_28_gram850_run0 0 0 3 7 (3312937759040) false = box27686_28_gram850_left := by decide +kernel

private def box27686_28_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram850_run0 0 0 3 7 (3312937759040) true).map Grid.toRows)
private def box27686_28_gram850_right : Option (Grid 12) := box27686_28_gram850_rightRows.map Grid.ofRows
private theorem box27686_28_gram850_right_eq : splitChild? row27686Orientation.signs box27686_28_gram850_run0 0 0 3 7 (3312937759040) true = box27686_28_gram850_right := by decide +kernel

private def box27686_28_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram850_left.bind (run row27686Orientation.signs 14 0x849352738471403132709840632087a384938073a371537143717031))).map Grid.toRows)
private def box27686_28_gram851_run0 : Option (Grid 12) := box27686_28_gram851_run0Rows.map Grid.ofRows
private theorem box27686_28_gram851_run0_eq : (box27686_28_gram850_left.bind (run row27686Orientation.signs 14 0x849352738471403132709840632087a384938073a371537143717031)) = box27686_28_gram851_run0 := by decide +kernel

private theorem box27686_28_gram851_run : box27686_28_gram850_left.bind (run row27686Orientation.signs 14 0x849352738471403132709840632087a384938073a371537143717031) = box27686_28_gram851_run0 :=
  box27686_28_gram851_run0_eq

private def box27686_28_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram851_run0 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram851_left : Option (Grid 12) := box27686_28_gram851_leftRows.map Grid.ofRows
private theorem box27686_28_gram851_left_eq : splitChild? row27686Orientation.signs box27686_28_gram851_run0 0 0 1 7 (-90779292159762) false = box27686_28_gram851_left := by decide +kernel

private def box27686_28_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram851_run0 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram851_right : Option (Grid 12) := box27686_28_gram851_rightRows.map Grid.ofRows
private theorem box27686_28_gram851_right_eq : splitChild? row27686Orientation.signs box27686_28_gram851_run0 0 0 1 7 (-90779292159762) true = box27686_28_gram851_right := by decide +kernel

private def box27686_28_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram851_left.bind (run row27686Orientation.signs 32 0x806286526052853260818261503186b996b8529661a592a3987396739573a27382735273817321738073a6537692635276329671957153718741862192a082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031))).map Grid.toRows)
private def box27686_28_gram852_run0 : Option (Grid 12) := box27686_28_gram852_run0Rows.map Grid.ofRows
private theorem box27686_28_gram852_run0_eq : (box27686_28_gram851_left.bind (run row27686Orientation.signs 32 0x806286526052853260818261503186b996b8529661a592a3987396739573a27382735273817321738073a6537692635276329671957153718741862192a082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031)) = box27686_28_gram852_run0 := by decide +kernel

private def box27686_28_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram852_run0.bind (run row27686Orientation.signs 31 0x806286526052853260818261503186b996b8529661a592a3987396739573a27382735273817321738073a6537692635276329671957153718741862192a0))).map Grid.toRows)
private def box27686_28_gram852_run32 : Option (Grid 12) := box27686_28_gram852_run32Rows.map Grid.ofRows
private theorem box27686_28_gram852_run32_eq : (box27686_28_gram852_run0.bind (run row27686Orientation.signs 31 0x806286526052853260818261503186b996b8529661a592a3987396739573a27382735273817321738073a6537692635276329671957153718741862192a0)) = box27686_28_gram852_run32 := by decide +kernel

private theorem box27686_28_gram852_run : box27686_28_gram851_left.bind (run row27686Orientation.signs 63 0x806286526052853260818261503186b996b8529661a592a3987396739573a27382735273817321738073a6537692635276329671957153718741862192a082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031) = box27686_28_gram852_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x806286526052853260818261503186b996b8529661a592a3987396739573a27382735273817321738073a6537692635276329671957153718741862192a082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031 box27686_28_gram852_run0_eq (box27686_28_gram852_run32_eq)

def box27686_28_gram852 : Tree 12 := .close 63 0x806286526052853260818261503186b996b8529661a592a3987396739573a27382735273817321738073a6537692635276329671957153718741862192a082703270a940974061a597a387a392a390a380a38493a983a2738273527381732173a0738073a65376539143635275a1a4718471a37163715371437187417031
private theorem box27686_28_gram852_checked : box27686_28_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram851_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram852_run (by decide +kernel)

private def box27686_28_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram851_right.bind (run row27686Orientation.signs 32 0x529692a3a9839683635295718621632192a0a940974086b961a596a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a35273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram853_run0 : Option (Grid 12) := box27686_28_gram853_run0Rows.map Grid.ofRows
private theorem box27686_28_gram853_run0_eq : (box27686_28_gram851_right.bind (run row27686Orientation.signs 32 0x529692a3a9839683635295718621632192a0a940974086b961a596a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a35273a073a65376539143635275a1a471a3716371537143717031)) = box27686_28_gram853_run0 := by decide +kernel

private def box27686_28_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram853_run0.bind (run row27686Orientation.signs 14 0x529692a3a9839683635295718621632192a0a940974086b961a596a3))).map Grid.toRows)
private def box27686_28_gram853_run32 : Option (Grid 12) := box27686_28_gram853_run32Rows.map Grid.ofRows
private theorem box27686_28_gram853_run32_eq : (box27686_28_gram853_run0.bind (run row27686Orientation.signs 14 0x529692a3a9839683635295718621632192a0a940974086b961a596a3)) = box27686_28_gram853_run32 := by decide +kernel

private theorem box27686_28_gram853_run : box27686_28_gram851_right.bind (run row27686Orientation.signs 46 0x529692a3a9839683635295718621632192a0a940974086b961a596a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a35273a073a65376539143635275a1a471a3716371537143717031) = box27686_28_gram853_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x529692a3a9839683635295718621632192a0a940974086b961a596a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a35273a073a65376539143635275a1a471a3716371537143717031 box27686_28_gram853_run0_eq (box27686_28_gram853_run32_eq)

def box27686_28_gram853 : Tree 12 := .close 46 0x529692a3a9839683635295718621632192a0a940974086b961a596a39873a2738273527381732173a65363529671537140313270a940974061a5a67597a387a375a35273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_28_gram853_checked : box27686_28_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram851_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram853_run (by decide +kernel)

def box27686_28_gram851 : Tree 12 := .split 14 0x849352738471403132709840632087a384938073a371537143717031 1 7 (-90779292159762) box27686_28_gram852 box27686_28_gram853
private theorem box27686_28_gram851_checked : box27686_28_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram850_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram851_run box27686_28_gram851_left_eq box27686_28_gram851_right_eq box27686_28_gram852_checked box27686_28_gram853_checked

private def box27686_28_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram850_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a940974090a3a983a27352732173a6537653635240313270a9409840632097a387a384935273a07380739143a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram854_run0 : Option (Grid 12) := box27686_28_gram854_run0Rows.map Grid.ofRows
private theorem box27686_28_gram854_run0_eq : (box27686_28_gram850_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a940974090a3a983a27352732173a6537653635240313270a9409840632097a387a384935273a07380739143a3715371437170313270)) = box27686_28_gram854_run0 := by decide +kernel

private def box27686_28_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram854_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5))).map Grid.toRows)
private def box27686_28_gram854_run32 : Option (Grid 12) := box27686_28_gram854_run32Rows.map Grid.ofRows
private theorem box27686_28_gram854_run32_eq : (box27686_28_gram854_run0.bind (run row27686Orientation.signs 11 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a5)) = box27686_28_gram854_run32 := by decide +kernel

private theorem box27686_28_gram854_run : box27686_28_gram850_right.bind (run row27686Orientation.signs 43 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a940974090a3a983a27352732173a6537653635240313270a9409840632097a387a384935273a07380739143a3715371437170313270) = box27686_28_gram854_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a940974090a3a983a27352732173a6537653635240313270a9409840632097a387a384935273a07380739143a3715371437170313270 box27686_28_gram854_run0_eq (box27686_28_gram854_run32_eq)

private def box27686_28_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram854_run32 0 0 1 7 (-90779292159762) false).map Grid.toRows)
private def box27686_28_gram854_left : Option (Grid 12) := box27686_28_gram854_leftRows.map Grid.ofRows
private theorem box27686_28_gram854_left_eq : splitChild? row27686Orientation.signs box27686_28_gram854_run32 0 0 1 7 (-90779292159762) false = box27686_28_gram854_left := by decide +kernel

private def box27686_28_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram854_run32 0 0 1 7 (-90779292159762) true).map Grid.toRows)
private def box27686_28_gram854_right : Option (Grid 12) := box27686_28_gram854_rightRows.map Grid.ofRows
private theorem box27686_28_gram854_right_eq : splitChild? row27686Orientation.signs box27686_28_gram854_run32 0 0 1 7 (-90779292159762) true = box27686_28_gram854_right := by decide +kernel

private def box27686_28_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram854_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a68598a3a98398739673857376926352857153718741a341862192a082703270a940974086b996a561a587a396a395a392a390a380a38493a983a273527381732173a07380739543635275a19671a47184715471a3716371537143717031a621))).map Grid.toRows)
private def box27686_28_gram855_run0 : Option (Grid 12) := box27686_28_gram855_run0Rows.map Grid.ofRows
private theorem box27686_28_gram855_run0_eq : (box27686_28_gram854_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a68598a3a98398739673857376926352857153718741a341862192a082703270a940974086b996a561a587a396a395a392a390a380a38493a983a273527381732173a07380739543635275a19671a47184715471a3716371537143717031a621)) = box27686_28_gram855_run0 := by decide +kernel

private def box27686_28_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram855_run0.bind (run row27686Orientation.signs 19 0x63a996b898b6a68598a3a98398739673857376926352857153718741a341862192a082703270))).map Grid.toRows)
private def box27686_28_gram855_run32 : Option (Grid 12) := box27686_28_gram855_run32Rows.map Grid.ofRows
private theorem box27686_28_gram855_run32_eq : (box27686_28_gram855_run0.bind (run row27686Orientation.signs 19 0x63a996b898b6a68598a3a98398739673857376926352857153718741a341862192a082703270)) = box27686_28_gram855_run32 := by decide +kernel

private theorem box27686_28_gram855_run : box27686_28_gram854_left.bind (run row27686Orientation.signs 51 0x63a996b898b6a68598a3a98398739673857376926352857153718741a341862192a082703270a940974086b996a561a587a396a395a392a390a380a38493a983a273527381732173a07380739543635275a19671a47184715471a3716371537143717031a621) = box27686_28_gram855_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63a996b898b6a68598a3a98398739673857376926352857153718741a341862192a082703270a940974086b996a561a587a396a395a392a390a380a38493a983a273527381732173a07380739543635275a19671a47184715471a3716371537143717031a621 box27686_28_gram855_run0_eq (box27686_28_gram855_run32_eq)

def box27686_28_gram855 : Tree 12 := .close 51 0x63a996b898b6a68598a3a98398739673857376926352857153718741a341862192a082703270a940974086b996a561a587a396a395a392a390a380a38493a983a273527381732173a07380739543635275a19671a47184715471a3716371537143717031a621
private theorem box27686_28_gram855_checked : box27686_28_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram854_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram855_run (by decide +kernel)

private def box27686_28_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram854_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598739673827381732173769263528741a621862192a082703270a940974086b984a787a396a390a380a38493a983a273527381732173a0738073635275a19671a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram856_run0 : Option (Grid 12) := box27686_28_gram856_run0Rows.map Grid.ofRows
private theorem box27686_28_gram856_run0_eq : (box27686_28_gram854_right.bind (run row27686Orientation.signs 32 0x862186b996b861a598739673827381732173769263528741a621862192a082703270a940974086b984a787a396a390a380a38493a983a273527381732173a0738073635275a19671a3716371537143717031)) = box27686_28_gram856_run0 := by decide +kernel

private def box27686_28_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram856_run0.bind (run row27686Orientation.signs 9 0x862186b996b861a598739673827381732173))).map Grid.toRows)
private def box27686_28_gram856_run32 : Option (Grid 12) := box27686_28_gram856_run32Rows.map Grid.ofRows
private theorem box27686_28_gram856_run32_eq : (box27686_28_gram856_run0.bind (run row27686Orientation.signs 9 0x862186b996b861a598739673827381732173)) = box27686_28_gram856_run32 := by decide +kernel

private theorem box27686_28_gram856_run : box27686_28_gram854_right.bind (run row27686Orientation.signs 41 0x862186b996b861a598739673827381732173769263528741a621862192a082703270a940974086b984a787a396a390a380a38493a983a273527381732173a0738073635275a19671a3716371537143717031) = box27686_28_gram856_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862186b996b861a598739673827381732173769263528741a621862192a082703270a940974086b984a787a396a390a380a38493a983a273527381732173a0738073635275a19671a3716371537143717031 box27686_28_gram856_run0_eq (box27686_28_gram856_run32_eq)

def box27686_28_gram856 : Tree 12 := .close 41 0x862186b996b861a598739673827381732173769263528741a621862192a082703270a940974086b984a787a396a390a380a38493a983a273527381732173a0738073635275a19671a3716371537143717031
private theorem box27686_28_gram856_checked : box27686_28_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram854_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram856_run (by decide +kernel)

def box27686_28_gram854 : Tree 12 := .split 43 0x61a5a62161a5a62161a5a62161a5a62161a5a62161a58273a62161a587939873a940974090a3a983a27352732173a6537653635240313270a9409840632097a387a384935273a07380739143a3715371437170313270 1 7 (-90779292159762) box27686_28_gram855 box27686_28_gram856
private theorem box27686_28_gram854_checked : box27686_28_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram850_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram854_run box27686_28_gram854_left_eq box27686_28_gram854_right_eq box27686_28_gram855_checked box27686_28_gram856_checked

def box27686_28_gram850 : Tree 12 := .split 22 0x98408493807360528471503187a352735371a341a94084a7a67587a3a0739853954387a175a154a1a471a341 3 7 (3312937759040) box27686_28_gram851 box27686_28_gram854
private theorem box27686_28_gram850_checked : box27686_28_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram846_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram850_run box27686_28_gram850_left_eq box27686_28_gram850_right_eq box27686_28_gram851_checked box27686_28_gram854_checked

def box27686_28_gram846 : Tree 12 := .split 5 0x40313270537143717031 1 10 (129970111187522) box27686_28_gram847 box27686_28_gram850
theorem box27686_28_gram846_checked : box27686_28_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram845_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram846_run box27686_28_gram846_left_eq box27686_28_gram846_right_eq box27686_28_gram847_checked box27686_28_gram850_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

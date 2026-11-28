module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram965_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_31_gram966_run0 : Option (Grid 12) := box27686_31_gram966_run0Rows.map Grid.ofRows
private theorem box27686_31_gram966_run0_eq : (box27686_31_gram965_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_31_gram966_run0 := by decide +kernel

private theorem box27686_31_gram966_run : box27686_31_gram965_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_31_gram966_run0 :=
  box27686_31_gram966_run0_eq

private def box27686_31_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram966_run0 0 0 1 10 (130764448847996) false).map Grid.toRows)
private def box27686_31_gram966_left : Option (Grid 12) := box27686_31_gram966_leftRows.map Grid.ofRows
private theorem box27686_31_gram966_left_eq : splitChild? row27686Orientation.signs box27686_31_gram966_run0 0 0 1 10 (130764448847996) false = box27686_31_gram966_left := by decide +kernel

private def box27686_31_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram966_run0 0 0 1 10 (130764448847996) true).map Grid.toRows)
private def box27686_31_gram966_right : Option (Grid 12) := box27686_31_gram966_rightRows.map Grid.ofRows
private theorem box27686_31_gram966_right_eq : splitChild? row27686Orientation.signs box27686_31_gram966_run0 0 0 1 10 (130764448847996) true = box27686_31_gram966_right := by decide +kernel

private def box27686_31_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram966_left.bind (run row27686Orientation.signs 25 0x8741974097a390a38493a98370515031a940984087a3a0738073507384715371a34184a7a67587a387a175a1a471a371a341))).map Grid.toRows)
private def box27686_31_gram967_run0 : Option (Grid 12) := box27686_31_gram967_run0Rows.map Grid.ofRows
private theorem box27686_31_gram967_run0_eq : (box27686_31_gram966_left.bind (run row27686Orientation.signs 25 0x8741974097a390a38493a98370515031a940984087a3a0738073507384715371a34184a7a67587a387a175a1a471a371a341)) = box27686_31_gram967_run0 := by decide +kernel

private theorem box27686_31_gram967_run : box27686_31_gram966_left.bind (run row27686Orientation.signs 25 0x8741974097a390a38493a98370515031a940984087a3a0738073507384715371a34184a7a67587a387a175a1a471a371a341) = box27686_31_gram967_run0 :=
  box27686_31_gram967_run0_eq

private def box27686_31_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram967_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram967_left : Option (Grid 12) := box27686_31_gram967_leftRows.map Grid.ofRows
private theorem box27686_31_gram967_left_eq : splitChild? row27686Orientation.signs box27686_31_gram967_run0 0 0 3 7 (4662040155617) false = box27686_31_gram967_left := by decide +kernel

private def box27686_31_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram967_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram967_right : Option (Grid 12) := box27686_31_gram967_rightRows.map Grid.ofRows
private theorem box27686_31_gram967_right_eq : splitChild? row27686Orientation.signs box27686_31_gram967_run0 0 0 3 7 (4662040155617) true = box27686_31_gram967_right := by decide +kernel

private def box27686_31_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram967_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a390a3a983b783987352738173a073605270518741a3415031403132709740b398b79497a387a390a38493987352738173a07350737653a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram968_run0 : Option (Grid 12) := box27686_31_gram968_run0Rows.map Grid.ofRows
private theorem box27686_31_gram968_run0_eq : (box27686_31_gram967_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a390a3a983b783987352738173a073605270518741a3415031403132709740b398b79497a387a390a38493987352738173a07350737653a3715371437170313270)) = box27686_31_gram968_run0 := by decide +kernel

private def box27686_31_gram968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram968_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a3))).map Grid.toRows)
private def box27686_31_gram968_run32 : Option (Grid 12) := box27686_31_gram968_run32Rows.map Grid.ofRows
private theorem box27686_31_gram968_run32_eq : (box27686_31_gram968_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a3)) = box27686_31_gram968_run32 := by decide +kernel

private def box27686_31_gram968_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram968_run32.bind (run row27686Orientation.signs 25 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792))).map Grid.toRows)
private def box27686_31_gram968_run64 : Option (Grid 12) := box27686_31_gram968_run64Rows.map Grid.ofRows
private theorem box27686_31_gram968_run64_eq : (box27686_31_gram968_run32.bind (run row27686Orientation.signs 25 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792)) = box27686_31_gram968_run64 := by decide +kernel

private theorem box27686_31_gram968_run : box27686_31_gram967_left.bind (run row27686Orientation.signs 89 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a390a3a983b783987352738173a073605270518741a3415031403132709740b398b79497a387a390a38493987352738173a07350737653a3715371437170313270) = box27686_31_gram968_run64 :=
  run_from_eq row27686Orientation.signs 32 57 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a390a3a983b783987352738173a073605270518741a3415031403132709740b398b79497a387a390a38493987352738173a07350737653a3715371437170313270 box27686_31_gram968_run0_eq (run_from_eq row27686Orientation.signs 32 25 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a3 box27686_31_gram968_run32_eq (box27686_31_gram968_run64_eq))

def box27686_31_gram968 : Tree 12 := .close 89 0x52b6b265b573b763b732763263b996b8b7a8b2a896a38273b792b352ba328741862186b963b996b8b265b57382738173b792635284718741862192a09670b39861a5b26592a390a397839873b573a2738273527381732173a6537653607263526052847187413270a94097406320b39887a390a3a983b783987352738173a073605270518741a3415031403132709740b398b79497a387a390a38493987352738173a07350737653a3715371437170313270
private theorem box27686_31_gram968_checked : box27686_31_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram967_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram968_run (by decide +kernel)

private def box27686_31_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram967_right.bind (run row27686Orientation.signs 32 0x98b696737692862192a0974086b963b996b8b39898a396a382738173967187418621a94061a590a382738173a653765363528741a9409740632097839873527381732173605287414031327087a392a38493a9839873a27352738173a0739143a37163715371437170313270))).map Grid.toRows)
private def box27686_31_gram969_run0 : Option (Grid 12) := box27686_31_gram969_run0Rows.map Grid.ofRows
private theorem box27686_31_gram969_run0_eq : (box27686_31_gram967_right.bind (run row27686Orientation.signs 32 0x98b696737692862192a0974086b963b996b8b39898a396a382738173967187418621a94061a590a382738173a653765363528741a9409740632097839873527381732173605287414031327087a392a38493a9839873a27352738173a0739143a37163715371437170313270)) = box27686_31_gram969_run0 := by decide +kernel

private def box27686_31_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram969_run0.bind (run row27686Orientation.signs 22 0x98b696737692862192a0974086b963b996b8b39898a396a382738173967187418621a94061a590a382738173))).map Grid.toRows)
private def box27686_31_gram969_run32 : Option (Grid 12) := box27686_31_gram969_run32Rows.map Grid.ofRows
private theorem box27686_31_gram969_run32_eq : (box27686_31_gram969_run0.bind (run row27686Orientation.signs 22 0x98b696737692862192a0974086b963b996b8b39898a396a382738173967187418621a94061a590a382738173)) = box27686_31_gram969_run32 := by decide +kernel

private theorem box27686_31_gram969_run : box27686_31_gram967_right.bind (run row27686Orientation.signs 54 0x98b696737692862192a0974086b963b996b8b39898a396a382738173967187418621a94061a590a382738173a653765363528741a9409740632097839873527381732173605287414031327087a392a38493a9839873a27352738173a0739143a37163715371437170313270) = box27686_31_gram969_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x98b696737692862192a0974086b963b996b8b39898a396a382738173967187418621a94061a590a382738173a653765363528741a9409740632097839873527381732173605287414031327087a392a38493a9839873a27352738173a0739143a37163715371437170313270 box27686_31_gram969_run0_eq (box27686_31_gram969_run32_eq)

def box27686_31_gram969 : Tree 12 := .close 54 0x98b696737692862192a0974086b963b996b8b39898a396a382738173967187418621a94061a590a382738173a653765363528741a9409740632097839873527381732173605287414031327087a392a38493a9839873a27352738173a0739143a37163715371437170313270
private theorem box27686_31_gram969_checked : box27686_31_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram967_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram969_run (by decide +kernel)

def box27686_31_gram967 : Tree 12 := .split 25 0x8741974097a390a38493a98370515031a940984087a3a0738073507384715371a34184a7a67587a387a175a1a471a371a341 3 7 (4662040155617) box27686_31_gram968 box27686_31_gram969
private theorem box27686_31_gram967_checked : box27686_31_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram966_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram967_run box27686_31_gram967_left_eq box27686_31_gram967_right_eq box27686_31_gram968_checked box27686_31_gram969_checked

private def box27686_31_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram966_right.bind (run row27686Orientation.signs 18 0x984097a3849380738471503198a387a35371a341a94084a787a3a07387a175a1a471a341))).map Grid.toRows)
private def box27686_31_gram970_run0 : Option (Grid 12) := box27686_31_gram970_run0Rows.map Grid.ofRows
private theorem box27686_31_gram970_run0_eq : (box27686_31_gram966_right.bind (run row27686Orientation.signs 18 0x984097a3849380738471503198a387a35371a341a94084a787a3a07387a175a1a471a341)) = box27686_31_gram970_run0 := by decide +kernel

private theorem box27686_31_gram970_run : box27686_31_gram966_right.bind (run row27686Orientation.signs 18 0x984097a3849380738471503198a387a35371a341a94084a787a3a07387a175a1a471a341) = box27686_31_gram970_run0 :=
  box27686_31_gram970_run0_eq

private def box27686_31_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram970_run0 0 0 3 7 (4662040155617) false).map Grid.toRows)
private def box27686_31_gram970_left : Option (Grid 12) := box27686_31_gram970_leftRows.map Grid.ofRows
private theorem box27686_31_gram970_left_eq : splitChild? row27686Orientation.signs box27686_31_gram970_run0 0 0 3 7 (4662040155617) false = box27686_31_gram970_left := by decide +kernel

private def box27686_31_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram970_run0 0 0 3 7 (4662040155617) true).map Grid.toRows)
private def box27686_31_gram970_right : Option (Grid 12) := box27686_31_gram970_rightRows.map Grid.ofRows
private theorem box27686_31_gram970_right_eq : splitChild? row27686Orientation.signs box27686_31_gram970_run0 0 0 3 7 (4662040155617) true = box27686_31_gram970_right := by decide +kernel

private def box27686_31_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram970_left.bind (run row27686Orientation.signs 20 0xa940632098736052403132709840974087a390a38493a9835273a0738073a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram971_run0 : Option (Grid 12) := box27686_31_gram971_run0Rows.map Grid.ofRows
private theorem box27686_31_gram971_run0_eq : (box27686_31_gram970_left.bind (run row27686Orientation.signs 20 0xa940632098736052403132709840974087a390a38493a9835273a0738073a3715371437170313270)) = box27686_31_gram971_run0 := by decide +kernel

private theorem box27686_31_gram971_run : box27686_31_gram970_left.bind (run row27686Orientation.signs 20 0xa940632098736052403132709840974087a390a38493a9835273a0738073a3715371437170313270) = box27686_31_gram971_run0 :=
  box27686_31_gram971_run0_eq

private def box27686_31_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram971_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram971_left : Option (Grid 12) := box27686_31_gram971_leftRows.map Grid.ofRows
private theorem box27686_31_gram971_left_eq : splitChild? row27686Orientation.signs box27686_31_gram971_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram971_left := by decide +kernel

private def box27686_31_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram971_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram971_right : Option (Grid 12) := box27686_31_gram971_rightRows.map Grid.ofRows
private theorem box27686_31_gram971_right_eq : splitChild? row27686Orientation.signs box27686_31_gram971_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram971_right := by decide +kernel

private def box27686_31_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram971_left.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a653769263529671957153718741403192a03270a9409740914061a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram972_run0 : Option (Grid 12) := box27686_31_gram972_run0Rows.map Grid.ofRows
private theorem box27686_31_gram972_run0_eq : (box27686_31_gram971_left.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a653769263529671957153718741403192a03270a9409740914061a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031)) = box27686_31_gram972_run0 := by decide +kernel

private def box27686_31_gram972_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram972_run0.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a6537692))).map Grid.toRows)
private def box27686_31_gram972_run32 : Option (Grid 12) := box27686_31_gram972_run32Rows.map Grid.ofRows
private theorem box27686_31_gram972_run32_eq : (box27686_31_gram972_run0.bind (run row27686Orientation.signs 32 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a6537692)) = box27686_31_gram972_run32 := by decide +kernel

private def box27686_31_gram972_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram972_run32.bind (run row27686Orientation.signs 1 0xa3b6))).map Grid.toRows)
private def box27686_31_gram972_run64 : Option (Grid 12) := box27686_31_gram972_run64Rows.map Grid.ofRows
private theorem box27686_31_gram972_run64_eq : (box27686_31_gram972_run32.bind (run row27686Orientation.signs 1 0xa3b6)) = box27686_31_gram972_run64 := by decide +kernel

private theorem box27686_31_gram972_run : box27686_31_gram971_left.bind (run row27686Orientation.signs 65 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a653769263529671957153718741403192a03270a9409740914061a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031) = box27686_31_gram972_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a653769263529671957153718741403192a03270a9409740914061a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031 box27686_31_gram972_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a6537692 box27686_31_gram972_run32_eq (box27686_31_gram972_run64_eq))

def box27686_31_gram972 : Tree 12 := .close 65 0xa3b6b3a6ba96ba8663a5a695a675ba65a6937683b57395739562965263528621a940974086b9b398529661a5b79492a3b783987396738273527381732173a653769263529671957153718741403192a03270a9409740914061a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_31_gram972_checked : box27686_31_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram971_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram972_run (by decide +kernel)

private def box27686_31_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram971_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396736352763286217621974086b961a596a398738273527381732173a6536352967140313270a940974061a5a67587a35273a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram973_run0 : Option (Grid 12) := box27686_31_gram973_run0Rows.map Grid.ofRows
private theorem box27686_31_gram973_run0_eq : (box27686_31_gram971_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6987396736352763286217621974086b961a596a398738273527381732173a6536352967140313270a940974061a5a67587a35273a65376539143635275a1a471a3716371537143717031)) = box27686_31_gram973_run0 := by decide +kernel

private def box27686_31_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram973_run0.bind (run row27686Orientation.signs 8 0x63b8b39898b698739673635276328621))).map Grid.toRows)
private def box27686_31_gram973_run32 : Option (Grid 12) := box27686_31_gram973_run32Rows.map Grid.ofRows
private theorem box27686_31_gram973_run32_eq : (box27686_31_gram973_run0.bind (run row27686Orientation.signs 8 0x63b8b39898b698739673635276328621)) = box27686_31_gram973_run32 := by decide +kernel

private theorem box27686_31_gram973_run : box27686_31_gram971_right.bind (run row27686Orientation.signs 40 0x63b8b39898b6987396736352763286217621974086b961a596a398738273527381732173a6536352967140313270a940974061a5a67587a35273a65376539143635275a1a471a3716371537143717031) = box27686_31_gram973_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b8b39898b6987396736352763286217621974086b961a596a398738273527381732173a6536352967140313270a940974061a5a67587a35273a65376539143635275a1a471a3716371537143717031 box27686_31_gram973_run0_eq (box27686_31_gram973_run32_eq)

def box27686_31_gram973 : Tree 12 := .close 40 0x63b8b39898b6987396736352763286217621974086b961a596a398738273527381732173a6536352967140313270a940974061a5a67587a35273a65376539143635275a1a471a3716371537143717031
private theorem box27686_31_gram973_checked : box27686_31_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram971_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram973_run (by decide +kernel)

def box27686_31_gram971 : Tree 12 := .split 20 0xa940632098736052403132709840974087a390a38493a9835273a0738073a3715371437170313270 1 7 (-92051113150989) box27686_31_gram972 box27686_31_gram973
private theorem box27686_31_gram971_checked : box27686_31_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram970_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram971_run box27686_31_gram971_left_eq box27686_31_gram971_right_eq box27686_31_gram972_checked box27686_31_gram973_checked

private def box27686_31_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram970_right.bind (run row27686Orientation.signs 12 0x632060524031327098408493527380735371437170313270))).map Grid.toRows)
private def box27686_31_gram974_run0 : Option (Grid 12) := box27686_31_gram974_run0Rows.map Grid.ofRows
private theorem box27686_31_gram974_run0_eq : (box27686_31_gram970_right.bind (run row27686Orientation.signs 12 0x632060524031327098408493527380735371437170313270)) = box27686_31_gram974_run0 := by decide +kernel

private theorem box27686_31_gram974_run : box27686_31_gram970_right.bind (run row27686Orientation.signs 12 0x632060524031327098408493527380735371437170313270) = box27686_31_gram974_run0 :=
  box27686_31_gram974_run0_eq

private def box27686_31_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram974_run0 0 0 1 7 (-92051113150989) false).map Grid.toRows)
private def box27686_31_gram974_left : Option (Grid 12) := box27686_31_gram974_leftRows.map Grid.ofRows
private theorem box27686_31_gram974_left_eq : splitChild? row27686Orientation.signs box27686_31_gram974_run0 0 0 1 7 (-92051113150989) false = box27686_31_gram974_left := by decide +kernel

private def box27686_31_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram974_run0 0 0 1 7 (-92051113150989) true).map Grid.toRows)
private def box27686_31_gram974_right : Option (Grid 12) := box27686_31_gram974_rightRows.map Grid.ofRows
private theorem box27686_31_gram974_right_eq : splitChild? row27686Orientation.signs box27686_31_gram974_run0 0 0 1 7 (-92051113150989) true = box27686_31_gram974_right := by decide +kernel

private def box27686_31_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram974_left.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b961a587a382a398739673a2738273527381732173a65376926352967153718741a34192a03270a940974084a761a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram975_run0 : Option (Grid 12) := box27686_31_gram975_run0Rows.map Grid.ofRows
private theorem box27686_31_gram975_run0_eq : (box27686_31_gram974_left.bind (run row27686Orientation.signs 32 0x218661a5216582a3a2738173a382618287328261a621862186b961a587a382a398739673a2738273527381732173a65376926352967153718741a34192a03270a940974084a761a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031)) = box27686_31_gram975_run0 := by decide +kernel

private def box27686_31_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram975_run0.bind (run row27686Orientation.signs 24 0x218661a5216582a3a2738173a382618287328261a621862186b961a587a382a398739673a2738273527381732173a653))).map Grid.toRows)
private def box27686_31_gram975_run32 : Option (Grid 12) := box27686_31_gram975_run32Rows.map Grid.ofRows
private theorem box27686_31_gram975_run32_eq : (box27686_31_gram975_run0.bind (run row27686Orientation.signs 24 0x218661a5216582a3a2738173a382618287328261a621862186b961a587a382a398739673a2738273527381732173a653)) = box27686_31_gram975_run32 := by decide +kernel

private theorem box27686_31_gram975_run : box27686_31_gram974_left.bind (run row27686Orientation.signs 56 0x218661a5216582a3a2738173a382618287328261a621862186b961a587a382a398739673a2738273527381732173a65376926352967153718741a34192a03270a940974084a761a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031) = box27686_31_gram975_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x218661a5216582a3a2738173a382618287328261a621862186b961a587a382a398739673a2738273527381732173a65376926352967153718741a34192a03270a940974084a761a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031 box27686_31_gram975_run0_eq (box27686_31_gram975_run32_eq)

def box27686_31_gram975 : Tree 12 := .close 56 0x218661a5216582a3a2738173a382618287328261a621862186b961a587a382a398739673a2738273527381732173a65376926352967153718741a34192a03270a940974084a761a597a387a392a390a38493a983a2735273a073a65376539143635275a1a471a3716371537143717031
private theorem box27686_31_gram975_checked : box27686_31_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram974_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram975_run (by decide +kernel)

private def box27686_31_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram974_right.bind (run row27686Orientation.signs 32 0x98b69873965295719621862192a09740914086b961a596a392a390a3a9839873a2738273527381732173a6536352967140313270a940974061a5a67587a390a3a073a65376539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram976_run0 : Option (Grid 12) := box27686_31_gram976_run0Rows.map Grid.ofRows
private theorem box27686_31_gram976_run0_eq : (box27686_31_gram974_right.bind (run row27686Orientation.signs 32 0x98b69873965295719621862192a09740914086b961a596a392a390a3a9839873a2738273527381732173a6536352967140313270a940974061a5a67587a390a3a073a65376539143635275a1a3716371537143717031)) = box27686_31_gram976_run0 := by decide +kernel

private def box27686_31_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram976_run0.bind (run row27686Orientation.signs 11 0x98b69873965295719621862192a09740914086b961a5))).map Grid.toRows)
private def box27686_31_gram976_run32 : Option (Grid 12) := box27686_31_gram976_run32Rows.map Grid.ofRows
private theorem box27686_31_gram976_run32_eq : (box27686_31_gram976_run0.bind (run row27686Orientation.signs 11 0x98b69873965295719621862192a09740914086b961a5)) = box27686_31_gram976_run32 := by decide +kernel

private theorem box27686_31_gram976_run : box27686_31_gram974_right.bind (run row27686Orientation.signs 43 0x98b69873965295719621862192a09740914086b961a596a392a390a3a9839873a2738273527381732173a6536352967140313270a940974061a5a67587a390a3a073a65376539143635275a1a3716371537143717031) = box27686_31_gram976_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69873965295719621862192a09740914086b961a596a392a390a3a9839873a2738273527381732173a6536352967140313270a940974061a5a67587a390a3a073a65376539143635275a1a3716371537143717031 box27686_31_gram976_run0_eq (box27686_31_gram976_run32_eq)

def box27686_31_gram976 : Tree 12 := .close 43 0x98b69873965295719621862192a09740914086b961a596a392a390a3a9839873a2738273527381732173a6536352967140313270a940974061a5a67587a390a3a073a65376539143635275a1a3716371537143717031
private theorem box27686_31_gram976_checked : box27686_31_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram974_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram976_run (by decide +kernel)

def box27686_31_gram974 : Tree 12 := .split 12 0x632060524031327098408493527380735371437170313270 1 7 (-92051113150989) box27686_31_gram975 box27686_31_gram976
private theorem box27686_31_gram974_checked : box27686_31_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram970_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram974_run box27686_31_gram974_left_eq box27686_31_gram974_right_eq box27686_31_gram975_checked box27686_31_gram976_checked

def box27686_31_gram970 : Tree 12 := .split 18 0x984097a3849380738471503198a387a35371a341a94084a787a3a07387a175a1a471a341 3 7 (4662040155617) box27686_31_gram971 box27686_31_gram974
private theorem box27686_31_gram970_checked : box27686_31_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram966_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram970_run box27686_31_gram970_left_eq box27686_31_gram970_right_eq box27686_31_gram971_checked box27686_31_gram974_checked

def box27686_31_gram966 : Tree 12 := .split 3 0x403143717031 1 10 (130764448847996) box27686_31_gram967 box27686_31_gram970
theorem box27686_31_gram966_checked : box27686_31_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram965_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram966_run box27686_31_gram966_left_eq box27686_31_gram966_right_eq box27686_31_gram967_checked box27686_31_gram970_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

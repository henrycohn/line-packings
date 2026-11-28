module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram766_right.bind (run row27686Orientation.signs 6 0x9230a94143a761a5a471a371))).map Grid.toRows)
private def box27686_3_gram776_run0 : Option (Grid 12) := box27686_3_gram776_run0Rows.map Grid.ofRows
private theorem box27686_3_gram776_run0_eq : (box27686_3_gram766_right.bind (run row27686Orientation.signs 6 0x9230a94143a761a5a471a371)) = box27686_3_gram776_run0 := by decide +kernel

private theorem box27686_3_gram776_run : box27686_3_gram766_right.bind (run row27686Orientation.signs 6 0x9230a94143a761a5a471a371) = box27686_3_gram776_run0 :=
  box27686_3_gram776_run0_eq

private def box27686_3_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram776_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram776_left : Option (Grid 12) := box27686_3_gram776_leftRows.map Grid.ofRows
private theorem box27686_3_gram776_left_eq : splitChild? row27686Orientation.signs box27686_3_gram776_run0 0 0 3 7 (71240777592911) false = box27686_3_gram776_left := by decide +kernel

private def box27686_3_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram776_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram776_right : Option (Grid 12) := box27686_3_gram776_rightRows.map Grid.ofRows
private theorem box27686_3_gram776_right_eq : splitChild? row27686Orientation.signs box27686_3_gram776_run0 0 0 3 7 (71240777592911) true = box27686_3_gram776_right := by decide +kernel

private def box27686_3_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram776_left.bind (run row27686Orientation.signs 3 0xa07243717031))).map Grid.toRows)
private def box27686_3_gram777_run0 : Option (Grid 12) := box27686_3_gram777_run0Rows.map Grid.ofRows
private theorem box27686_3_gram777_run0_eq : (box27686_3_gram776_left.bind (run row27686Orientation.signs 3 0xa07243717031)) = box27686_3_gram777_run0 := by decide +kernel

private theorem box27686_3_gram777_run : box27686_3_gram776_left.bind (run row27686Orientation.signs 3 0xa07243717031) = box27686_3_gram777_run0 :=
  box27686_3_gram777_run0_eq

private def box27686_3_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram777_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram777_left : Option (Grid 12) := box27686_3_gram777_leftRows.map Grid.ofRows
private theorem box27686_3_gram777_left_eq : splitChild? row27686Orientation.signs box27686_3_gram777_run0 0 0 1 10 (145367422040525) false = box27686_3_gram777_left := by decide +kernel

private def box27686_3_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram777_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram777_right : Option (Grid 12) := box27686_3_gram777_rightRows.map Grid.ofRows
private theorem box27686_3_gram777_right_eq : splitChild? row27686Orientation.signs box27686_3_gram777_run0 0 0 1 10 (145367422040525) true = box27686_3_gram777_right := by decide +kernel

private def box27686_3_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram777_left.bind (run row27686Orientation.signs 12 0xa27332a0a27332a0a27332a0a051a273507387a175a1a371))).map Grid.toRows)
private def box27686_3_gram778_run0 : Option (Grid 12) := box27686_3_gram778_run0Rows.map Grid.ofRows
private theorem box27686_3_gram778_run0_eq : (box27686_3_gram777_left.bind (run row27686Orientation.signs 12 0xa27332a0a27332a0a27332a0a051a273507387a175a1a371)) = box27686_3_gram778_run0 := by decide +kernel

private theorem box27686_3_gram778_run : box27686_3_gram777_left.bind (run row27686Orientation.signs 12 0xa27332a0a27332a0a27332a0a051a273507387a175a1a371) = box27686_3_gram778_run0 :=
  box27686_3_gram778_run0_eq

private def box27686_3_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram778_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram778_left : Option (Grid 12) := box27686_3_gram778_leftRows.map Grid.ofRows
private theorem box27686_3_gram778_left_eq : splitChild? row27686Orientation.signs box27686_3_gram778_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram778_left := by decide +kernel

private def box27686_3_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram778_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram778_right : Option (Grid 12) := box27686_3_gram778_rightRows.map Grid.ofRows
private theorem box27686_3_gram778_right_eq : splitChild? row27686Orientation.signs box27686_3_gram778_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram778_right := by decide +kernel

private def box27686_3_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram778_left.bind (run row27686Orientation.signs 32 0x98b69675978387a1967195718621762186b982a761a598a3819382732173a653769296726352874192a032a0a94098409740914063208493a9839783a273527380739143904384715371a0519741503140313270984084a743a787a380a3a0739143a072607275a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram779_run0 : Option (Grid 12) := box27686_3_gram779_run0Rows.map Grid.ofRows
private theorem box27686_3_gram779_run0_eq : (box27686_3_gram778_left.bind (run row27686Orientation.signs 32 0x98b69675978387a1967195718621762186b982a761a598a3819382732173a653769296726352874192a032a0a94098409740914063208493a9839783a273527380739143904384715371a0519741503140313270984084a743a787a380a3a0739143a072607275a1a471a371537143717031)) = box27686_3_gram779_run0 := by decide +kernel

private def box27686_3_gram779_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram779_run0.bind (run row27686Orientation.signs 25 0x98b69675978387a1967195718621762186b982a761a598a3819382732173a653769296726352874192a032a0a94098409740))).map Grid.toRows)
private def box27686_3_gram779_run32 : Option (Grid 12) := box27686_3_gram779_run32Rows.map Grid.ofRows
private theorem box27686_3_gram779_run32_eq : (box27686_3_gram779_run0.bind (run row27686Orientation.signs 25 0x98b69675978387a1967195718621762186b982a761a598a3819382732173a653769296726352874192a032a0a94098409740)) = box27686_3_gram779_run32 := by decide +kernel

private theorem box27686_3_gram779_run : box27686_3_gram778_left.bind (run row27686Orientation.signs 57 0x98b69675978387a1967195718621762186b982a761a598a3819382732173a653769296726352874192a032a0a94098409740914063208493a9839783a273527380739143904384715371a0519741503140313270984084a743a787a380a3a0739143a072607275a1a471a371537143717031) = box27686_3_gram779_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x98b69675978387a1967195718621762186b982a761a598a3819382732173a653769296726352874192a032a0a94098409740914063208493a9839783a273527380739143904384715371a0519741503140313270984084a743a787a380a3a0739143a072607275a1a471a371537143717031 box27686_3_gram779_run0_eq (box27686_3_gram779_run32_eq)

def box27686_3_gram779 : Tree 12 := .close 57 0x98b69675978387a1967195718621762186b982a761a598a3819382732173a653769296726352874192a032a0a94098409740914063208493a9839783a273527380739143904384715371a0519741503140313270984084a743a787a380a3a0739143a072607275a1a471a371537143717031
private theorem box27686_3_gram779_checked : box27686_3_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram779_run (by decide +kernel)

private def box27686_3_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram778_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a653765395439143635254715371a05170515031403132a0632043a782a787a3a2735273a073a072607287a175a1a471a37153714371703132a0))).map Grid.toRows)
private def box27686_3_gram780_run0 : Option (Grid 12) := box27686_3_gram780_run0Rows.map Grid.ofRows
private theorem box27686_3_gram780_run0_eq : (box27686_3_gram778_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a653765395439143635254715371a05170515031403132a0632043a782a787a3a2735273a073a072607287a175a1a471a37153714371703132a0)) = box27686_3_gram780_run0 := by decide +kernel

private def box27686_3_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram780_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273))).map Grid.toRows)
private def box27686_3_gram780_run32 : Option (Grid 12) := box27686_3_gram780_run32Rows.map Grid.ofRows
private theorem box27686_3_gram780_run32_eq : (box27686_3_gram780_run0.bind (run row27686Orientation.signs 18 0x63b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273)) = box27686_3_gram780_run32 := by decide +kernel

private theorem box27686_3_gram780_run : box27686_3_gram778_right.bind (run row27686Orientation.signs 50 0x63b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a653765395439143635254715371a05170515031403132a0632043a782a787a3a2735273a073a072607287a175a1a471a37153714371703132a0) = box27686_3_gram780_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x63b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a653765395439143635254715371a05170515031403132a0632043a782a787a3a2735273a073a072607287a175a1a471a37153714371703132a0 box27686_3_gram780_run0_eq (box27686_3_gram780_run32_eq)

def box27686_3_gram780 : Tree 12 := .close 50 0x63b8b39898b6967563759671957197318621762198a0a940914021a761a582a3a2738273817321738073a653765395439143635254715371a05170515031403132a0632043a782a787a3a2735273a073a072607287a175a1a471a37153714371703132a0
private theorem box27686_3_gram780_checked : box27686_3_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram778_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram780_run (by decide +kernel)

def box27686_3_gram778 : Tree 12 := .split 12 0xa27332a0a27332a0a27332a0a051a273507387a175a1a371 1 7 (-50712489381561) box27686_3_gram779 box27686_3_gram780
private theorem box27686_3_gram778_checked : box27686_3_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram777_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram778_run box27686_3_gram778_left_eq box27686_3_gram778_right_eq box27686_3_gram779_checked box27686_3_gram780_checked

private def box27686_3_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram777_right.bind (run row27686Orientation.signs 19 0x6372403132a0a273527376a232a0a27332a043a7a27332a0a273a05150315371507375a1a371))).map Grid.toRows)
private def box27686_3_gram781_run0 : Option (Grid 12) := box27686_3_gram781_run0Rows.map Grid.ofRows
private theorem box27686_3_gram781_run0_eq : (box27686_3_gram777_right.bind (run row27686Orientation.signs 19 0x6372403132a0a273527376a232a0a27332a043a7a27332a0a273a05150315371507375a1a371)) = box27686_3_gram781_run0 := by decide +kernel

private theorem box27686_3_gram781_run : box27686_3_gram777_right.bind (run row27686Orientation.signs 19 0x6372403132a0a273527376a232a0a27332a043a7a27332a0a273a05150315371507375a1a371) = box27686_3_gram781_run0 :=
  box27686_3_gram781_run0_eq

private def box27686_3_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram781_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram781_left : Option (Grid 12) := box27686_3_gram781_leftRows.map Grid.ofRows
private theorem box27686_3_gram781_left_eq : splitChild? row27686Orientation.signs box27686_3_gram781_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram781_left := by decide +kernel

private def box27686_3_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram781_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram781_right : Option (Grid 12) := box27686_3_gram781_rightRows.map Grid.ofRows
private theorem box27686_3_gram781_right_eq : splitChild? row27686Orientation.signs box27686_3_gram781_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram781_right := by decide +kernel

private def box27686_3_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram781_left.bind (run row27686Orientation.signs 32 0x409898b690a380a3a372967186718471a051974150314031762198a084a032a0a9409740914084a743a761a587a390a380a3a27321739143a3725371a051974150314031a62132a0a94043a721a761a5a675a2732173a073a6539143a072635275a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram782_run0 : Option (Grid 12) := box27686_3_gram782_run0Rows.map Grid.ofRows
private theorem box27686_3_gram782_run0_eq : (box27686_3_gram781_left.bind (run row27686Orientation.signs 32 0x409898b690a380a3a372967186718471a051974150314031762198a084a032a0a9409740914084a743a761a587a390a380a3a27321739143a3725371a051974150314031a62132a0a94043a721a761a5a675a2732173a073a6539143a072635275a1a471a371537143717031)) = box27686_3_gram782_run0 := by decide +kernel

private def box27686_3_gram782_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram782_run0.bind (run row27686Orientation.signs 22 0x409898b690a380a3a372967186718471a051974150314031762198a084a032a0a9409740914084a743a761a5))).map Grid.toRows)
private def box27686_3_gram782_run32 : Option (Grid 12) := box27686_3_gram782_run32Rows.map Grid.ofRows
private theorem box27686_3_gram782_run32_eq : (box27686_3_gram782_run0.bind (run row27686Orientation.signs 22 0x409898b690a380a3a372967186718471a051974150314031762198a084a032a0a9409740914084a743a761a5)) = box27686_3_gram782_run32 := by decide +kernel

private theorem box27686_3_gram782_run : box27686_3_gram781_left.bind (run row27686Orientation.signs 54 0x409898b690a380a3a372967186718471a051974150314031762198a084a032a0a9409740914084a743a761a587a390a380a3a27321739143a3725371a051974150314031a62132a0a94043a721a761a5a675a2732173a073a6539143a072635275a1a471a371537143717031) = box27686_3_gram782_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409898b690a380a3a372967186718471a051974150314031762198a084a032a0a9409740914084a743a761a587a390a380a3a27321739143a3725371a051974150314031a62132a0a94043a721a761a5a675a2732173a073a6539143a072635275a1a471a371537143717031 box27686_3_gram782_run0_eq (box27686_3_gram782_run32_eq)

def box27686_3_gram782 : Tree 12 := .close 54 0x409898b690a380a3a372967186718471a051974150314031762198a084a032a0a9409740914084a743a761a587a390a380a3a27321739143a3725371a051974150314031a62132a0a94043a721a761a5a675a2732173a073a6539143a072635275a1a471a371537143717031
private theorem box27686_3_gram782_checked : box27686_3_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram782_run (by decide +kernel)

private def box27686_3_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram781_right.bind (run row27686Orientation.signs 32 0x8621823081302130321086b980a996b821a798b6967586756175957497a387a382a390a380a38573a27382739543a37296718671857154715371a05197315031762132a0a94098402130321084a732a721a761a587a390a380a3a2732173a0738073a6539143a072635287a175a1a471a371537143717031a940))).map Grid.toRows)
private def box27686_3_gram783_run0 : Option (Grid 12) := box27686_3_gram783_run0Rows.map Grid.ofRows
private theorem box27686_3_gram783_run0_eq : (box27686_3_gram781_right.bind (run row27686Orientation.signs 32 0x8621823081302130321086b980a996b821a798b6967586756175957497a387a382a390a380a38573a27382739543a37296718671857154715371a05197315031762132a0a94098402130321084a732a721a761a587a390a380a3a2732173a0738073a6539143a072635287a175a1a471a371537143717031a940)) = box27686_3_gram783_run0 := by decide +kernel

private def box27686_3_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram783_run0.bind (run row27686Orientation.signs 29 0x8621823081302130321086b980a996b821a798b6967586756175957497a387a382a390a380a38573a27382739543a37296718671857154715371))).map Grid.toRows)
private def box27686_3_gram783_run32 : Option (Grid 12) := box27686_3_gram783_run32Rows.map Grid.ofRows
private theorem box27686_3_gram783_run32_eq : (box27686_3_gram783_run0.bind (run row27686Orientation.signs 29 0x8621823081302130321086b980a996b821a798b6967586756175957497a387a382a390a380a38573a27382739543a37296718671857154715371)) = box27686_3_gram783_run32 := by decide +kernel

private theorem box27686_3_gram783_run : box27686_3_gram781_right.bind (run row27686Orientation.signs 61 0x8621823081302130321086b980a996b821a798b6967586756175957497a387a382a390a380a38573a27382739543a37296718671857154715371a05197315031762132a0a94098402130321084a732a721a761a587a390a380a3a2732173a0738073a6539143a072635287a175a1a471a371537143717031a940) = box27686_3_gram783_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x8621823081302130321086b980a996b821a798b6967586756175957497a387a382a390a380a38573a27382739543a37296718671857154715371a05197315031762132a0a94098402130321084a732a721a761a587a390a380a3a2732173a0738073a6539143a072635287a175a1a471a371537143717031a940 box27686_3_gram783_run0_eq (box27686_3_gram783_run32_eq)

def box27686_3_gram783 : Tree 12 := .close 61 0x8621823081302130321086b980a996b821a798b6967586756175957497a387a382a390a380a38573a27382739543a37296718671857154715371a05197315031762132a0a94098402130321084a732a721a761a587a390a380a3a2732173a0738073a6539143a072635287a175a1a471a371537143717031a940
private theorem box27686_3_gram783_checked : box27686_3_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram781_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram783_run (by decide +kernel)

def box27686_3_gram781 : Tree 12 := .split 19 0x6372403132a0a273527376a232a0a27332a043a7a27332a0a273a05150315371507375a1a371 1 7 (-50712489381561) box27686_3_gram782 box27686_3_gram783
private theorem box27686_3_gram781_checked : box27686_3_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram781_run box27686_3_gram781_left_eq box27686_3_gram781_right_eq box27686_3_gram782_checked box27686_3_gram783_checked

def box27686_3_gram777 : Tree 12 := .split 3 0xa07243717031 1 10 (145367422040525) box27686_3_gram778 box27686_3_gram781
private theorem box27686_3_gram777_checked : box27686_3_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram777_run box27686_3_gram777_left_eq box27686_3_gram777_right_eq box27686_3_gram778_checked box27686_3_gram781_checked

private def box27686_3_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram776_right.bind (run row27686Orientation.signs 4 0x3270a07243717031))).map Grid.toRows)
private def box27686_3_gram784_run0 : Option (Grid 12) := box27686_3_gram784_run0Rows.map Grid.ofRows
private theorem box27686_3_gram784_run0_eq : (box27686_3_gram776_right.bind (run row27686Orientation.signs 4 0x3270a07243717031)) = box27686_3_gram784_run0 := by decide +kernel

private theorem box27686_3_gram784_run : box27686_3_gram776_right.bind (run row27686Orientation.signs 4 0x3270a07243717031) = box27686_3_gram784_run0 :=
  box27686_3_gram784_run0_eq

private def box27686_3_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram784_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram784_left : Option (Grid 12) := box27686_3_gram784_leftRows.map Grid.ofRows
private theorem box27686_3_gram784_left_eq : splitChild? row27686Orientation.signs box27686_3_gram784_run0 0 0 1 10 (145367422040525) false = box27686_3_gram784_left := by decide +kernel

private def box27686_3_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram784_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram784_right : Option (Grid 12) := box27686_3_gram784_rightRows.map Grid.ofRows
private theorem box27686_3_gram784_right_eq : splitChild? row27686Orientation.signs box27686_3_gram784_run0 0 0 1 10 (145367422040525) true = box27686_3_gram784_right := by decide +kernel

private def box27686_3_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram784_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_3_gram785_run0 : Option (Grid 12) := box27686_3_gram785_run0Rows.map Grid.ofRows
private theorem box27686_3_gram785_run0_eq : (box27686_3_gram784_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_3_gram785_run0 := by decide +kernel

private theorem box27686_3_gram785_run : box27686_3_gram784_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_3_gram785_run0 :=
  box27686_3_gram785_run0_eq

private def box27686_3_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram785_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram785_left : Option (Grid 12) := box27686_3_gram785_leftRows.map Grid.ofRows
private theorem box27686_3_gram785_left_eq : splitChild? row27686Orientation.signs box27686_3_gram785_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram785_left := by decide +kernel

private def box27686_3_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram785_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram785_right : Option (Grid 12) := box27686_3_gram785_rightRows.map Grid.ofRows
private theorem box27686_3_gram785_right_eq : splitChild? row27686Orientation.signs box27686_3_gram785_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram785_right := by decide +kernel

private def box27686_3_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram785_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a09840974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a787a380a3a0735073a07275a1a471a37153717031))).map Grid.toRows)
private def box27686_3_gram786_run0 : Option (Grid 12) := box27686_3_gram786_run0Rows.map Grid.ofRows
private theorem box27686_3_gram786_run0_eq : (box27686_3_gram785_left.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a09840974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a787a380a3a0735073a07275a1a471a37153717031)) = box27686_3_gram786_run0 := by decide +kernel

private def box27686_3_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram786_run0.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a0984097408493))).map Grid.toRows)
private def box27686_3_gram786_run32 : Option (Grid 12) := box27686_3_gram786_run32Rows.map Grid.ofRows
private theorem box27686_3_gram786_run32_eq : (box27686_3_gram786_run0.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a0984097408493)) = box27686_3_gram786_run32 := by decide +kernel

private def box27686_3_gram786_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram786_run32.bind (run row27686Orientation.signs 3 0x216561828261))).map Grid.toRows)
private def box27686_3_gram786_run64 : Option (Grid 12) := box27686_3_gram786_run64Rows.map Grid.ofRows
private theorem box27686_3_gram786_run64_eq : (box27686_3_gram786_run32.bind (run row27686Orientation.signs 3 0x216561828261)) = box27686_3_gram786_run64 := by decide +kernel

private theorem box27686_3_gram786_run : box27686_3_gram785_left.bind (run row27686Orientation.signs 67 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a09840974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a787a380a3a0735073a07275a1a471a37153717031) = box27686_3_gram786_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a09840974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a787a380a3a0735073a07275a1a471a37153717031 box27686_3_gram786_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a0984097408493 box27686_3_gram786_run32_eq (box27686_3_gram786_run64_eq))

def box27686_3_gram786 : Tree 12 := .close 67 0x21656182826186b996b861a5217482735273967287a1a621862192a042a032a021a0984082a721a78193a27382738073769287a1a0518741503184a092a032a09840974084938193a9839783a273807398439143904384715371a0515031403198a084a084903270a940984084a743a742a787a380a3a0735073a07275a1a471a37153717031
private theorem box27686_3_gram786_checked : box27686_3_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram785_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram786_run (by decide +kernel)

private def box27686_3_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram785_right.bind (run row27686Orientation.signs 32 0xa09898b69675867598a387a390a380a3a9838573a3729671957185718621762198a032a0a940213021a761a5a27382738073a6537653914363525371a051974197315031403132a06320321043a732a721a787a3a27352732173a07350739143a072607287a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_3_gram787_run0 : Option (Grid 12) := box27686_3_gram787_run0Rows.map Grid.ofRows
private theorem box27686_3_gram787_run0_eq : (box27686_3_gram785_right.bind (run row27686Orientation.signs 32 0xa09898b69675867598a387a390a380a3a9838573a3729671957185718621762198a032a0a940213021a761a5a27382738073a6537653914363525371a051974197315031403132a06320321043a732a721a787a3a27352732173a07350739143a072607287a175a1a471a371537143717031)) = box27686_3_gram787_run0 := by decide +kernel

private def box27686_3_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram787_run0.bind (run row27686Orientation.signs 25 0xa09898b69675867598a387a390a380a3a9838573a3729671957185718621762198a032a0a940213021a761a5a27382738073))).map Grid.toRows)
private def box27686_3_gram787_run32 : Option (Grid 12) := box27686_3_gram787_run32Rows.map Grid.ofRows
private theorem box27686_3_gram787_run32_eq : (box27686_3_gram787_run0.bind (run row27686Orientation.signs 25 0xa09898b69675867598a387a390a380a3a9838573a3729671957185718621762198a032a0a940213021a761a5a27382738073)) = box27686_3_gram787_run32 := by decide +kernel

private theorem box27686_3_gram787_run : box27686_3_gram785_right.bind (run row27686Orientation.signs 57 0xa09898b69675867598a387a390a380a3a9838573a3729671957185718621762198a032a0a940213021a761a5a27382738073a6537653914363525371a051974197315031403132a06320321043a732a721a787a3a27352732173a07350739143a072607287a175a1a471a371537143717031) = box27686_3_gram787_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa09898b69675867598a387a390a380a3a9838573a3729671957185718621762198a032a0a940213021a761a5a27382738073a6537653914363525371a051974197315031403132a06320321043a732a721a787a3a27352732173a07350739143a072607287a175a1a471a371537143717031 box27686_3_gram787_run0_eq (box27686_3_gram787_run32_eq)

def box27686_3_gram787 : Tree 12 := .close 57 0xa09898b69675867598a387a390a380a3a9838573a3729671957185718621762198a032a0a940213021a761a5a27382738073a6537653914363525371a051974197315031403132a06320321043a732a721a787a3a27352732173a07350739143a072607287a175a1a471a371537143717031
private theorem box27686_3_gram787_checked : box27686_3_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram785_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram787_run (by decide +kernel)

def box27686_3_gram785 : Tree 12 := .split 1 0x75a1 1 7 (-50712489381561) box27686_3_gram786 box27686_3_gram787
private theorem box27686_3_gram785_checked : box27686_3_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram784_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram785_run box27686_3_gram785_left_eq box27686_3_gram785_right_eq box27686_3_gram786_checked box27686_3_gram787_checked

private def box27686_3_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram784_right.bind (run row27686Orientation.signs 32 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031a62132a02130321043a721a761a5a273a372a0515031a62132a02130321021a7a27354715371a05132a0213032a761a5a675a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_3_gram788_run0 : Option (Grid 12) := box27686_3_gram788_run0Rows.map Grid.ofRows
private theorem box27686_3_gram788_run0_eq : (box27686_3_gram784_right.bind (run row27686Orientation.signs 32 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031a62132a02130321043a721a761a5a273a372a0515031a62132a02130321021a7a27354715371a05132a0213032a761a5a675a273a073507387a175a1a471a371)) = box27686_3_gram788_run0 := by decide +kernel

private def box27686_3_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram788_run0.bind (run row27686Orientation.signs 32 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031))).map Grid.toRows)
private def box27686_3_gram788_run32 : Option (Grid 12) := box27686_3_gram788_run32Rows.map Grid.ofRows
private theorem box27686_3_gram788_run32_eq : (box27686_3_gram788_run0.bind (run row27686Orientation.signs 32 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031)) = box27686_3_gram788_run32 := by decide +kernel

private def box27686_3_gram788_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram788_run32.bind (run row27686Orientation.signs 32 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a6514031))).map Grid.toRows)
private def box27686_3_gram788_run64 : Option (Grid 12) := box27686_3_gram788_run64Rows.map Grid.ofRows
private theorem box27686_3_gram788_run64_eq : (box27686_3_gram788_run32.bind (run row27686Orientation.signs 32 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a6514031)) = box27686_3_gram788_run64 := by decide +kernel

private def box27686_3_gram788_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram788_run64.bind (run row27686Orientation.signs 5 0xa283a273a382a3728261))).map Grid.toRows)
private def box27686_3_gram788_run96 : Option (Grid 12) := box27686_3_gram788_run96Rows.map Grid.ofRows
private theorem box27686_3_gram788_run96_eq : (box27686_3_gram788_run64.bind (run row27686Orientation.signs 5 0xa283a273a382a3728261)) = box27686_3_gram788_run96 := by decide +kernel

private theorem box27686_3_gram788_run : box27686_3_gram784_right.bind (run row27686Orientation.signs 101 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031a62132a02130321043a721a761a5a273a372a0515031a62132a02130321021a7a27354715371a05132a0213032a761a5a675a273a073507387a175a1a471a371) = box27686_3_gram788_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031a62132a02130321043a721a761a5a273a372a0515031a62132a02130321021a7a27354715371a05132a0213032a761a5a675a273a073507387a175a1a471a371 box27686_3_gram788_run0_eq (run_from_eq row27686Orientation.signs 32 37 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031 box27686_3_gram788_run32_eq (run_from_eq row27686Orientation.signs 32 5 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a6514031 box27686_3_gram788_run64_eq (box27686_3_gram788_run96_eq)))

def box27686_3_gram788 : Tree 12 := .close 101 0xa283a273a382a3728261321086b996b821a798b661a5a2738273a372a671967186717621984091402130321084a721a761a587a380a3a273807397539143a3728732a6718261a65140318621762195402130321043a721a761a5a273a372a6712130321021a76175a2738273a37276212130321021a7a273a3722130321021a761a5a27376a2a3724031a62132a02130321043a721a761a5a273a372a0515031a62132a02130321021a7a27354715371a05132a0213032a761a5a675a273a073507387a175a1a471a371
private theorem box27686_3_gram788_checked : box27686_3_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram784_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram788_run (by decide +kernel)

def box27686_3_gram784 : Tree 12 := .split 4 0x3270a07243717031 1 10 (145367422040525) box27686_3_gram785 box27686_3_gram788
private theorem box27686_3_gram784_checked : box27686_3_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram784_run box27686_3_gram784_left_eq box27686_3_gram784_right_eq box27686_3_gram785_checked box27686_3_gram788_checked

def box27686_3_gram776 : Tree 12 := .split 6 0x9230a94143a761a5a471a371 3 7 (71240777592911) box27686_3_gram777 box27686_3_gram784
theorem box27686_3_gram776_checked : box27686_3_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram766_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram776_run box27686_3_gram776_left_eq box27686_3_gram776_right_eq box27686_3_gram777_checked box27686_3_gram784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

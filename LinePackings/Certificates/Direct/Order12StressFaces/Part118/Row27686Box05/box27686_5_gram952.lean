module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram898_right.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_5_gram952_run0 : Option (Grid 12) := box27686_5_gram952_run0Rows.map Grid.ofRows
private theorem box27686_5_gram952_run0_eq : (box27686_5_gram898_right.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_5_gram952_run0 := by decide +kernel

private theorem box27686_5_gram952_run : box27686_5_gram898_right.bind (run row27686Orientation.signs 1 0x61a5) = box27686_5_gram952_run0 :=
  box27686_5_gram952_run0_eq

private def box27686_5_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram952_run0 0 0 1 7 (-89324942541693) false).map Grid.toRows)
private def box27686_5_gram952_left : Option (Grid 12) := box27686_5_gram952_leftRows.map Grid.ofRows
private theorem box27686_5_gram952_left_eq : splitChild? row27686Orientation.signs box27686_5_gram952_run0 0 0 1 7 (-89324942541693) false = box27686_5_gram952_left := by decide +kernel

private def box27686_5_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram952_run0 0 0 1 7 (-89324942541693) true).map Grid.toRows)
private def box27686_5_gram952_right : Option (Grid 12) := box27686_5_gram952_rightRows.map Grid.ofRows
private theorem box27686_5_gram952_right_eq : splitChild? row27686Orientation.signs box27686_5_gram952_run0 0 0 1 7 (-89324942541693) true = box27686_5_gram952_right := by decide +kernel

private def box27686_5_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram952_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_5_gram953_run0 : Option (Grid 12) := box27686_5_gram953_run0Rows.map Grid.ofRows
private theorem box27686_5_gram953_run0_eq : (box27686_5_gram952_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_5_gram953_run0 := by decide +kernel

private theorem box27686_5_gram953_run : box27686_5_gram952_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_5_gram953_run0 :=
  box27686_5_gram953_run0_eq

def box27686_5_gram953 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_5_gram953_checked : box27686_5_gram953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram952_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram953_run (by decide +kernel)

private theorem box27686_5_gram954_run : box27686_5_gram952_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram952_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram952_right

private def box27686_5_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram952_right 0 0 3 7 (156536074337516) false).map Grid.toRows)
private def box27686_5_gram954_left : Option (Grid 12) := box27686_5_gram954_leftRows.map Grid.ofRows
private theorem box27686_5_gram954_left_eq : splitChild? row27686Orientation.signs box27686_5_gram952_right 0 0 3 7 (156536074337516) false = box27686_5_gram954_left := by decide +kernel

private def box27686_5_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram952_right 0 0 3 7 (156536074337516) true).map Grid.toRows)
private def box27686_5_gram954_right : Option (Grid 12) := box27686_5_gram954_rightRows.map Grid.ofRows
private theorem box27686_5_gram954_right_eq : splitChild? row27686Orientation.signs box27686_5_gram952_right 0 0 3 7 (156536074337516) true = box27686_5_gram954_right := by decide +kernel

private theorem box27686_5_gram955_run : box27686_5_gram954_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram954_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram954_left

private def box27686_5_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram954_left 0 0 1 10 (157744806918971) false).map Grid.toRows)
private def box27686_5_gram955_left : Option (Grid 12) := box27686_5_gram955_leftRows.map Grid.ofRows
private theorem box27686_5_gram955_left_eq : splitChild? row27686Orientation.signs box27686_5_gram954_left 0 0 1 10 (157744806918971) false = box27686_5_gram955_left := by decide +kernel

private def box27686_5_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram954_left 0 0 1 10 (157744806918971) true).map Grid.toRows)
private def box27686_5_gram955_right : Option (Grid 12) := box27686_5_gram955_rightRows.map Grid.ofRows
private theorem box27686_5_gram955_right_eq : splitChild? row27686Orientation.signs box27686_5_gram954_left 0 0 1 10 (157744806918971) true = box27686_5_gram955_right := by decide +kernel

private def box27686_5_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram955_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_5_gram956_run0 : Option (Grid 12) := box27686_5_gram956_run0Rows.map Grid.ofRows
private theorem box27686_5_gram956_run0_eq : (box27686_5_gram955_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_5_gram956_run0 := by decide +kernel

private theorem box27686_5_gram956_run : box27686_5_gram955_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_5_gram956_run0 :=
  box27686_5_gram956_run0_eq

private def box27686_5_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram956_run0 0 0 1 7 (-52807798819821) false).map Grid.toRows)
private def box27686_5_gram956_left : Option (Grid 12) := box27686_5_gram956_leftRows.map Grid.ofRows
private theorem box27686_5_gram956_left_eq : splitChild? row27686Orientation.signs box27686_5_gram956_run0 0 0 1 7 (-52807798819821) false = box27686_5_gram956_left := by decide +kernel

private def box27686_5_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram956_run0 0 0 1 7 (-52807798819821) true).map Grid.toRows)
private def box27686_5_gram956_right : Option (Grid 12) := box27686_5_gram956_rightRows.map Grid.ofRows
private theorem box27686_5_gram956_right_eq : splitChild? row27686Orientation.signs box27686_5_gram956_run0 0 0 1 7 (-52807798819821) true = box27686_5_gram956_right := by decide +kernel

private def box27686_5_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram956_left.bind (run row27686Orientation.signs 12 0x60212130321021303210213032109230213075a132717531))).map Grid.toRows)
private def box27686_5_gram957_run0 : Option (Grid 12) := box27686_5_gram957_run0Rows.map Grid.ofRows
private theorem box27686_5_gram957_run0_eq : (box27686_5_gram956_left.bind (run row27686Orientation.signs 12 0x60212130321021303210213032109230213075a132717531)) = box27686_5_gram957_run0 := by decide +kernel

private theorem box27686_5_gram957_run : box27686_5_gram956_left.bind (run row27686Orientation.signs 12 0x60212130321021303210213032109230213075a132717531) = box27686_5_gram957_run0 :=
  box27686_5_gram957_run0_eq

private def box27686_5_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram957_run0 0 0 3 7 (132356016076618) false).map Grid.toRows)
private def box27686_5_gram957_left : Option (Grid 12) := box27686_5_gram957_leftRows.map Grid.ofRows
private theorem box27686_5_gram957_left_eq : splitChild? row27686Orientation.signs box27686_5_gram957_run0 0 0 3 7 (132356016076618) false = box27686_5_gram957_left := by decide +kernel

private def box27686_5_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram957_run0 0 0 3 7 (132356016076618) true).map Grid.toRows)
private def box27686_5_gram957_right : Option (Grid 12) := box27686_5_gram957_rightRows.map Grid.ofRows
private theorem box27686_5_gram957_right_eq : splitChild? row27686Orientation.signs box27686_5_gram957_run0 0 0 3 7 (132356016076618) true = box27686_5_gram957_right := by decide +kernel

private def box27686_5_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram957_left.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_5_gram958_run0 : Option (Grid 12) := box27686_5_gram958_run0Rows.map Grid.ofRows
private theorem box27686_5_gram958_run0_eq : (box27686_5_gram957_left.bind (run row27686Orientation.signs 1 0xa273)) = box27686_5_gram958_run0 := by decide +kernel

private theorem box27686_5_gram958_run : box27686_5_gram957_left.bind (run row27686Orientation.signs 1 0xa273) = box27686_5_gram958_run0 :=
  box27686_5_gram958_run0_eq

private def box27686_5_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram958_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram958_left : Option (Grid 12) := box27686_5_gram958_leftRows.map Grid.ofRows
private theorem box27686_5_gram958_left_eq : splitChild? row27686Orientation.signs box27686_5_gram958_run0 0 0 1 10 (134169114948800) false = box27686_5_gram958_left := by decide +kernel

private def box27686_5_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram958_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram958_right : Option (Grid 12) := box27686_5_gram958_rightRows.map Grid.ofRows
private theorem box27686_5_gram958_right_eq : splitChild? row27686Orientation.signs box27686_5_gram958_run0 0 0 1 10 (134169114948800) true = box27686_5_gram958_right := by decide +kernel

private def box27686_5_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram958_left.bind (run row27686Orientation.signs 16 0x42a1a451543143a7a451a351543143a750735371a3517051a94175a1a471a271))).map Grid.toRows)
private def box27686_5_gram959_run0 : Option (Grid 12) := box27686_5_gram959_run0Rows.map Grid.ofRows
private theorem box27686_5_gram959_run0_eq : (box27686_5_gram958_left.bind (run row27686Orientation.signs 16 0x42a1a451543143a7a451a351543143a750735371a3517051a94175a1a471a271)) = box27686_5_gram959_run0 := by decide +kernel

private theorem box27686_5_gram959_run : box27686_5_gram958_left.bind (run row27686Orientation.signs 16 0x42a1a451543143a7a451a351543143a750735371a3517051a94175a1a471a271) = box27686_5_gram959_run0 :=
  box27686_5_gram959_run0_eq

private def box27686_5_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram959_run0 0 0 1 7 (-71066370680757) false).map Grid.toRows)
private def box27686_5_gram959_left : Option (Grid 12) := box27686_5_gram959_leftRows.map Grid.ofRows
private theorem box27686_5_gram959_left_eq : splitChild? row27686Orientation.signs box27686_5_gram959_run0 0 0 1 7 (-71066370680757) false = box27686_5_gram959_left := by decide +kernel

private def box27686_5_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram959_run0 0 0 1 7 (-71066370680757) true).map Grid.toRows)
private def box27686_5_gram959_right : Option (Grid 12) := box27686_5_gram959_rightRows.map Grid.ofRows
private theorem box27686_5_gram959_right_eq : splitChild? row27686Orientation.signs box27686_5_gram959_run0 0 0 1 7 (-71066370680757) true = box27686_5_gram959_right := by decide +kernel

private def box27686_5_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram959_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_5_gram960_run0 : Option (Grid 12) := box27686_5_gram960_run0Rows.map Grid.ofRows
private theorem box27686_5_gram960_run0_eq : (box27686_5_gram959_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_5_gram960_run0 := by decide +kernel

private theorem box27686_5_gram960_run : box27686_5_gram959_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_5_gram960_run0 :=
  box27686_5_gram960_run0_eq

def box27686_5_gram960 : Tree 12 := .close 2 0xa7517531
private theorem box27686_5_gram960_checked : box27686_5_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram959_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram960_run (by decide +kernel)

private def box27686_5_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram959_right.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a0515031403198a0a94043a7a375a17587a3a07375a1a47154715371a4514351a05154315031a375a17580736472a37275a154a1a471a3716371537143714271973187317031))).map Grid.toRows)
private def box27686_5_gram961_run0 : Option (Grid 12) := box27686_5_gram961_run0Rows.map Grid.ofRows
private theorem box27686_5_gram961_run0_eq : (box27686_5_gram959_right.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a0515031403198a0a94043a7a375a17587a3a07375a1a47154715371a4514351a05154315031a375a17580736472a37275a154a1a471a3716371537143714271973187317031)) = box27686_5_gram961_run0 := by decide +kernel

private def box27686_5_gram961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram961_run0.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a05150314031))).map Grid.toRows)
private def box27686_5_gram961_run32 : Option (Grid 12) := box27686_5_gram961_run32Rows.map Grid.ofRows
private theorem box27686_5_gram961_run32_eq : (box27686_5_gram961_run0.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a05150314031)) = box27686_5_gram961_run32 := by decide +kernel

private def box27686_5_gram961_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram961_run32.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0))).map Grid.toRows)
private def box27686_5_gram961_run64 : Option (Grid 12) := box27686_5_gram961_run64Rows.map Grid.ofRows
private theorem box27686_5_gram961_run64_eq : (box27686_5_gram961_run32.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0)) = box27686_5_gram961_run64 := by decide +kernel

private def box27686_5_gram961_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram961_run64.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540))).map Grid.toRows)
private def box27686_5_gram961_run96 : Option (Grid 12) := box27686_5_gram961_run96Rows.map Grid.ofRows
private theorem box27686_5_gram961_run96_eq : (box27686_5_gram961_run64.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540)) = box27686_5_gram961_run96 := by decide +kernel

private def box27686_5_gram961_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram961_run96.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a351))).map Grid.toRows)
private def box27686_5_gram961_run128 : Option (Grid 12) := box27686_5_gram961_run128Rows.map Grid.ofRows
private theorem box27686_5_gram961_run128_eq : (box27686_5_gram961_run96.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a351)) = box27686_5_gram961_run128 := by decide +kernel

private def box27686_5_gram961_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram961_run128.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a051))).map Grid.toRows)
private def box27686_5_gram961_run160 : Option (Grid 12) := box27686_5_gram961_run160Rows.map Grid.ofRows
private theorem box27686_5_gram961_run160_eq : (box27686_5_gram961_run128.bind (run row27686Orientation.signs 32 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a051)) = box27686_5_gram961_run160 := by decide +kernel

private def box27686_5_gram961_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram961_run160.bind (run row27686Orientation.signs 29 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051))).map Grid.toRows)
private def box27686_5_gram961_run192 : Option (Grid 12) := box27686_5_gram961_run192Rows.map Grid.ofRows
private theorem box27686_5_gram961_run192_eq : (box27686_5_gram961_run160.bind (run row27686Orientation.signs 29 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051)) = box27686_5_gram961_run192 := by decide +kernel

private theorem box27686_5_gram961_run : box27686_5_gram959_right.bind (run row27686Orientation.signs 221 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a0515031403198a0a94043a7a375a17587a3a07375a1a47154715371a4514351a05154315031a375a17580736472a37275a154a1a471a3716371537143714271973187317031) = box27686_5_gram961_run192 :=
  run_from_eq row27686Orientation.signs 32 189 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a0515031403198a0a94043a7a375a17587a3a07375a1a47154715371a4514351a05154315031a375a17580736472a37275a154a1a471a3716371537143714271973187317031 box27686_5_gram961_run0_eq (run_from_eq row27686Orientation.signs 32 157 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a05150314031 box27686_5_gram961_run32_eq (run_from_eq row27686Orientation.signs 32 125 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0 box27686_5_gram961_run64_eq (run_from_eq row27686Orientation.signs 32 93 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540 box27686_5_gram961_run96_eq (run_from_eq row27686Orientation.signs 32 61 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a351 box27686_5_gram961_run128_eq (run_from_eq row27686Orientation.signs 32 29 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a051 box27686_5_gram961_run160_eq (box27686_5_gram961_run192_eq))))))

def box27686_5_gram961 : Tree 12 := .close 221 0x76217680618061502130321086b960a996b887a571a5a685a174217481938543914380436182967260728642764275a1a471427132714351a051503184a092a08490a980a480a94098408240862086b985a754a743a782a742a787a5a17421748193975364538543914380439672764275a1a4715471a351a05170518741534192315031403184a092a082a08490a980a4809840954063b9b39885a754a743a742a787a5a175819397836453854391438043967275a1a471a3518741534154319231403184a092a08490a980a480984085a743a787a597537653854391438043a271a3514351a051874154315031403184a08490a48098409540632085a743a787a5a1758543804360729571a47154715371a35170518741403184a08490a480984085a743a787a585439143804375a1a05187415431403184a0a4908490984085a743a7a1758493a983807387a175a1a471a3514351a0515031403184a0a49043a7a37587a38493a983807354715371a3514351a0515031403198a0a94043a7a375a17587a3a07375a1a47154715371a4514351a05154315031a375a17580736472a37275a154a1a471a3716371537143714271973187317031
private theorem box27686_5_gram961_checked : box27686_5_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram959_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram961_run (by decide +kernel)

def box27686_5_gram959 : Tree 12 := .split 16 0x42a1a451543143a7a451a351543143a750735371a3517051a94175a1a471a271 1 7 (-71066370680757) box27686_5_gram960 box27686_5_gram961
private theorem box27686_5_gram959_checked : box27686_5_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram958_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram959_run box27686_5_gram959_left_eq box27686_5_gram959_right_eq box27686_5_gram960_checked box27686_5_gram961_checked

private def box27686_5_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram958_right.bind (run row27686Orientation.signs 2 0x753171a5))).map Grid.toRows)
private def box27686_5_gram962_run0 : Option (Grid 12) := box27686_5_gram962_run0Rows.map Grid.ofRows
private theorem box27686_5_gram962_run0_eq : (box27686_5_gram958_right.bind (run row27686Orientation.signs 2 0x753171a5)) = box27686_5_gram962_run0 := by decide +kernel

private theorem box27686_5_gram962_run : box27686_5_gram958_right.bind (run row27686Orientation.signs 2 0x753171a5) = box27686_5_gram962_run0 :=
  box27686_5_gram962_run0_eq

def box27686_5_gram962 : Tree 12 := .close 2 0x753171a5
private theorem box27686_5_gram962_checked : box27686_5_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram958_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram962_run (by decide +kernel)

def box27686_5_gram958 : Tree 12 := .split 1 0xa273 1 10 (134169114948800) box27686_5_gram959 box27686_5_gram962
private theorem box27686_5_gram958_checked : box27686_5_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram957_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram958_run box27686_5_gram958_left_eq box27686_5_gram958_right_eq box27686_5_gram959_checked box27686_5_gram962_checked

private def box27686_5_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram957_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_5_gram963_run0 : Option (Grid 12) := box27686_5_gram963_run0Rows.map Grid.ofRows
private theorem box27686_5_gram963_run0_eq : (box27686_5_gram957_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_5_gram963_run0 := by decide +kernel

private theorem box27686_5_gram963_run : box27686_5_gram957_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_5_gram963_run0 :=
  box27686_5_gram963_run0_eq

def box27686_5_gram963 : Tree 12 := .close 2 0xa1757531
private theorem box27686_5_gram963_checked : box27686_5_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram957_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram963_run (by decide +kernel)

def box27686_5_gram957 : Tree 12 := .split 12 0x60212130321021303210213032109230213075a132717531 3 7 (132356016076618) box27686_5_gram958 box27686_5_gram963
private theorem box27686_5_gram957_checked : box27686_5_gram957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram956_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram957_run box27686_5_gram957_left_eq box27686_5_gram957_right_eq box27686_5_gram958_checked box27686_5_gram963_checked

private theorem box27686_5_gram964_run : box27686_5_gram956_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram956_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram956_right

private def box27686_5_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram956_right 0 0 3 7 (132356016076618) false).map Grid.toRows)
private def box27686_5_gram964_left : Option (Grid 12) := box27686_5_gram964_leftRows.map Grid.ofRows
private theorem box27686_5_gram964_left_eq : splitChild? row27686Orientation.signs box27686_5_gram956_right 0 0 3 7 (132356016076618) false = box27686_5_gram964_left := by decide +kernel

private def box27686_5_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram956_right 0 0 3 7 (132356016076618) true).map Grid.toRows)
private def box27686_5_gram964_right : Option (Grid 12) := box27686_5_gram964_rightRows.map Grid.ofRows
private theorem box27686_5_gram964_right_eq : splitChild? row27686Orientation.signs box27686_5_gram956_right 0 0 3 7 (132356016076618) true = box27686_5_gram964_right := by decide +kernel

private theorem box27686_5_gram965_run : box27686_5_gram964_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram964_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram964_left

private def box27686_5_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram964_left 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram965_left : Option (Grid 12) := box27686_5_gram965_leftRows.map Grid.ofRows
private theorem box27686_5_gram965_left_eq : splitChild? row27686Orientation.signs box27686_5_gram964_left 0 0 1 10 (134169114948800) false = box27686_5_gram965_left := by decide +kernel

private def box27686_5_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram964_left 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram965_right : Option (Grid 12) := box27686_5_gram965_rightRows.map Grid.ofRows
private theorem box27686_5_gram965_right_eq : splitChild? row27686Orientation.signs box27686_5_gram964_left 0 0 1 10 (134169114948800) true = box27686_5_gram965_right := by decide +kernel

private theorem box27686_5_gram966_run : box27686_5_gram965_left.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram965_left :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram965_left

private def box27686_5_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram965_left 0 0 1 7 (-34549226958885) false).map Grid.toRows)
private def box27686_5_gram966_left : Option (Grid 12) := box27686_5_gram966_leftRows.map Grid.ofRows
private theorem box27686_5_gram966_left_eq : splitChild? row27686Orientation.signs box27686_5_gram965_left 0 0 1 7 (-34549226958885) false = box27686_5_gram966_left := by decide +kernel

private def box27686_5_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram965_left 0 0 1 7 (-34549226958885) true).map Grid.toRows)
private def box27686_5_gram966_right : Option (Grid 12) := box27686_5_gram966_rightRows.map Grid.ofRows
private theorem box27686_5_gram966_right_eq : splitChild? row27686Orientation.signs box27686_5_gram965_left 0 0 1 7 (-34549226958885) true = box27686_5_gram966_right := by decide +kernel

private def box27686_5_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram966_left.bind (run row27686Orientation.signs 13 0xa271923021303270a051705132a7a273507375a1a471a3717031))).map Grid.toRows)
private def box27686_5_gram967_run0 : Option (Grid 12) := box27686_5_gram967_run0Rows.map Grid.ofRows
private theorem box27686_5_gram967_run0_eq : (box27686_5_gram966_left.bind (run row27686Orientation.signs 13 0xa271923021303270a051705132a7a273507375a1a471a3717031)) = box27686_5_gram967_run0 := by decide +kernel

private theorem box27686_5_gram967_run : box27686_5_gram966_left.bind (run row27686Orientation.signs 13 0xa271923021303270a051705132a7a273507375a1a471a3717031) = box27686_5_gram967_run0 :=
  box27686_5_gram967_run0_eq

private def box27686_5_gram967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram967_run0 0 0 3 7 (120265986946169) false).map Grid.toRows)
private def box27686_5_gram967_left : Option (Grid 12) := box27686_5_gram967_leftRows.map Grid.ofRows
private theorem box27686_5_gram967_left_eq : splitChild? row27686Orientation.signs box27686_5_gram967_run0 0 0 3 7 (120265986946169) false = box27686_5_gram967_left := by decide +kernel

private def box27686_5_gram967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram967_run0 0 0 3 7 (120265986946169) true).map Grid.toRows)
private def box27686_5_gram967_right : Option (Grid 12) := box27686_5_gram967_rightRows.map Grid.ofRows
private theorem box27686_5_gram967_right_eq : splitChild? row27686Orientation.signs box27686_5_gram967_run0 0 0 3 7 (120265986946169) true = box27686_5_gram967_right := by decide +kernel

private def box27686_5_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram967_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270))).map Grid.toRows)
private def box27686_5_gram968_run0 : Option (Grid 12) := box27686_5_gram968_run0Rows.map Grid.ofRows
private theorem box27686_5_gram968_run0_eq : (box27686_5_gram967_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270)) = box27686_5_gram968_run0 := by decide +kernel

private theorem box27686_5_gram968_run : box27686_5_gram967_left.bind (run row27686Orientation.signs 5 0x213032a7a37170313270) = box27686_5_gram968_run0 :=
  box27686_5_gram968_run0_eq

private def box27686_5_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram968_run0 0 0 1 10 (122381268963715) false).map Grid.toRows)
private def box27686_5_gram968_left : Option (Grid 12) := box27686_5_gram968_leftRows.map Grid.ofRows
private theorem box27686_5_gram968_left_eq : splitChild? row27686Orientation.signs box27686_5_gram968_run0 0 0 1 10 (122381268963715) false = box27686_5_gram968_left := by decide +kernel

private def box27686_5_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram968_run0 0 0 1 10 (122381268963715) true).map Grid.toRows)
private def box27686_5_gram968_right : Option (Grid 12) := box27686_5_gram968_rightRows.map Grid.ofRows
private theorem box27686_5_gram968_right_eq : splitChild? row27686Orientation.signs box27686_5_gram968_run0 0 0 1 10 (122381268963715) true = box27686_5_gram968_right := by decide +kernel

private def box27686_5_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram968_left.bind (run row27686Orientation.signs 32 0x7692967292a0984097537692a271602184a092a08490a980a940984095402130a271a05195415031327097835471537170514031984084a743a7807387a175a1a471a371))).map Grid.toRows)
private def box27686_5_gram969_run0 : Option (Grid 12) := box27686_5_gram969_run0Rows.map Grid.ofRows
private theorem box27686_5_gram969_run0_eq : (box27686_5_gram968_left.bind (run row27686Orientation.signs 32 0x7692967292a0984097537692a271602184a092a08490a980a940984095402130a271a05195415031327097835471537170514031984084a743a7807387a175a1a471a371)) = box27686_5_gram969_run0 := by decide +kernel

private def box27686_5_gram969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram969_run0.bind (run row27686Orientation.signs 2 0x76929672))).map Grid.toRows)
private def box27686_5_gram969_run32 : Option (Grid 12) := box27686_5_gram969_run32Rows.map Grid.ofRows
private theorem box27686_5_gram969_run32_eq : (box27686_5_gram969_run0.bind (run row27686Orientation.signs 2 0x76929672)) = box27686_5_gram969_run32 := by decide +kernel

private theorem box27686_5_gram969_run : box27686_5_gram968_left.bind (run row27686Orientation.signs 34 0x7692967292a0984097537692a271602184a092a08490a980a940984095402130a271a05195415031327097835471537170514031984084a743a7807387a175a1a471a371) = box27686_5_gram969_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x7692967292a0984097537692a271602184a092a08490a980a940984095402130a271a05195415031327097835471537170514031984084a743a7807387a175a1a471a371 box27686_5_gram969_run0_eq (box27686_5_gram969_run32_eq)

private def box27686_5_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram969_run32 0 0 1 7 (-43678512889353) false).map Grid.toRows)
private def box27686_5_gram969_left : Option (Grid 12) := box27686_5_gram969_leftRows.map Grid.ofRows
private theorem box27686_5_gram969_left_eq : splitChild? row27686Orientation.signs box27686_5_gram969_run32 0 0 1 7 (-43678512889353) false = box27686_5_gram969_left := by decide +kernel

private def box27686_5_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram969_run32 0 0 1 7 (-43678512889353) true).map Grid.toRows)
private def box27686_5_gram969_right : Option (Grid 12) := box27686_5_gram969_rightRows.map Grid.ofRows
private theorem box27686_5_gram969_right_eq : splitChild? row27686Orientation.signs box27686_5_gram969_run32 0 0 1 7 (-43678512889353) true = box27686_5_gram969_right := by decide +kernel

private def box27686_5_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram969_left.bind (run row27686Orientation.signs 32 0x861086b960a996b89675617580a4a08481939783867381738073984376929672a07260726352615287a152a195715271705187419731923184a092a08490a980a48032702130632086b943a732a721a79174819397838173a07380739143607287a175a1a471a37163714371a271705175317031))).map Grid.toRows)
private def box27686_5_gram970_run0 : Option (Grid 12) := box27686_5_gram970_run0Rows.map Grid.ofRows
private theorem box27686_5_gram970_run0_eq : (box27686_5_gram969_left.bind (run row27686Orientation.signs 32 0x861086b960a996b89675617580a4a08481939783867381738073984376929672a07260726352615287a152a195715271705187419731923184a092a08490a980a48032702130632086b943a732a721a79174819397838173a07380739143607287a175a1a471a37163714371a271705175317031)) = box27686_5_gram970_run0 := by decide +kernel

private def box27686_5_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram970_run0.bind (run row27686Orientation.signs 26 0x861086b960a996b89675617580a4a08481939783867381738073984376929672a07260726352615287a152a19571527170518741))).map Grid.toRows)
private def box27686_5_gram970_run32 : Option (Grid 12) := box27686_5_gram970_run32Rows.map Grid.ofRows
private theorem box27686_5_gram970_run32_eq : (box27686_5_gram970_run0.bind (run row27686Orientation.signs 26 0x861086b960a996b89675617580a4a08481939783867381738073984376929672a07260726352615287a152a19571527170518741)) = box27686_5_gram970_run32 := by decide +kernel

private theorem box27686_5_gram970_run : box27686_5_gram969_left.bind (run row27686Orientation.signs 58 0x861086b960a996b89675617580a4a08481939783867381738073984376929672a07260726352615287a152a195715271705187419731923184a092a08490a980a48032702130632086b943a732a721a79174819397838173a07380739143607287a175a1a471a37163714371a271705175317031) = box27686_5_gram970_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x861086b960a996b89675617580a4a08481939783867381738073984376929672a07260726352615287a152a195715271705187419731923184a092a08490a980a48032702130632086b943a732a721a79174819397838173a07380739143607287a175a1a471a37163714371a271705175317031 box27686_5_gram970_run0_eq (box27686_5_gram970_run32_eq)

def box27686_5_gram970 : Tree 12 := .close 58 0x861086b960a996b89675617580a4a08481939783867381738073984376929672a07260726352615287a152a195715271705187419731923184a092a08490a980a48032702130632086b943a732a721a79174819397838173a07380739143607287a175a1a471a37163714371a271705175317031
private theorem box27686_5_gram970_checked : box27686_5_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram969_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram970_run (by decide +kernel)

private def box27686_5_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram969_right.bind (run row27686Orientation.signs 22 0x2186617582a38673a3726352a271527176218230213063206120321032a721a7607275a1a3716371a2717031))).map Grid.toRows)
private def box27686_5_gram971_run0 : Option (Grid 12) := box27686_5_gram971_run0Rows.map Grid.ofRows
private theorem box27686_5_gram971_run0_eq : (box27686_5_gram969_right.bind (run row27686Orientation.signs 22 0x2186617582a38673a3726352a271527176218230213063206120321032a721a7607275a1a3716371a2717031)) = box27686_5_gram971_run0 := by decide +kernel

private theorem box27686_5_gram971_run : box27686_5_gram969_right.bind (run row27686Orientation.signs 22 0x2186617582a38673a3726352a271527176218230213063206120321032a721a7607275a1a3716371a2717031) = box27686_5_gram971_run0 :=
  box27686_5_gram971_run0_eq

def box27686_5_gram971 : Tree 12 := .close 22 0x2186617582a38673a3726352a271527176218230213063206120321032a721a7607275a1a3716371a2717031
private theorem box27686_5_gram971_checked : box27686_5_gram971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram969_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram971_run (by decide +kernel)

def box27686_5_gram969 : Tree 12 := .split 34 0x7692967292a0984097537692a271602184a092a08490a980a940984095402130a271a05195415031327097835471537170514031984084a743a7807387a175a1a471a371 1 7 (-43678512889353) box27686_5_gram970 box27686_5_gram971
private theorem box27686_5_gram969_checked : box27686_5_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram968_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram969_run box27686_5_gram969_left_eq box27686_5_gram969_right_eq box27686_5_gram970_checked box27686_5_gram971_checked

private def box27686_5_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram968_right.bind (run row27686Orientation.signs 12 0x10a3a372a271321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_5_gram972_run0 : Option (Grid 12) := box27686_5_gram972_run0Rows.map Grid.ofRows
private theorem box27686_5_gram972_run0_eq : (box27686_5_gram968_right.bind (run row27686Orientation.signs 12 0x10a3a372a271321021a7a2712130321032a721a7a371a271)) = box27686_5_gram972_run0 := by decide +kernel

private theorem box27686_5_gram972_run : box27686_5_gram968_right.bind (run row27686Orientation.signs 12 0x10a3a372a271321021a7a2712130321032a721a7a371a271) = box27686_5_gram972_run0 :=
  box27686_5_gram972_run0_eq

def box27686_5_gram972 : Tree 12 := .close 12 0x10a3a372a271321021a7a2712130321032a721a7a371a271
private theorem box27686_5_gram972_checked : box27686_5_gram972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram968_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram972_run (by decide +kernel)

def box27686_5_gram968 : Tree 12 := .split 5 0x213032a7a37170313270 1 10 (122381268963715) box27686_5_gram969 box27686_5_gram972
private theorem box27686_5_gram968_checked : box27686_5_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram967_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram968_run box27686_5_gram968_left_eq box27686_5_gram968_right_eq box27686_5_gram969_checked box27686_5_gram972_checked

private def box27686_5_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram967_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a098402130321061a58073975387a2a62184a082a084909840213063203210a073807387a2a372615282a19571a2715271954154315231403182a032708230213084a743a732a7a0738073975391435471a37153714371873175317031))).map Grid.toRows)
private def box27686_5_gram973_run0 : Option (Grid 12) := box27686_5_gram973_run0Rows.map Grid.ofRows
private theorem box27686_5_gram973_run0_eq : (box27686_5_gram967_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a098402130321061a58073975387a2a62184a082a084909840213063203210a073807387a2a372615282a19571a2715271954154315231403182a032708230213084a743a732a7a0738073975391435471a37153714371873175317031)) = box27686_5_gram973_run0 := by decide +kernel

private def box27686_5_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram973_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563758621762182a098402130321061a58073975387a2a62184a082a08490984021306320))).map Grid.toRows)
private def box27686_5_gram973_run32 : Option (Grid 12) := box27686_5_gram973_run32Rows.map Grid.ofRows
private theorem box27686_5_gram973_run32_eq : (box27686_5_gram973_run0.bind (run row27686Orientation.signs 23 0x63b996b8b39898b6967563758621762182a098402130321061a58073975387a2a62184a082a08490984021306320)) = box27686_5_gram973_run32 := by decide +kernel

private theorem box27686_5_gram973_run : box27686_5_gram967_right.bind (run row27686Orientation.signs 55 0x63b996b8b39898b6967563758621762182a098402130321061a58073975387a2a62184a082a084909840213063203210a073807387a2a372615282a19571a2715271954154315231403182a032708230213084a743a732a7a0738073975391435471a37153714371873175317031) = box27686_5_gram973_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b996b8b39898b6967563758621762182a098402130321061a58073975387a2a62184a082a084909840213063203210a073807387a2a372615282a19571a2715271954154315231403182a032708230213084a743a732a7a0738073975391435471a37153714371873175317031 box27686_5_gram973_run0_eq (box27686_5_gram973_run32_eq)

def box27686_5_gram973 : Tree 12 := .close 55 0x63b996b8b39898b6967563758621762182a098402130321061a58073975387a2a62184a082a084909840213063203210a073807387a2a372615282a19571a2715271954154315231403182a032708230213084a743a732a7a0738073975391435471a37153714371873175317031
private theorem box27686_5_gram973_checked : box27686_5_gram973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram967_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram973_run (by decide +kernel)

def box27686_5_gram967 : Tree 12 := .split 13 0xa271923021303270a051705132a7a273507375a1a471a3717031 3 7 (120265986946169) box27686_5_gram968 box27686_5_gram973
private theorem box27686_5_gram967_checked : box27686_5_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram966_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram967_run box27686_5_gram967_left_eq box27686_5_gram967_right_eq box27686_5_gram968_checked box27686_5_gram973_checked

private def box27686_5_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram966_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_5_gram974_run0 : Option (Grid 12) := box27686_5_gram974_run0Rows.map Grid.ofRows
private theorem box27686_5_gram974_run0_eq : (box27686_5_gram966_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_5_gram974_run0 := by decide +kernel

private theorem box27686_5_gram974_run : box27686_5_gram966_right.bind (run row27686Orientation.signs 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_5_gram974_run0 :=
  box27686_5_gram974_run0_eq

def box27686_5_gram974 : Tree 12 := .close 17 0x321032a721a7a271a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_5_gram974_checked : box27686_5_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram966_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram974_run (by decide +kernel)

def box27686_5_gram966 : Tree 12 := .split 0 0x0 1 7 (-34549226958885) box27686_5_gram967 box27686_5_gram974
private theorem box27686_5_gram966_checked : box27686_5_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram965_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram966_run box27686_5_gram966_left_eq box27686_5_gram966_right_eq box27686_5_gram967_checked box27686_5_gram974_checked

private def box27686_5_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram965_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351))).map Grid.toRows)
private def box27686_5_gram975_run0 : Option (Grid 12) := box27686_5_gram975_run0Rows.map Grid.ofRows
private theorem box27686_5_gram975_run0_eq : (box27686_5_gram965_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351)) = box27686_5_gram975_run0 := by decide +kernel

private theorem box27686_5_gram975_run : box27686_5_gram965_right.bind (run row27686Orientation.signs 6 0x21303210213032a7a273a351) = box27686_5_gram975_run0 :=
  box27686_5_gram975_run0_eq

private def box27686_5_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram975_run0 0 0 1 7 (-34549226958885) false).map Grid.toRows)
private def box27686_5_gram975_left : Option (Grid 12) := box27686_5_gram975_leftRows.map Grid.ofRows
private theorem box27686_5_gram975_left_eq : splitChild? row27686Orientation.signs box27686_5_gram975_run0 0 0 1 7 (-34549226958885) false = box27686_5_gram975_left := by decide +kernel

private def box27686_5_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram975_run0 0 0 1 7 (-34549226958885) true).map Grid.toRows)
private def box27686_5_gram975_right : Option (Grid 12) := box27686_5_gram975_rightRows.map Grid.ofRows
private theorem box27686_5_gram975_right_eq : splitChild? row27686Orientation.signs box27686_5_gram975_run0 0 0 1 7 (-34549226958885) true = box27686_5_gram975_right := by decide +kernel

private def box27686_5_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram975_left.bind (run row27686Orientation.signs 9 0x10a3a372a2712130321021a7a27121303210))).map Grid.toRows)
private def box27686_5_gram976_run0 : Option (Grid 12) := box27686_5_gram976_run0Rows.map Grid.ofRows
private theorem box27686_5_gram976_run0_eq : (box27686_5_gram975_left.bind (run row27686Orientation.signs 9 0x10a3a372a2712130321021a7a27121303210)) = box27686_5_gram976_run0 := by decide +kernel

private theorem box27686_5_gram976_run : box27686_5_gram975_left.bind (run row27686Orientation.signs 9 0x10a3a372a2712130321021a7a27121303210) = box27686_5_gram976_run0 :=
  box27686_5_gram976_run0_eq

def box27686_5_gram976 : Tree 12 := .close 9 0x10a3a372a2712130321021a7a27121303210
private theorem box27686_5_gram976_checked : box27686_5_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram975_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram976_run (by decide +kernel)

private def box27686_5_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram975_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_5_gram977_run0 : Option (Grid 12) := box27686_5_gram977_run0Rows.map Grid.ofRows
private theorem box27686_5_gram977_run0_eq : (box27686_5_gram975_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_5_gram977_run0 := by decide +kernel

private theorem box27686_5_gram977_run : box27686_5_gram975_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_5_gram977_run0 :=
  box27686_5_gram977_run0_eq

def box27686_5_gram977 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_5_gram977_checked : box27686_5_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram977_run (by decide +kernel)

def box27686_5_gram975 : Tree 12 := .split 6 0x21303210213032a7a273a351 1 7 (-34549226958885) box27686_5_gram976 box27686_5_gram977
private theorem box27686_5_gram975_checked : box27686_5_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram965_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram975_run box27686_5_gram975_left_eq box27686_5_gram975_right_eq box27686_5_gram976_checked box27686_5_gram977_checked

def box27686_5_gram965 : Tree 12 := .split 0 0x0 1 10 (134169114948800) box27686_5_gram966 box27686_5_gram975
private theorem box27686_5_gram965_checked : box27686_5_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram964_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram965_run box27686_5_gram965_left_eq box27686_5_gram965_right_eq box27686_5_gram966_checked box27686_5_gram975_checked

private def box27686_5_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram964_right.bind (run row27686Orientation.signs 32 0x32a75043a271a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a372a271a3212130321032a7a271a451a3212130321032a7a271a3212130321032a7a2715431a3212130321043a7a27121303210a27321303210213032a78273a371))).map Grid.toRows)
private def box27686_5_gram978_run0 : Option (Grid 12) := box27686_5_gram978_run0Rows.map Grid.ofRows
private theorem box27686_5_gram978_run0_eq : (box27686_5_gram964_right.bind (run row27686Orientation.signs 32 0x32a75043a271a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a372a271a3212130321032a7a271a451a3212130321032a7a271a3212130321032a7a2715431a3212130321043a7a27121303210a27321303210213032a78273a371)) = box27686_5_gram978_run0 := by decide +kernel

private def box27686_5_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram978_run0.bind (run row27686Orientation.signs 24 0x32a75043a271a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a372))).map Grid.toRows)
private def box27686_5_gram978_run32 : Option (Grid 12) := box27686_5_gram978_run32Rows.map Grid.ofRows
private theorem box27686_5_gram978_run32_eq : (box27686_5_gram978_run0.bind (run row27686Orientation.signs 24 0x32a75043a271a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a372)) = box27686_5_gram978_run32 := by decide +kernel

private theorem box27686_5_gram978_run : box27686_5_gram964_right.bind (run row27686Orientation.signs 56 0x32a75043a271a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a372a271a3212130321032a7a271a451a3212130321032a7a271a3212130321032a7a2715431a3212130321043a7a27121303210a27321303210213032a78273a371) = box27686_5_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x32a75043a271a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a372a271a3212130321032a7a271a451a3212130321032a7a271a3212130321032a7a2715431a3212130321043a7a27121303210a27321303210213032a78273a371 box27686_5_gram978_run0_eq (box27686_5_gram978_run32_eq)

private def box27686_5_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram978_run32 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram978_left : Option (Grid 12) := box27686_5_gram978_leftRows.map Grid.ofRows
private theorem box27686_5_gram978_left_eq : splitChild? row27686Orientation.signs box27686_5_gram978_run32 0 0 1 10 (134169114948800) false = box27686_5_gram978_left := by decide +kernel

private def box27686_5_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram978_run32 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram978_right : Option (Grid 12) := box27686_5_gram978_rightRows.map Grid.ofRows
private theorem box27686_5_gram978_right_eq : splitChild? row27686Orientation.signs box27686_5_gram978_run32 0 0 1 10 (134169114948800) true = box27686_5_gram978_right := by decide +kernel

private def box27686_5_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram978_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a032703282a152a1a2718271a4514051a941543150318721a621a321532182302130321043a732a787a3a372615275a154a152a1a271a451a05154315231a32121303210))).map Grid.toRows)
private def box27686_5_gram979_run0 : Option (Grid 12) := box27686_5_gram979_run0Rows.map Grid.ofRows
private theorem box27686_5_gram979_run0_eq : (box27686_5_gram978_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a032703282a152a1a2718271a4514051a941543150318721a621a321532182302130321043a732a787a3a372615275a154a152a1a271a451a05154315231a32121303210)) = box27686_5_gram979_run0 := by decide +kernel

private def box27686_5_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram979_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a0327032))).map Grid.toRows)
private def box27686_5_gram979_run32 : Option (Grid 12) := box27686_5_gram979_run32Rows.map Grid.ofRows
private theorem box27686_5_gram979_run32_eq : (box27686_5_gram979_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a0327032)) = box27686_5_gram979_run32 := by decide +kernel

private def box27686_5_gram979_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram979_run32.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_5_gram979_run64 : Option (Grid 12) := box27686_5_gram979_run64Rows.map Grid.ofRows
private theorem box27686_5_gram979_run64_eq : (box27686_5_gram979_run32.bind (run row27686Orientation.signs 1 0x8261)) = box27686_5_gram979_run64 := by decide +kernel

private theorem box27686_5_gram979_run : box27686_5_gram978_left.bind (run row27686Orientation.signs 65 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a032703282a152a1a2718271a4514051a941543150318721a621a321532182302130321043a732a787a3a372615275a154a152a1a271a451a05154315231a32121303210) = box27686_5_gram979_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a032703282a152a1a2718271a4514051a941543150318721a621a321532182302130321043a732a787a3a372615275a154a152a1a271a451a05154315231a32121303210 box27686_5_gram979_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a0327032 box27686_5_gram979_run32_eq (box27686_5_gram979_run64_eq))

def box27686_5_gram979 : Tree 12 := .close 65 0x826186b996b898b661a5967582a39753a372a27195415431a62186217621a321532198a0a94082302130321043a732a761a582a38073914387a270a2a372a032703282a152a1a2718271a4514051a941543150318721a621a321532182302130321043a732a787a3a372615275a154a152a1a271a451a05154315231a32121303210
private theorem box27686_5_gram979_checked : box27686_5_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram978_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram979_run (by decide +kernel)

private def box27686_5_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram978_right.bind (run row27686Orientation.signs 17 0x5431432142302130321043a742a732a721a7a37254a1a271a45154314031a3212130))).map Grid.toRows)
private def box27686_5_gram980_run0 : Option (Grid 12) := box27686_5_gram980_run0Rows.map Grid.ofRows
private theorem box27686_5_gram980_run0_eq : (box27686_5_gram978_right.bind (run row27686Orientation.signs 17 0x5431432142302130321043a742a732a721a7a37254a1a271a45154314031a3212130)) = box27686_5_gram980_run0 := by decide +kernel

private theorem box27686_5_gram980_run : box27686_5_gram978_right.bind (run row27686Orientation.signs 17 0x5431432142302130321043a742a732a721a7a37254a1a271a45154314031a3212130) = box27686_5_gram980_run0 :=
  box27686_5_gram980_run0_eq

def box27686_5_gram980 : Tree 12 := .close 17 0x5431432142302130321043a742a732a721a7a37254a1a271a45154314031a3212130
private theorem box27686_5_gram980_checked : box27686_5_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram978_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram980_run (by decide +kernel)

def box27686_5_gram978 : Tree 12 := .split 56 0x32a75043a271a3212130321032a7a271a3212130321032a7a271a3212130321043a732a7a271a3212130321032a7a372a271a3212130321032a7a271a451a3212130321032a7a271a3212130321032a7a2715431a3212130321043a7a27121303210a27321303210213032a78273a371 1 10 (134169114948800) box27686_5_gram979 box27686_5_gram980
private theorem box27686_5_gram978_checked : box27686_5_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram964_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram978_run box27686_5_gram978_left_eq box27686_5_gram978_right_eq box27686_5_gram979_checked box27686_5_gram980_checked

def box27686_5_gram964 : Tree 12 := .split 0 0x0 3 7 (132356016076618) box27686_5_gram965 box27686_5_gram978
private theorem box27686_5_gram964_checked : box27686_5_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram956_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram964_run box27686_5_gram964_left_eq box27686_5_gram964_right_eq box27686_5_gram965_checked box27686_5_gram978_checked

def box27686_5_gram956 : Tree 12 := .split 1 0x54a1 1 7 (-52807798819821) box27686_5_gram957 box27686_5_gram964
private theorem box27686_5_gram956_checked : box27686_5_gram956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram955_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram956_run box27686_5_gram956_left_eq box27686_5_gram956_right_eq box27686_5_gram957_checked box27686_5_gram964_checked

private def box27686_5_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram955_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_5_gram981_run0 : Option (Grid 12) := box27686_5_gram981_run0Rows.map Grid.ofRows
private theorem box27686_5_gram981_run0_eq : (box27686_5_gram955_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_5_gram981_run0 := by decide +kernel

private theorem box27686_5_gram981_run : box27686_5_gram955_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_5_gram981_run0 :=
  box27686_5_gram981_run0_eq

def box27686_5_gram981 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_5_gram981_checked : box27686_5_gram981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram955_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram981_run (by decide +kernel)

def box27686_5_gram955 : Tree 12 := .split 0 0x0 1 10 (157744806918971) box27686_5_gram956 box27686_5_gram981
private theorem box27686_5_gram955_checked : box27686_5_gram955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram954_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram955_run box27686_5_gram955_left_eq box27686_5_gram955_right_eq box27686_5_gram956_checked box27686_5_gram981_checked

private def box27686_5_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram954_right.bind (run row27686Orientation.signs 5 0x731071a5709375317031))).map Grid.toRows)
private def box27686_5_gram982_run0 : Option (Grid 12) := box27686_5_gram982_run0Rows.map Grid.ofRows
private theorem box27686_5_gram982_run0_eq : (box27686_5_gram954_right.bind (run row27686Orientation.signs 5 0x731071a5709375317031)) = box27686_5_gram982_run0 := by decide +kernel

private theorem box27686_5_gram982_run : box27686_5_gram954_right.bind (run row27686Orientation.signs 5 0x731071a5709375317031) = box27686_5_gram982_run0 :=
  box27686_5_gram982_run0_eq

def box27686_5_gram982 : Tree 12 := .close 5 0x731071a5709375317031
private theorem box27686_5_gram982_checked : box27686_5_gram982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram954_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram982_run (by decide +kernel)

def box27686_5_gram954 : Tree 12 := .split 0 0x0 3 7 (156536074337516) box27686_5_gram955 box27686_5_gram982
private theorem box27686_5_gram954_checked : box27686_5_gram954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram952_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram954_run box27686_5_gram954_left_eq box27686_5_gram954_right_eq box27686_5_gram955_checked box27686_5_gram982_checked

def box27686_5_gram952 : Tree 12 := .split 1 0x61a5 1 7 (-89324942541693) box27686_5_gram953 box27686_5_gram954
theorem box27686_5_gram952_checked : box27686_5_gram952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram898_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram952_run box27686_5_gram952_left_eq box27686_5_gram952_right_eq box27686_5_gram953_checked box27686_5_gram954_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

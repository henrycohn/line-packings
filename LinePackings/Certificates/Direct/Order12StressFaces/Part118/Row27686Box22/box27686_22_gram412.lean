module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram396_right.bind (run row27686Orientation.signs 31 0x713243712130321043a782732173713287a175a1a4718471a3717321213032102173713273212130321087a3a2732173a371732121303210217376536372))).map Grid.toRows)
private def box27686_22_gram412_run0 : Option (Grid 12) := box27686_22_gram412_run0Rows.map Grid.ofRows
private theorem box27686_22_gram412_run0_eq : (box27686_22_gram396_right.bind (run row27686Orientation.signs 31 0x713243712130321043a782732173713287a175a1a4718471a3717321213032102173713273212130321087a3a2732173a371732121303210217376536372)) = box27686_22_gram412_run0 := by decide +kernel

private theorem box27686_22_gram412_run : box27686_22_gram396_right.bind (run row27686Orientation.signs 31 0x713243712130321043a782732173713287a175a1a4718471a3717321213032102173713273212130321087a3a2732173a371732121303210217376536372) = box27686_22_gram412_run0 :=
  box27686_22_gram412_run0_eq

private def box27686_22_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram412_run0 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram412_left : Option (Grid 12) := box27686_22_gram412_leftRows.map Grid.ofRows
private theorem box27686_22_gram412_left_eq : splitChild? row27686Orientation.signs box27686_22_gram412_run0 0 0 1 10 (93948630028776) false = box27686_22_gram412_left := by decide +kernel

private def box27686_22_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram412_run0 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram412_right : Option (Grid 12) := box27686_22_gram412_rightRows.map Grid.ofRows
private theorem box27686_22_gram412_right_eq : splitChild? row27686Orientation.signs box27686_22_gram412_run0 0 0 1 10 (93948630028776) true = box27686_22_gram412_right := by decide +kernel

private def box27686_22_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram412_left.bind (run row27686Orientation.signs 32 0x409898b6967184719731403186217621984096b891748493978386738273817380736352615287a184a198405273817380737632843287a175a182a1a47153714371a271973142317031403173216321))).map Grid.toRows)
private def box27686_22_gram413_run0 : Option (Grid 12) := box27686_22_gram413_run0Rows.map Grid.ofRows
private theorem box27686_22_gram413_run0_eq : (box27686_22_gram412_left.bind (run row27686Orientation.signs 32 0x409898b6967184719731403186217621984096b891748493978386738273817380736352615287a184a198405273817380737632843287a175a182a1a47153714371a271973142317031403173216321)) = box27686_22_gram413_run0 := by decide +kernel

private def box27686_22_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram413_run0.bind (run row27686Orientation.signs 8 0x409898b6967184719731403186217621))).map Grid.toRows)
private def box27686_22_gram413_run32 : Option (Grid 12) := box27686_22_gram413_run32Rows.map Grid.ofRows
private theorem box27686_22_gram413_run32_eq : (box27686_22_gram413_run0.bind (run row27686Orientation.signs 8 0x409898b6967184719731403186217621)) = box27686_22_gram413_run32 := by decide +kernel

private theorem box27686_22_gram413_run : box27686_22_gram412_left.bind (run row27686Orientation.signs 40 0x409898b6967184719731403186217621984096b891748493978386738273817380736352615287a184a198405273817380737632843287a175a182a1a47153714371a271973142317031403173216321) = box27686_22_gram413_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b6967184719731403186217621984096b891748493978386738273817380736352615287a184a198405273817380737632843287a175a182a1a47153714371a271973142317031403173216321 box27686_22_gram413_run0_eq (box27686_22_gram413_run32_eq)

def box27686_22_gram413 : Tree 12 := .close 40 0x409898b6967184719731403186217621984096b891748493978386738273817380736352615287a184a198405273817380737632843287a175a182a1a47153714371a271973142317031403173216321
private theorem box27686_22_gram413_checked : box27686_22_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram413_run (by decide +kernel)

private def box27686_22_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram412_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a596719731a621862176219840914061a582a38493817391438432803243714031a621a3219840617587a375a382a3a27382738073615276328432713287a175a152a1a37153714371a2714231703140317321632121303210))).map Grid.toRows)
private def box27686_22_gram414_run0 : Option (Grid 12) := box27686_22_gram414_run0Rows.map Grid.ofRows
private theorem box27686_22_gram414_run0_eq : (box27686_22_gram412_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a596719731a621862176219840914061a582a38493817391438432803243714031a621a3219840617587a375a382a3a27382738073615276328432713287a175a152a1a37153714371a2714231703140317321632121303210)) = box27686_22_gram414_run0 := by decide +kernel

private def box27686_22_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram414_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b661a596719731a621862176219840914061a582a3849381739143))).map Grid.toRows)
private def box27686_22_gram414_run32 : Option (Grid 12) := box27686_22_gram414_run32Rows.map Grid.ofRows
private theorem box27686_22_gram414_run32_eq : (box27686_22_gram414_run0.bind (run row27686Orientation.signs 19 0x81628132826186b996b898b661a596719731a621862176219840914061a582a3849381739143)) = box27686_22_gram414_run32 := by decide +kernel

private theorem box27686_22_gram414_run : box27686_22_gram412_right.bind (run row27686Orientation.signs 51 0x81628132826186b996b898b661a596719731a621862176219840914061a582a38493817391438432803243714031a621a3219840617587a375a382a3a27382738073615276328432713287a175a152a1a37153714371a2714231703140317321632121303210) = box27686_22_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81628132826186b996b898b661a596719731a621862176219840914061a582a38493817391438432803243714031a621a3219840617587a375a382a3a27382738073615276328432713287a175a152a1a37153714371a2714231703140317321632121303210 box27686_22_gram414_run0_eq (box27686_22_gram414_run32_eq)

def box27686_22_gram414 : Tree 12 := .close 51 0x81628132826186b996b898b661a596719731a621862176219840914061a582a38493817391438432803243714031a621a3219840617587a375a382a3a27382738073615276328432713287a175a152a1a37153714371a2714231703140317321632121303210
private theorem box27686_22_gram414_checked : box27686_22_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram412_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram414_run (by decide +kernel)

def box27686_22_gram412 : Tree 12 := .split 31 0x713243712130321043a782732173713287a175a1a4718471a3717321213032102173713273212130321087a3a2732173a371732121303210217376536372 1 10 (93948630028776) box27686_22_gram413 box27686_22_gram414
theorem box27686_22_gram412_checked : box27686_22_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram412_run box27686_22_gram412_left_eq box27686_22_gram412_right_eq box27686_22_gram413_checked box27686_22_gram414_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

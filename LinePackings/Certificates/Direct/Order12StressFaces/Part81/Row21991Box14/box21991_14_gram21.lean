module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

/-! # Gram checks for row 21991 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram20_left.bind (run row21991Orientation.signs 3 0x90a3a087b075))).map Grid.toRows)
private def box21991_14_gram21_run0 : Option (Grid 12) := box21991_14_gram21_run0Rows.map Grid.ofRows
private theorem box21991_14_gram21_run0_eq : (box21991_14_gram20_left.bind (run row21991Orientation.signs 3 0x90a3a087b075)) = box21991_14_gram21_run0 := by decide +kernel

private theorem box21991_14_gram21_run : box21991_14_gram20_left.bind (run row21991Orientation.signs 3 0x90a3a087b075) = box21991_14_gram21_run0 :=
  box21991_14_gram21_run0_eq

private def box21991_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram21_run0 0 0 0 8 (178322656229859) false).map Grid.toRows)
private def box21991_14_gram21_left : Option (Grid 12) := box21991_14_gram21_leftRows.map Grid.ofRows
private theorem box21991_14_gram21_left_eq : splitChild? row21991Orientation.signs box21991_14_gram21_run0 0 0 0 8 (178322656229859) false = box21991_14_gram21_left := by decide +kernel

private def box21991_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram21_run0 0 0 0 8 (178322656229859) true).map Grid.toRows)
private def box21991_14_gram21_right : Option (Grid 12) := box21991_14_gram21_rightRows.map Grid.ofRows
private theorem box21991_14_gram21_right_eq : splitChild? row21991Orientation.signs box21991_14_gram21_run0 0 0 0 8 (178322656229859) true = box21991_14_gram21_right := by decide +kernel

private def box21991_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram21_left.bind (run row21991Orientation.signs 32 0xa0939041a9b091b094a0a9609460b16040a9a0b7b0a7b09761a4a06490a397b094a0b690a690a9609460a13097ba97b8b0a7a06490a3a690a96098baa064a690a960a094908394609840a6409083607276b0b69094609840607276b0b6909460607276b094a0b69090a3607276b0b690b640b087a087))).map Grid.toRows)
private def box21991_14_gram22_run0 : Option (Grid 12) := box21991_14_gram22_run0Rows.map Grid.ofRows
private theorem box21991_14_gram22_run0_eq : (box21991_14_gram21_left.bind (run row21991Orientation.signs 32 0xa0939041a9b091b094a0a9609460b16040a9a0b7b0a7b09761a4a06490a397b094a0b690a690a9609460a13097ba97b8b0a7a06490a3a690a96098baa064a690a960a094908394609840a6409083607276b0b69094609840607276b0b6909460607276b094a0b69090a3607276b0b690b640b087a087)) = box21991_14_gram22_run0 := by decide +kernel

private def box21991_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram22_run0.bind (run row21991Orientation.signs 27 0xa0939041a9b091b094a0a9609460b16040a9a0b7b0a7b09761a4a06490a397b094a0b690a690a9609460a13097ba97b8b0a7a06490a3))).map Grid.toRows)
private def box21991_14_gram22_run32 : Option (Grid 12) := box21991_14_gram22_run32Rows.map Grid.ofRows
private theorem box21991_14_gram22_run32_eq : (box21991_14_gram22_run0.bind (run row21991Orientation.signs 27 0xa0939041a9b091b094a0a9609460b16040a9a0b7b0a7b09761a4a06490a397b094a0b690a690a9609460a13097ba97b8b0a7a06490a3)) = box21991_14_gram22_run32 := by decide +kernel

private theorem box21991_14_gram22_run : box21991_14_gram21_left.bind (run row21991Orientation.signs 59 0xa0939041a9b091b094a0a9609460b16040a9a0b7b0a7b09761a4a06490a397b094a0b690a690a9609460a13097ba97b8b0a7a06490a3a690a96098baa064a690a960a094908394609840a6409083607276b0b69094609840607276b0b6909460607276b094a0b69090a3607276b0b690b640b087a087) = box21991_14_gram22_run32 :=
  run_from_eq row21991Orientation.signs 32 27 0xa0939041a9b091b094a0a9609460b16040a9a0b7b0a7b09761a4a06490a397b094a0b690a690a9609460a13097ba97b8b0a7a06490a3a690a96098baa064a690a960a094908394609840a6409083607276b0b69094609840607276b0b6909460607276b094a0b69090a3607276b0b690b640b087a087 box21991_14_gram22_run0_eq (box21991_14_gram22_run32_eq)

def box21991_14_gram22 : Tree 12 := .close 59 0xa0939041a9b091b094a0a9609460b16040a9a0b7b0a7b09761a4a06490a397b094a0b690a690a9609460a13097ba97b8b0a7a06490a3a690a96098baa064a690a960a094908394609840a6409083607276b0b69094609840607276b0b6909460607276b094a0b69090a3607276b0b690b640b087a087
private theorem box21991_14_gram22_checked : box21991_14_gram22.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram22_run (by decide +kernel)

private def box21991_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram21_right.bind (run row21991Orientation.signs 32 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b49094607130b076a06490a3a6b7a06476b0a6b782a7a287b07676b0b4a0b69082a7b07676b0b690a690b49090a3607276b0b690b640b087a0877185738082308130))).map Grid.toRows)
private def box21991_14_gram23_run0 : Option (Grid 12) := box21991_14_gram23_run0Rows.map Grid.ofRows
private theorem box21991_14_gram23_run0_eq : (box21991_14_gram21_right.bind (run row21991Orientation.signs 32 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b49094607130b076a06490a3a6b7a06476b0a6b782a7a287b07676b0b4a0b69082a7b07676b0b690a690b49090a3607276b0b690b640b087a0877185738082308130)) = box21991_14_gram23_run0 := by decide +kernel

private def box21991_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram23_run0.bind (run row21991Orientation.signs 32 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b490))).map Grid.toRows)
private def box21991_14_gram23_run32 : Option (Grid 12) := box21991_14_gram23_run32Rows.map Grid.ofRows
private theorem box21991_14_gram23_run32_eq : (box21991_14_gram23_run0.bind (run row21991Orientation.signs 32 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b490)) = box21991_14_gram23_run32 := by decide +kernel

private def box21991_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram23_run32.bind (run row21991Orientation.signs 32 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490))).map Grid.toRows)
private def box21991_14_gram23_run64 : Option (Grid 12) := box21991_14_gram23_run64Rows.map Grid.ofRows
private theorem box21991_14_gram23_run64_eq : (box21991_14_gram23_run32.bind (run row21991Orientation.signs 32 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490)) = box21991_14_gram23_run64 := by decide +kernel

private def box21991_14_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram23_run64.bind (run row21991Orientation.signs 2 0x74ba40b7))).map Grid.toRows)
private def box21991_14_gram23_run96 : Option (Grid 12) := box21991_14_gram23_run96Rows.map Grid.ofRows
private theorem box21991_14_gram23_run96_eq : (box21991_14_gram23_run64.bind (run row21991Orientation.signs 2 0x74ba40b7)) = box21991_14_gram23_run96 := by decide +kernel

private theorem box21991_14_gram23_run : box21991_14_gram21_right.bind (run row21991Orientation.signs 98 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b49094607130b076a06490a3a6b7a06476b0a6b782a7a287b07676b0b4a0b69082a7b07676b0b690a690b49090a3607276b0b690b640b087a0877185738082308130) = box21991_14_gram23_run96 :=
  run_from_eq row21991Orientation.signs 32 66 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b49094607130b076a06490a3a6b7a06476b0a6b782a7a287b07676b0b4a0b69082a7b07676b0b690a690b49090a3607276b0b690b640b087a0877185738082308130 box21991_14_gram23_run0_eq (run_from_eq row21991Orientation.signs 32 34 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b490 box21991_14_gram23_run32_eq (run_from_eq row21991Orientation.signs 32 2 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490 box21991_14_gram23_run64_eq (box21991_14_gram23_run96_eq)))

private def box21991_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram23_run96 0 0 0 7 (155324319379577) false).map Grid.toRows)
private def box21991_14_gram23_left : Option (Grid 12) := box21991_14_gram23_leftRows.map Grid.ofRows
private theorem box21991_14_gram23_left_eq : splitChild? row21991Orientation.signs box21991_14_gram23_run96 0 0 0 7 (155324319379577) false = box21991_14_gram23_left := by decide +kernel

private def box21991_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram23_run96 0 0 0 7 (155324319379577) true).map Grid.toRows)
private def box21991_14_gram23_right : Option (Grid 12) := box21991_14_gram23_rightRows.map Grid.ofRows
private theorem box21991_14_gram23_right_eq : splitChild? row21991Orientation.signs box21991_14_gram23_run96 0 0 0 7 (155324319379577) true = box21991_14_gram23_right := by decide +kernel

private def box21991_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram23_left.bind (run row21991Orientation.signs 9 0xb0a4b074b064a0726072b47174b0b4707130))).map Grid.toRows)
private def box21991_14_gram24_run0 : Option (Grid 12) := box21991_14_gram24_run0Rows.map Grid.ofRows
private theorem box21991_14_gram24_run0_eq : (box21991_14_gram23_left.bind (run row21991Orientation.signs 9 0xb0a4b074b064a0726072b47174b0b4707130)) = box21991_14_gram24_run0 := by decide +kernel

private theorem box21991_14_gram24_run : box21991_14_gram23_left.bind (run row21991Orientation.signs 9 0xb0a4b074b064a0726072b47174b0b4707130) = box21991_14_gram24_run0 :=
  box21991_14_gram24_run0_eq

def box21991_14_gram24 : Tree 12 := .close 9 0xb0a4b074b064a0726072b47174b0b4707130
private theorem box21991_14_gram24_checked : box21991_14_gram24.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram24_run (by decide +kernel)

private def box21991_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram23_right.bind (run row21991Orientation.signs 32 0x8730731071a4a1949184a16491636372a9b094b0946098406310321084ba74ba98b7a6b7a1b761b7a0b740b7b4a7b187b0762185b17571b461a490a3a9b097b076b074b0b6a0b690b49097609460a640713074baa6b7a1b740b7b187b087a087b076738590a36072537197b076b0b49073807130))).map Grid.toRows)
private def box21991_14_gram25_run0 : Option (Grid 12) := box21991_14_gram25_run0Rows.map Grid.ofRows
private theorem box21991_14_gram25_run0_eq : (box21991_14_gram23_right.bind (run row21991Orientation.signs 32 0x8730731071a4a1949184a16491636372a9b094b0946098406310321084ba74ba98b7a6b7a1b761b7a0b740b7b4a7b187b0762185b17571b461a490a3a9b097b076b074b0b6a0b690b49097609460a640713074baa6b7a1b740b7b187b087a087b076738590a36072537197b076b0b49073807130)) = box21991_14_gram25_run0 := by decide +kernel

private def box21991_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram25_run0.bind (run row21991Orientation.signs 26 0x8730731071a4a1949184a16491636372a9b094b0946098406310321084ba74ba98b7a6b7a1b761b7a0b740b7b4a7b187b0762185))).map Grid.toRows)
private def box21991_14_gram25_run32 : Option (Grid 12) := box21991_14_gram25_run32Rows.map Grid.ofRows
private theorem box21991_14_gram25_run32_eq : (box21991_14_gram25_run0.bind (run row21991Orientation.signs 26 0x8730731071a4a1949184a16491636372a9b094b0946098406310321084ba74ba98b7a6b7a1b761b7a0b740b7b4a7b187b0762185)) = box21991_14_gram25_run32 := by decide +kernel

private theorem box21991_14_gram25_run : box21991_14_gram23_right.bind (run row21991Orientation.signs 58 0x8730731071a4a1949184a16491636372a9b094b0946098406310321084ba74ba98b7a6b7a1b761b7a0b740b7b4a7b187b0762185b17571b461a490a3a9b097b076b074b0b6a0b690b49097609460a640713074baa6b7a1b740b7b187b087a087b076738590a36072537197b076b0b49073807130) = box21991_14_gram25_run32 :=
  run_from_eq row21991Orientation.signs 32 26 0x8730731071a4a1949184a16491636372a9b094b0946098406310321084ba74ba98b7a6b7a1b761b7a0b740b7b4a7b187b0762185b17571b461a490a3a9b097b076b074b0b6a0b690b49097609460a640713074baa6b7a1b740b7b187b087a087b076738590a36072537197b076b0b49073807130 box21991_14_gram25_run0_eq (box21991_14_gram25_run32_eq)

def box21991_14_gram25 : Tree 12 := .close 58 0x8730731071a4a1949184a16491636372a9b094b0946098406310321084ba74ba98b7a6b7a1b761b7a0b740b7b4a7b187b0762185b17571b461a490a3a9b097b076b074b0b6a0b690b49097609460a640713074baa6b7a1b740b7b187b087a087b076738590a36072537197b076b0b49073807130
private theorem box21991_14_gram25_checked : box21991_14_gram25.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram25_run (by decide +kernel)

def box21991_14_gram23 : Tree 12 := .split 98 0x74ba40b7b4a7b076a06476b074b0b690b490946074baa6b740b7b4a7b07690a376b074b094a0b690b49074baa0b740b7b4a7a287b076a06490a376b074b094a0b690b490946074baa6b7b4a782a7a287b076a06490a376b074b0a6b7b4a782a7a287b076a06476b074b0b690b490946074baa6b7b187b076b17590a376b094a0b690b49094607130b076a06490a3a6b7a06476b0a6b782a7a287b07676b0b4a0b69082a7b07676b0b690a690b49090a3607276b0b690b640b087a0877185738082308130 0 7 (155324319379577) box21991_14_gram24 box21991_14_gram25
private theorem box21991_14_gram23_checked : box21991_14_gram23.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram23_run box21991_14_gram23_left_eq box21991_14_gram23_right_eq box21991_14_gram24_checked box21991_14_gram25_checked

def box21991_14_gram21 : Tree 12 := .split 3 0x90a3a087b075 0 8 (178322656229859) box21991_14_gram22 box21991_14_gram23
theorem box21991_14_gram21_checked : box21991_14_gram21.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram21_run box21991_14_gram21_left_eq box21991_14_gram21_right_eq box21991_14_gram22_checked box21991_14_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

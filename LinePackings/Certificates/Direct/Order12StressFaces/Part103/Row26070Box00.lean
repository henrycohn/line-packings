module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part103.Row26070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26070 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26070_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26070Pattern row26070Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box26070_0_start : Option (Grid 12) := box26070_0_startRows.map Grid.ofRows
private theorem box26070_0_start_eq : (some (angleStart row26070Pattern row26070Cuts (203787883138514, 204526754952379))) = box26070_0_start := by decide +kernel

private def box26070_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_start.bind (run row26070Orientation.signs 14 0x327121303210a194a98482735073b753408195713271954154314380))).map Grid.toRows)
private def box26070_0_gram0_run0 : Option (Grid 12) := box26070_0_gram0_run0Rows.map Grid.ofRows
private theorem box26070_0_gram0_run0_eq : (box26070_0_start.bind (run row26070Orientation.signs 14 0x327121303210a194a98482735073b753408195713271954154314380)) = box26070_0_gram0_run0 := by decide +kernel

private theorem box26070_0_gram0_run : box26070_0_start.bind (run row26070Orientation.signs 14 0x327121303210a194a98482735073b753408195713271954154314380) = box26070_0_gram0_run0 :=
  box26070_0_gram0_run0_eq

private def box26070_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_0_gram0_run0 0 0 3 10 (-95665052831550) false).map Grid.toRows)
private def box26070_0_gram0_left : Option (Grid 12) := box26070_0_gram0_leftRows.map Grid.ofRows
private theorem box26070_0_gram0_left_eq : splitChild? row26070Orientation.signs box26070_0_gram0_run0 0 0 3 10 (-95665052831550) false = box26070_0_gram0_left := by decide +kernel

private def box26070_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_0_gram0_run0 0 0 3 10 (-95665052831550) true).map Grid.toRows)
private def box26070_0_gram0_right : Option (Grid 12) := box26070_0_gram0_rightRows.map Grid.ofRows
private theorem box26070_0_gram0_right_eq : splitChild? row26070Orientation.signs box26070_0_gram0_run0 0 0 3 10 (-95665052831550) true = box26070_0_gram0_right := by decide +kernel

private def box26070_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram0_left.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9a09787a3978380734081327184a0a390a9402130321070a9a09787a34081327184a0a390a94021303210a073327121303210a39595a3a093ba53327121303210))).map Grid.toRows)
private def box26070_0_gram1_run0 : Option (Grid 12) := box26070_0_gram1_run0Rows.map Grid.ofRows
private theorem box26070_0_gram1_run0_eq : (box26070_0_gram0_left.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9a09787a3978380734081327184a0a390a9402130321070a9a09787a34081327184a0a390a94021303210a073327121303210a39595a3a093ba53327121303210)) = box26070_0_gram1_run0 := by decide +kernel

private def box26070_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram1_run0.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9))).map Grid.toRows)
private def box26070_0_gram1_run32 : Option (Grid 12) := box26070_0_gram1_run32Rows.map Grid.ofRows
private theorem box26070_0_gram1_run32_eq : (box26070_0_gram1_run0.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9)) = box26070_0_gram1_run32 := by decide +kernel

private def box26070_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram1_run32.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9))).map Grid.toRows)
private def box26070_0_gram1_run64 : Option (Grid 12) := box26070_0_gram1_run64Rows.map Grid.ofRows
private theorem box26070_0_gram1_run64_eq : (box26070_0_gram1_run32.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9)) = box26070_0_gram1_run64 := by decide +kernel

private def box26070_0_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram1_run64.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783))).map Grid.toRows)
private def box26070_0_gram1_run96 : Option (Grid 12) := box26070_0_gram1_run96Rows.map Grid.ofRows
private theorem box26070_0_gram1_run96_eq : (box26070_0_gram1_run64.bind (run row26070Orientation.signs 32 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783)) = box26070_0_gram1_run96 := by decide +kernel

private def box26070_0_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram1_run96.bind (run row26070Orientation.signs 1 0xb296))).map Grid.toRows)
private def box26070_0_gram1_run128 : Option (Grid 12) := box26070_0_gram1_run128Rows.map Grid.ofRows
private theorem box26070_0_gram1_run128_eq : (box26070_0_gram1_run96.bind (run row26070Orientation.signs 1 0xb296)) = box26070_0_gram1_run128 := by decide +kernel

private theorem box26070_0_gram1_run : box26070_0_gram0_left.bind (run row26070Orientation.signs 129 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9a09787a3978380734081327184a0a390a9402130321070a9a09787a34081327184a0a390a94021303210a073327121303210a39595a3a093ba53327121303210) = box26070_0_gram1_run128 :=
  run_from_eq row26070Orientation.signs 32 97 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9a09787a3978380734081327184a0a390a9402130321070a9a09787a34081327184a0a390a94021303210a073327121303210a39595a3a093ba53327121303210 box26070_0_gram1_run0_eq (run_from_eq row26070Orientation.signs 32 65 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9 box26070_0_gram1_run32_eq (run_from_eq row26070Orientation.signs 32 33 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9 box26070_0_gram1_run64_eq (run_from_eq row26070Orientation.signs 32 1 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783 box26070_0_gram1_run96_eq (box26070_0_gram1_run128_eq))))

private def box26070_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_0_gram1_run128 0 0 1 10 (110626443289107) false).map Grid.toRows)
private def box26070_0_gram1_left : Option (Grid 12) := box26070_0_gram1_leftRows.map Grid.ofRows
private theorem box26070_0_gram1_left_eq : splitChild? row26070Orientation.signs box26070_0_gram1_run128 0 0 1 10 (110626443289107) false = box26070_0_gram1_left := by decide +kernel

private def box26070_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_0_gram1_run128 0 0 1 10 (110626443289107) true).map Grid.toRows)
private def box26070_0_gram1_right : Option (Grid 12) := box26070_0_gram1_rightRows.map Grid.ofRows
private theorem box26070_0_gram1_right_eq : splitChild? row26070Orientation.signs box26070_0_gram1_run128 0 0 1 10 (110626443289107) true = box26070_0_gram1_right := by decide +kernel

private def box26070_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram1_left.bind (run row26070Orientation.signs 6 0x21b8b296b975b1758271b721))).map Grid.toRows)
private def box26070_0_gram2_run0 : Option (Grid 12) := box26070_0_gram2_run0Rows.map Grid.ofRows
private theorem box26070_0_gram2_run0_eq : (box26070_0_gram1_left.bind (run row26070Orientation.signs 6 0x21b8b296b975b1758271b721)) = box26070_0_gram2_run0 := by decide +kernel

private theorem box26070_0_gram2_run : box26070_0_gram1_left.bind (run row26070Orientation.signs 6 0x21b8b296b975b1758271b721) = box26070_0_gram2_run0 :=
  box26070_0_gram2_run0_eq

def box26070_0_gram2 : Tree 12 := .close 6 0x21b8b296b975b1758271b721
private theorem box26070_0_gram2_checked : box26070_0_gram2.checkToFrom row26070Orientation.signs (fun _ => false) box26070_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box26070_0_gram2_run (by decide +kernel)

private def box26070_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram1_right.bind (run row26070Orientation.signs 6 0x21b8b296b975b1758271b721))).map Grid.toRows)
private def box26070_0_gram3_run0 : Option (Grid 12) := box26070_0_gram3_run0Rows.map Grid.ofRows
private theorem box26070_0_gram3_run0_eq : (box26070_0_gram1_right.bind (run row26070Orientation.signs 6 0x21b8b296b975b1758271b721)) = box26070_0_gram3_run0 := by decide +kernel

private theorem box26070_0_gram3_run : box26070_0_gram1_right.bind (run row26070Orientation.signs 6 0x21b8b296b975b1758271b721) = box26070_0_gram3_run0 :=
  box26070_0_gram3_run0_eq

def box26070_0_gram3 : Tree 12 := .close 6 0x21b8b296b975b1758271b721
private theorem box26070_0_gram3_checked : box26070_0_gram3.checkToFrom row26070Orientation.signs (fun _ => false) box26070_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box26070_0_gram3_run (by decide +kernel)

def box26070_0_gram1 : Tree 12 := .split 129 0xb296b9a5b1a59571b27192a0a290a94075a9b7a8a297a197a0979276b1a587a395a3978391737692408184a092a0a390a940984070a9a297a197a097927687a39783917380737692408184a092a0a390a9409840a297a097927687a3978380737692408184a0a390a940984070a9a09787a397838073408184a0a390a940984070a9a097927687a397838073408184a0a390a940984070a9a09787a397838073408184a0a390a9409840a09787a3978380734081927184a0a390a9402130321070a9a09787a3978380734081327184a0a390a9402130321070a9a09787a34081327184a0a390a94021303210a073327121303210a39595a3a093ba53327121303210 1 10 (110626443289107) box26070_0_gram2 box26070_0_gram3
private theorem box26070_0_gram1_checked : box26070_0_gram1.checkToFrom row26070Orientation.signs (fun _ => false) box26070_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26070_0_gram1_run box26070_0_gram1_left_eq box26070_0_gram1_right_eq box26070_0_gram2_checked box26070_0_gram3_checked

private def box26070_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram0_right.bind (run row26070Orientation.signs 22 0xa197a940a0978271a94021303210a09732712130321032712130321032712130321087a3a083327121303210))).map Grid.toRows)
private def box26070_0_gram4_run0 : Option (Grid 12) := box26070_0_gram4_run0Rows.map Grid.ofRows
private theorem box26070_0_gram4_run0_eq : (box26070_0_gram0_right.bind (run row26070Orientation.signs 22 0xa197a940a0978271a94021303210a09732712130321032712130321032712130321087a3a083327121303210)) = box26070_0_gram4_run0 := by decide +kernel

private theorem box26070_0_gram4_run : box26070_0_gram0_right.bind (run row26070Orientation.signs 22 0xa197a940a0978271a94021303210a09732712130321032712130321032712130321087a3a083327121303210) = box26070_0_gram4_run0 :=
  box26070_0_gram4_run0_eq

private def box26070_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_0_gram4_run0 0 0 1 10 (108061154022123) false).map Grid.toRows)
private def box26070_0_gram4_left : Option (Grid 12) := box26070_0_gram4_leftRows.map Grid.ofRows
private theorem box26070_0_gram4_left_eq : splitChild? row26070Orientation.signs box26070_0_gram4_run0 0 0 1 10 (108061154022123) false = box26070_0_gram4_left := by decide +kernel

private def box26070_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26070Orientation.signs box26070_0_gram4_run0 0 0 1 10 (108061154022123) true).map Grid.toRows)
private def box26070_0_gram4_right : Option (Grid 12) := box26070_0_gram4_rightRows.map Grid.ofRows
private theorem box26070_0_gram4_right_eq : splitChild? row26070Orientation.signs box26070_0_gram4_run0 0 0 1 10 (108061154022123) true = box26070_0_gram4_right := by decide +kernel

private def box26070_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram4_left.bind (run row26070Orientation.signs 32 0x218686b585a353a186716571a37153718271762121308510321075a971a950a932a791a7a397a1976197a09791739073769297a192a1a971a2719541218071a991a7a297a1979276619497838073769287a154a1a19792769271a940a097a081a051a940a197a097a051a9406497a197a0977451a94054a1a051))).map Grid.toRows)
private def box26070_0_gram5_run0 : Option (Grid 12) := box26070_0_gram5_run0Rows.map Grid.ofRows
private theorem box26070_0_gram5_run0_eq : (box26070_0_gram4_left.bind (run row26070Orientation.signs 32 0x218686b585a353a186716571a37153718271762121308510321075a971a950a932a791a7a397a1976197a09791739073769297a192a1a971a2719541218071a991a7a297a1979276619497838073769287a154a1a19792769271a940a097a081a051a940a197a097a051a9406497a197a0977451a94054a1a051)) = box26070_0_gram5_run0 := by decide +kernel

private def box26070_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram5_run0.bind (run row26070Orientation.signs 29 0x218686b585a353a186716571a37153718271762121308510321075a971a950a932a791a7a397a1976197a09791739073769297a192a1a971a271))).map Grid.toRows)
private def box26070_0_gram5_run32 : Option (Grid 12) := box26070_0_gram5_run32Rows.map Grid.ofRows
private theorem box26070_0_gram5_run32_eq : (box26070_0_gram5_run0.bind (run row26070Orientation.signs 29 0x218686b585a353a186716571a37153718271762121308510321075a971a950a932a791a7a397a1976197a09791739073769297a192a1a971a271)) = box26070_0_gram5_run32 := by decide +kernel

private theorem box26070_0_gram5_run : box26070_0_gram4_left.bind (run row26070Orientation.signs 61 0x218686b585a353a186716571a37153718271762121308510321075a971a950a932a791a7a397a1976197a09791739073769297a192a1a971a2719541218071a991a7a297a1979276619497838073769287a154a1a19792769271a940a097a081a051a940a197a097a051a9406497a197a0977451a94054a1a051) = box26070_0_gram5_run32 :=
  run_from_eq row26070Orientation.signs 32 29 0x218686b585a353a186716571a37153718271762121308510321075a971a950a932a791a7a397a1976197a09791739073769297a192a1a971a2719541218071a991a7a297a1979276619497838073769287a154a1a19792769271a940a097a081a051a940a197a097a051a9406497a197a0977451a94054a1a051 box26070_0_gram5_run0_eq (box26070_0_gram5_run32_eq)

def box26070_0_gram5 : Tree 12 := .close 61 0x218686b585a353a186716571a37153718271762121308510321075a971a950a932a791a7a397a1976197a09791739073769297a192a1a971a2719541218071a991a7a297a1979276619497838073769287a154a1a19792769271a940a097a081a051a940a197a097a051a9406497a197a0977451a94054a1a051
private theorem box26070_0_gram5_checked : box26070_0_gram5.checkToFrom row26070Orientation.signs (fun _ => false) box26070_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box26070_0_gram5_run (by decide +kernel)

private def box26070_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26070_0_gram4_right.bind (run row26070Orientation.signs 13 0x91323271923121303210219792b6b281b971b7a8b1a591a4ba81))).map Grid.toRows)
private def box26070_0_gram6_run0 : Option (Grid 12) := box26070_0_gram6_run0Rows.map Grid.ofRows
private theorem box26070_0_gram6_run0_eq : (box26070_0_gram4_right.bind (run row26070Orientation.signs 13 0x91323271923121303210219792b6b281b971b7a8b1a591a4ba81)) = box26070_0_gram6_run0 := by decide +kernel

private theorem box26070_0_gram6_run : box26070_0_gram4_right.bind (run row26070Orientation.signs 13 0x91323271923121303210219792b6b281b971b7a8b1a591a4ba81) = box26070_0_gram6_run0 :=
  box26070_0_gram6_run0_eq

def box26070_0_gram6 : Tree 12 := .close 13 0x91323271923121303210219792b6b281b971b7a8b1a591a4ba81
private theorem box26070_0_gram6_checked : box26070_0_gram6.checkToFrom row26070Orientation.signs (fun _ => false) box26070_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box26070_0_gram6_run (by decide +kernel)

def box26070_0_gram4 : Tree 12 := .split 22 0xa197a940a0978271a94021303210a09732712130321032712130321032712130321087a3a083327121303210 1 10 (108061154022123) box26070_0_gram5 box26070_0_gram6
private theorem box26070_0_gram4_checked : box26070_0_gram4.checkToFrom row26070Orientation.signs (fun _ => false) box26070_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26070_0_gram4_run box26070_0_gram4_left_eq box26070_0_gram4_right_eq box26070_0_gram5_checked box26070_0_gram6_checked

def box26070_0_gram0 : Tree 12 := .split 14 0x327121303210a194a98482735073b753408195713271954154314380 3 10 (-95665052831550) box26070_0_gram1 box26070_0_gram4
private theorem box26070_0_gram0_checked : box26070_0_gram0.checkToFrom row26070Orientation.signs (fun _ => false) box26070_0_start = true :=
  Tree.checkToFrom_split_eq box26070_0_gram0_run box26070_0_gram0_left_eq box26070_0_gram0_right_eq box26070_0_gram1_checked box26070_0_gram4_checked

def box26070_0 : CoherenceTree 12 := .box box26070_0_gram0

theorem box26070_0_checked : box26070_0.withAngles row26070Pattern row26070Orientation.signs row26070Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26070Pattern) (s := row26070Orientation.signs) (cuts := row26070Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box26070_0_gram0)
    box26070_0_start_eq box26070_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

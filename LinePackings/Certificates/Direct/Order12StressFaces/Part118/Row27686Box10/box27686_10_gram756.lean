module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram755_left.bind (run row27686Orientation.signs 3 0x75a1a471a941))).map Grid.toRows)
private def box27686_10_gram756_run0 : Option (Grid 12) := box27686_10_gram756_run0Rows.map Grid.ofRows
private theorem box27686_10_gram756_run0_eq : (box27686_10_gram755_left.bind (run row27686Orientation.signs 3 0x75a1a471a941)) = box27686_10_gram756_run0 := by decide +kernel

private theorem box27686_10_gram756_run : box27686_10_gram755_left.bind (run row27686Orientation.signs 3 0x75a1a471a941) = box27686_10_gram756_run0 :=
  box27686_10_gram756_run0_eq

private def box27686_10_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram756_run0 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram756_left : Option (Grid 12) := box27686_10_gram756_leftRows.map Grid.ofRows
private theorem box27686_10_gram756_left_eq : splitChild? row27686Orientation.signs box27686_10_gram756_run0 0 0 3 7 (25494626666839) false = box27686_10_gram756_left := by decide +kernel

private def box27686_10_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram756_run0 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram756_right : Option (Grid 12) := box27686_10_gram756_rightRows.map Grid.ofRows
private theorem box27686_10_gram756_right_eq : splitChild? row27686Orientation.signs box27686_10_gram756_run0 0 0 3 7 (25494626666839) true = box27686_10_gram756_right := by decide +kernel

private theorem box27686_10_gram757_run : box27686_10_gram756_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram756_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram756_left

private def box27686_10_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram756_left 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram757_left : Option (Grid 12) := box27686_10_gram757_leftRows.map Grid.ofRows
private theorem box27686_10_gram757_left_eq : splitChild? row27686Orientation.signs box27686_10_gram756_left 0 0 1 7 (-77369874984236) false = box27686_10_gram757_left := by decide +kernel

private def box27686_10_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram756_left 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram757_right : Option (Grid 12) := box27686_10_gram757_rightRows.map Grid.ofRows
private theorem box27686_10_gram757_right_eq : splitChild? row27686Orientation.signs box27686_10_gram756_left 0 0 1 7 (-77369874984236) true = box27686_10_gram757_right := by decide +kernel

private def box27686_10_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram757_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490b398b79491748493a983978398738173874184a0a9409840974087a384935273a0738073809198715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_10_gram758_run0 : Option (Grid 12) := box27686_10_gram758_run0Rows.map Grid.ofRows
private theorem box27686_10_gram758_run0_eq : (box27686_10_gram757_left.bind (run row27686Orientation.signs 32 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490b398b79491748493a983978398738173874184a0a9409840974087a384935273a0738073809198715371a34197314031327087a3914375a1a471a37143717031)) = box27686_10_gram758_run0 := by decide +kernel

private def box27686_10_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram758_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490))).map Grid.toRows)
private def box27686_10_gram758_run32 : Option (Grid 12) := box27686_10_gram758_run32Rows.map Grid.ofRows
private theorem box27686_10_gram758_run32_eq : (box27686_10_gram758_run0.bind (run row27686Orientation.signs 32 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490)) = box27686_10_gram758_run32 := by decide +kernel

private def box27686_10_gram758_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram758_run32.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_10_gram758_run64 : Option (Grid 12) := box27686_10_gram758_run64Rows.map Grid.ofRows
private theorem box27686_10_gram758_run64_eq : (box27686_10_gram758_run32.bind (run row27686Orientation.signs 1 0xb265)) = box27686_10_gram758_run64 := by decide +kernel

private theorem box27686_10_gram758_run : box27686_10_gram757_left.bind (run row27686Orientation.signs 65 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490b398b79491748493a983978398738173874184a0a9409840974087a384935273a0738073809198715371a34197314031327087a3914375a1a471a37143717031) = box27686_10_gram758_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490b398b79491748493a983978398738173874184a0a9409840974087a384935273a0738073809198715371a34197314031327087a3914375a1a471a37143717031 box27686_10_gram758_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490 box27686_10_gram758_run32_eq (box27686_10_gram758_run64_eq))

def box27686_10_gram758 : Tree 12 := .close 65 0xb265b273b753b562b352b732b7818741b7a8b2a8b398b19884a752b6b265b2a39873b573a273827387a1ba81b7818741b398b19898a3b193a98381738741a341a490b398b79491748493a983978398738173874184a0a9409840974087a384935273a0738073809198715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_10_gram758_checked : box27686_10_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram757_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram758_run (by decide +kernel)

private def box27686_10_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram757_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a592a3217376929671a62186219840321096b861a592a3a621862161a582a3a273827381732173a6537653635287418041984032108493a98397835273817321738073637284719741a94091409810321087a384732173a0738073a3414031327087a3914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_10_gram759_run0 : Option (Grid 12) := box27686_10_gram759_run0Rows.map Grid.ofRows
private theorem box27686_10_gram759_run0_eq : (box27686_10_gram757_right.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a592a3217376929671a62186219840321096b861a592a3a621862161a582a3a273827381732173a6537653635287418041984032108493a98397835273817321738073637284719741a94091409810321087a384732173a0738073a3414031327087a3914387a175a1a471a371537143717031)) = box27686_10_gram759_run0 := by decide +kernel

private def box27686_10_gram759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram759_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a592a3217376929671a62186219840321096b861a592a3a621862161a582a3a273827381732173a65376536352874180419840))).map Grid.toRows)
private def box27686_10_gram759_run32 : Option (Grid 12) := box27686_10_gram759_run32Rows.map Grid.ofRows
private theorem box27686_10_gram759_run32_eq : (box27686_10_gram759_run0.bind (run row27686Orientation.signs 32 0x9762769196719761762196b861a592a3217376929671a62186219840321096b861a592a3a621862161a582a3a273827381732173a65376536352874180419840)) = box27686_10_gram759_run32 := by decide +kernel

private theorem box27686_10_gram759_run : box27686_10_gram757_right.bind (run row27686Orientation.signs 64 0x9762769196719761762196b861a592a3217376929671a62186219840321096b861a592a3a621862161a582a3a273827381732173a6537653635287418041984032108493a98397835273817321738073637284719741a94091409810321087a384732173a0738073a3414031327087a3914387a175a1a471a371537143717031) = box27686_10_gram759_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x9762769196719761762196b861a592a3217376929671a62186219840321096b861a592a3a621862161a582a3a273827381732173a6537653635287418041984032108493a98397835273817321738073637284719741a94091409810321087a384732173a0738073a3414031327087a3914387a175a1a471a371537143717031 box27686_10_gram759_run0_eq (box27686_10_gram759_run32_eq)

def box27686_10_gram759 : Tree 12 := .close 64 0x9762769196719761762196b861a592a3217376929671a62186219840321096b861a592a3a621862161a582a3a273827381732173a6537653635287418041984032108493a98397835273817321738073637284719741a94091409810321087a384732173a0738073a3414031327087a3914387a175a1a471a371537143717031
private theorem box27686_10_gram759_checked : box27686_10_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram757_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram759_run (by decide +kernel)

def box27686_10_gram757 : Tree 12 := .split 0 0x0 1 7 (-77369874984236) box27686_10_gram758 box27686_10_gram759
private theorem box27686_10_gram757_checked : box27686_10_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram756_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram757_run box27686_10_gram757_left_eq box27686_10_gram757_right_eq box27686_10_gram758_checked box27686_10_gram759_checked

private def box27686_10_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram756_right.bind (run row27686Orientation.signs 4 0x9140a34140314371))).map Grid.toRows)
private def box27686_10_gram760_run0 : Option (Grid 12) := box27686_10_gram760_run0Rows.map Grid.ofRows
private theorem box27686_10_gram760_run0_eq : (box27686_10_gram756_right.bind (run row27686Orientation.signs 4 0x9140a34140314371)) = box27686_10_gram760_run0 := by decide +kernel

private theorem box27686_10_gram760_run : box27686_10_gram756_right.bind (run row27686Orientation.signs 4 0x9140a34140314371) = box27686_10_gram760_run0 :=
  box27686_10_gram760_run0_eq

private def box27686_10_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram760_run0 0 0 1 7 (-77369874984236) false).map Grid.toRows)
private def box27686_10_gram760_left : Option (Grid 12) := box27686_10_gram760_leftRows.map Grid.ofRows
private theorem box27686_10_gram760_left_eq : splitChild? row27686Orientation.signs box27686_10_gram760_run0 0 0 1 7 (-77369874984236) false = box27686_10_gram760_left := by decide +kernel

private def box27686_10_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram760_run0 0 0 1 7 (-77369874984236) true).map Grid.toRows)
private def box27686_10_gram760_right : Option (Grid 12) := box27686_10_gram760_rightRows.map Grid.ofRows
private theorem box27686_10_gram760_right_eq : splitChild? row27686Orientation.signs box27686_10_gram760_run0 0 0 1 7 (-77369874984236) true = box27686_10_gram760_right := by decide +kernel

private def box27686_10_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram760_left.bind (run row27686Orientation.signs 32 0x93a8a39898a3a940a0848493a073a09180918471a3419031a490a9409140843098109174a9839783a07380739871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_10_gram761_run0 : Option (Grid 12) := box27686_10_gram761_run0Rows.map Grid.ofRows
private theorem box27686_10_gram761_run0_eq : (box27686_10_gram760_left.bind (run row27686Orientation.signs 32 0x93a8a39898a3a940a0848493a073a09180918471a3419031a490a9409140843098109174a9839783a07380739871a3419731403187a39143a471a37143717031)) = box27686_10_gram761_run0 := by decide +kernel

private theorem box27686_10_gram761_run : box27686_10_gram760_left.bind (run row27686Orientation.signs 32 0x93a8a39898a3a940a0848493a073a09180918471a3419031a490a9409140843098109174a9839783a07380739871a3419731403187a39143a471a37143717031) = box27686_10_gram761_run0 :=
  box27686_10_gram761_run0_eq

def box27686_10_gram761 : Tree 12 := .close 32 0x93a8a39898a3a940a0848493a073a09180918471a3419031a490a9409140843098109174a9839783a07380739871a3419731403187a39143a471a37143717031
private theorem box27686_10_gram761_checked : box27686_10_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram760_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram761_run (by decide +kernel)

private def box27686_10_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram760_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a18471874181738741849381738471874184a098409140843087a38493a2735273a073807380919871a34197314031327087a3914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_10_gram762_run0 : Option (Grid 12) := box27686_10_gram762_run0Rows.map Grid.ofRows
private theorem box27686_10_gram762_run0_eq : (box27686_10_gram760_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a18471874181738741849381738471874184a098409140843087a38493a2735273a073807380919871a34197314031327087a3914375a1a471a371537143717031)) = box27686_10_gram762_run0 := by decide +kernel

private def box27686_10_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram762_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a1))).map Grid.toRows)
private def box27686_10_gram762_run32 : Option (Grid 12) := box27686_10_gram762_run32Rows.map Grid.ofRows
private theorem box27686_10_gram762_run32_eq : (box27686_10_gram762_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a1)) = box27686_10_gram762_run32 := by decide +kernel

private def box27686_10_gram762_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram762_run32.bind (run row27686Orientation.signs 17 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783))).map Grid.toRows)
private def box27686_10_gram762_run64 : Option (Grid 12) := box27686_10_gram762_run64Rows.map Grid.ofRows
private theorem box27686_10_gram762_run64_eq : (box27686_10_gram762_run32.bind (run row27686Orientation.signs 17 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783)) = box27686_10_gram762_run64 := by decide +kernel

private theorem box27686_10_gram762_run : box27686_10_gram760_right.bind (run row27686Orientation.signs 81 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a18471874181738741849381738471874184a098409140843087a38493a2735273a073807380919871a34197314031327087a3914375a1a471a371537143717031) = box27686_10_gram762_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a18471874181738741849381738471874184a098409140843087a38493a2735273a073807380919871a34197314031327087a3914375a1a471a371537143717031 box27686_10_gram762_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a1 box27686_10_gram762_run32_eq (box27686_10_gram762_run64_eq))

def box27686_10_gram762 : Tree 12 := .close 81 0xb265b573b273b753b562b352b5327532b7818741b398b19852b6b2659174b2a39783b573817387a1ba81b781847187419840b398b198b7949174b19397838173807387a184719840b3988173807387a18471874190319840917497838173807387a18471874181738741849381738471874184a098409140843087a38493a2735273a073807380919871a34197314031327087a3914375a1a471a371537143717031
private theorem box27686_10_gram762_checked : box27686_10_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram760_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram762_run (by decide +kernel)

def box27686_10_gram760 : Tree 12 := .split 4 0x9140a34140314371 1 7 (-77369874984236) box27686_10_gram761 box27686_10_gram762
private theorem box27686_10_gram760_checked : box27686_10_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram756_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram760_run box27686_10_gram760_left_eq box27686_10_gram760_right_eq box27686_10_gram761_checked box27686_10_gram762_checked

def box27686_10_gram756 : Tree 12 := .split 3 0x75a1a471a941 3 7 (25494626666839) box27686_10_gram757 box27686_10_gram760
theorem box27686_10_gram756_checked : box27686_10_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram755_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram756_run box27686_10_gram756_left_eq box27686_10_gram756_right_eq box27686_10_gram757_checked box27686_10_gram760_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

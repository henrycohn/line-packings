module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

/-! # Gram checks for row 21932 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram16_right.bind (run row21932Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21932_15_gram34_run0 : Option (Grid 12) := box21932_15_gram34_run0Rows.map Grid.ofRows
private theorem box21932_15_gram34_run0_eq : (box21932_15_gram16_right.bind (run row21932Orientation.signs 3 0x764254314321)) = box21932_15_gram34_run0 := by decide +kernel

private theorem box21932_15_gram34_run : box21932_15_gram16_right.bind (run row21932Orientation.signs 3 0x764254314321) = box21932_15_gram34_run0 :=
  box21932_15_gram34_run0_eq

private def box21932_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram34_run0 0 0 1 2 (73438564056865) false).map Grid.toRows)
private def box21932_15_gram34_left : Option (Grid 12) := box21932_15_gram34_leftRows.map Grid.ofRows
private theorem box21932_15_gram34_left_eq : splitChild? row21932Orientation.signs box21932_15_gram34_run0 0 0 1 2 (73438564056865) false = box21932_15_gram34_left := by decide +kernel

private def box21932_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram34_run0 0 0 1 2 (73438564056865) true).map Grid.toRows)
private def box21932_15_gram34_right : Option (Grid 12) := box21932_15_gram34_rightRows.map Grid.ofRows
private theorem box21932_15_gram34_right_eq : splitChild? row21932Orientation.signs box21932_15_gram34_run0 0 0 1 2 (73438564056865) true = box21932_15_gram34_right := by decide +kernel

private def box21932_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram34_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_15_gram35_run0 : Option (Grid 12) := box21932_15_gram35_run0Rows.map Grid.ofRows
private theorem box21932_15_gram35_run0_eq : (box21932_15_gram34_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_15_gram35_run0 := by decide +kernel

private theorem box21932_15_gram35_run : box21932_15_gram34_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_15_gram35_run0 :=
  box21932_15_gram35_run0_eq

def box21932_15_gram35 : Tree 12 := .close 2 0x10323251
private theorem box21932_15_gram35_checked : box21932_15_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram35_run (by decide +kernel)

private def box21932_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram34_right.bind (run row21932Orientation.signs 1 0x6172))).map Grid.toRows)
private def box21932_15_gram36_run0 : Option (Grid 12) := box21932_15_gram36_run0Rows.map Grid.ofRows
private theorem box21932_15_gram36_run0_eq : (box21932_15_gram34_right.bind (run row21932Orientation.signs 1 0x6172)) = box21932_15_gram36_run0 := by decide +kernel

private theorem box21932_15_gram36_run : box21932_15_gram34_right.bind (run row21932Orientation.signs 1 0x6172) = box21932_15_gram36_run0 :=
  box21932_15_gram36_run0_eq

private def box21932_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram36_run0 0 0 2 4 (-77326814621216) false).map Grid.toRows)
private def box21932_15_gram36_left : Option (Grid 12) := box21932_15_gram36_leftRows.map Grid.ofRows
private theorem box21932_15_gram36_left_eq : splitChild? row21932Orientation.signs box21932_15_gram36_run0 0 0 2 4 (-77326814621216) false = box21932_15_gram36_left := by decide +kernel

private def box21932_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram36_run0 0 0 2 4 (-77326814621216) true).map Grid.toRows)
private def box21932_15_gram36_right : Option (Grid 12) := box21932_15_gram36_rightRows.map Grid.ofRows
private theorem box21932_15_gram36_right_eq : splitChild? row21932Orientation.signs box21932_15_gram36_run0 0 0 2 4 (-77326814621216) true = box21932_15_gram36_right := by decide +kernel

private theorem box21932_15_gram37_run : box21932_15_gram36_left.bind (run row21932Orientation.signs 0 0x0) = box21932_15_gram36_left :=
  run_from_zero row21932Orientation.signs 0 box21932_15_gram36_left

private def box21932_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram36_left 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21932_15_gram37_left : Option (Grid 12) := box21932_15_gram37_leftRows.map Grid.ofRows
private theorem box21932_15_gram37_left_eq : splitChild? row21932Orientation.signs box21932_15_gram36_left 0 0 1 2 (81032679906177) false = box21932_15_gram37_left := by decide +kernel

private def box21932_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram36_left 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21932_15_gram37_right : Option (Grid 12) := box21932_15_gram37_rightRows.map Grid.ofRows
private theorem box21932_15_gram37_right_eq : splitChild? row21932Orientation.signs box21932_15_gram36_left 0 0 1 2 (81032679906177) true = box21932_15_gram37_right := by decide +kernel

private def box21932_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram37_left.bind (run row21932Orientation.signs 23 0xb49094609043813280328271946090439460b065a274b04360726542714270425421732153214321502140213210))).map Grid.toRows)
private def box21932_15_gram38_run0 : Option (Grid 12) := box21932_15_gram38_run0Rows.map Grid.ofRows
private theorem box21932_15_gram38_run0_eq : (box21932_15_gram37_left.bind (run row21932Orientation.signs 23 0xb49094609043813280328271946090439460b065a274b04360726542714270425421732153214321502140213210)) = box21932_15_gram38_run0 := by decide +kernel

private theorem box21932_15_gram38_run : box21932_15_gram37_left.bind (run row21932Orientation.signs 23 0xb49094609043813280328271946090439460b065a274b04360726542714270425421732153214321502140213210) = box21932_15_gram38_run0 :=
  box21932_15_gram38_run0_eq

private def box21932_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram38_run0 0 0 2 4 (-82071858887978) false).map Grid.toRows)
private def box21932_15_gram38_left : Option (Grid 12) := box21932_15_gram38_leftRows.map Grid.ofRows
private theorem box21932_15_gram38_left_eq : splitChild? row21932Orientation.signs box21932_15_gram38_run0 0 0 2 4 (-82071858887978) false = box21932_15_gram38_left := by decide +kernel

private def box21932_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram38_run0 0 0 2 4 (-82071858887978) true).map Grid.toRows)
private def box21932_15_gram38_right : Option (Grid 12) := box21932_15_gram38_rightRows.map Grid.ofRows
private theorem box21932_15_gram38_right_eq : splitChild? row21932Orientation.signs box21932_15_gram38_run0 0 0 2 4 (-82071858887978) true = box21932_15_gram38_right := by decide +kernel

private def box21932_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram38_left.bind (run row21932Orientation.signs 32 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a04275328432813280329871867182716541b690a9609460a940a086a674a274b054a743914390438672607297627642734271426142a04270425421432140219240))).map Grid.toRows)
private def box21932_15_gram39_run0 : Option (Grid 12) := box21932_15_gram39_run0Rows.map Grid.ofRows
private theorem box21932_15_gram39_run0_eq : (box21932_15_gram38_left.bind (run row21932Orientation.signs 32 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a04275328432813280329871867182716541b690a9609460a940a086a674a274b054a743914390438672607297627642734271426142a04270425421432140219240)) = box21932_15_gram39_run0 := by decide +kernel

private def box21932_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram39_run0.bind (run row21932Orientation.signs 32 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a042))).map Grid.toRows)
private def box21932_15_gram39_run32 : Option (Grid 12) := box21932_15_gram39_run32Rows.map Grid.ofRows
private theorem box21932_15_gram39_run32_eq : (box21932_15_gram39_run0.bind (run row21932Orientation.signs 32 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a042)) = box21932_15_gram39_run32 := by decide +kernel

private def box21932_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram39_run32.bind (run row21932Orientation.signs 6 0xba85b865a5b485b4b8a4b854))).map Grid.toRows)
private def box21932_15_gram39_run64 : Option (Grid 12) := box21932_15_gram39_run64Rows.map Grid.ofRows
private theorem box21932_15_gram39_run64_eq : (box21932_15_gram39_run32.bind (run row21932Orientation.signs 6 0xba85b865a5b485b4b8a4b854)) = box21932_15_gram39_run64 := by decide +kernel

private theorem box21932_15_gram39_run : box21932_15_gram38_left.bind (run row21932Orientation.signs 70 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a04275328432813280329871867182716541b690a9609460a940a086a674a274b054a743914390438672607297627642734271426142a04270425421432140219240) = box21932_15_gram39_run64 :=
  run_from_eq row21932Orientation.signs 32 38 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a04275328432813280329871867182716541b690a9609460a940a086a674a274b054a743914390438672607297627642734271426142a04270425421432140219240 box21932_15_gram39_run0_eq (run_from_eq row21932Orientation.signs 32 6 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a042 box21932_15_gram39_run32_eq (box21932_15_gram39_run64_eq))

def box21932_15_gram39 : Tree 12 := .close 70 0xba85b865a5b485b4b8a4b854a53284328271b4a0b690b490a340a24086ba84baa0b6b0a6b865b065b8a48532813286718271b6a0b4a0b690b4909460a0b9a086b065849390436572a342a04275328432813280329871867182716541b690a9609460a940a086a674a274b054a743914390438672607297627642734271426142a04270425421432140219240
private theorem box21932_15_gram39_checked : box21932_15_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram39_run (by decide +kernel)

private def box21932_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram38_right.bind (run row21932Orientation.signs 32 0xb0a6a08686b5b6858675b06585b480b4b8a4a6b0b4a0b690b49084baa0b9b865b065b690b490a9609460a0868675b0659043a04285327532843282716541b6909460b065a274b054a7439043607276427342714261427042542143214021))).map Grid.toRows)
private def box21932_15_gram40_run0 : Option (Grid 12) := box21932_15_gram40_run0Rows.map Grid.ofRows
private theorem box21932_15_gram40_run0_eq : (box21932_15_gram38_right.bind (run row21932Orientation.signs 32 0xb0a6a08686b5b6858675b06585b480b4b8a4a6b0b4a0b690b49084baa0b9b865b065b690b490a9609460a0868675b0659043a04285327532843282716541b6909460b065a274b054a7439043607276427342714261427042542143214021)) = box21932_15_gram40_run0 := by decide +kernel

private def box21932_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram40_run0.bind (run row21932Orientation.signs 15 0xb0a6a08686b5b6858675b06585b480b4b8a4a6b0b4a0b690b49084baa0b9))).map Grid.toRows)
private def box21932_15_gram40_run32 : Option (Grid 12) := box21932_15_gram40_run32Rows.map Grid.ofRows
private theorem box21932_15_gram40_run32_eq : (box21932_15_gram40_run0.bind (run row21932Orientation.signs 15 0xb0a6a08686b5b6858675b06585b480b4b8a4a6b0b4a0b690b49084baa0b9)) = box21932_15_gram40_run32 := by decide +kernel

private theorem box21932_15_gram40_run : box21932_15_gram38_right.bind (run row21932Orientation.signs 47 0xb0a6a08686b5b6858675b06585b480b4b8a4a6b0b4a0b690b49084baa0b9b865b065b690b490a9609460a0868675b0659043a04285327532843282716541b6909460b065a274b054a7439043607276427342714261427042542143214021) = box21932_15_gram40_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0xb0a6a08686b5b6858675b06585b480b4b8a4a6b0b4a0b690b49084baa0b9b865b065b690b490a9609460a0868675b0659043a04285327532843282716541b6909460b065a274b054a7439043607276427342714261427042542143214021 box21932_15_gram40_run0_eq (box21932_15_gram40_run32_eq)

def box21932_15_gram40 : Tree 12 := .close 47 0xb0a6a08686b5b6858675b06585b480b4b8a4a6b0b4a0b690b49084baa0b9b865b065b690b490a9609460a0868675b0659043a04285327532843282716541b6909460b065a274b054a7439043607276427342714261427042542143214021
private theorem box21932_15_gram40_checked : box21932_15_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram40_run (by decide +kernel)

def box21932_15_gram38 : Tree 12 := .split 23 0xb49094609043813280328271946090439460b065a274b04360726542714270425421732153214321502140213210 2 4 (-82071858887978) box21932_15_gram39 box21932_15_gram40
private theorem box21932_15_gram38_checked : box21932_15_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram38_run box21932_15_gram38_left_eq box21932_15_gram38_right_eq box21932_15_gram39_checked box21932_15_gram40_checked

private def box21932_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram37_right.bind (run row21932Orientation.signs 11 0x9460a743607270427532732153214321502140213210))).map Grid.toRows)
private def box21932_15_gram41_run0 : Option (Grid 12) := box21932_15_gram41_run0Rows.map Grid.ofRows
private theorem box21932_15_gram41_run0_eq : (box21932_15_gram37_right.bind (run row21932Orientation.signs 11 0x9460a743607270427532732153214321502140213210)) = box21932_15_gram41_run0 := by decide +kernel

private theorem box21932_15_gram41_run : box21932_15_gram37_right.bind (run row21932Orientation.signs 11 0x9460a743607270427532732153214321502140213210) = box21932_15_gram41_run0 :=
  box21932_15_gram41_run0_eq

private def box21932_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram41_run0 0 0 2 4 (-82071858887978) false).map Grid.toRows)
private def box21932_15_gram41_left : Option (Grid 12) := box21932_15_gram41_leftRows.map Grid.ofRows
private theorem box21932_15_gram41_left_eq : splitChild? row21932Orientation.signs box21932_15_gram41_run0 0 0 2 4 (-82071858887978) false = box21932_15_gram41_left := by decide +kernel

private def box21932_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram41_run0 0 0 2 4 (-82071858887978) true).map Grid.toRows)
private def box21932_15_gram41_right : Option (Grid 12) := box21932_15_gram41_rightRows.map Grid.ofRows
private theorem box21932_15_gram41_right_eq : splitChild? row21932Orientation.signs box21932_15_gram41_run0 0 0 2 4 (-82071858887978) true = box21932_15_gram41_right := by decide +kernel

private def box21932_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram41_left.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b0548493954390436572a142a04275328132803285718271b490986094608675b065a674a274a743b043904365726072764265427342714261427042853281328271542143214021))).map Grid.toRows)
private def box21932_15_gram42_run0 : Option (Grid 12) := box21932_15_gram42_run0Rows.map Grid.ofRows
private theorem box21932_15_gram42_run0_eq : (box21932_15_gram41_left.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b0548493954390436572a142a04275328132803285718271b490986094608675b065a674a274a743b043904365726072764265427342714261427042853281328271542143214021)) = box21932_15_gram42_run0 := by decide +kernel

private def box21932_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram42_run0.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b054849395439043))).map Grid.toRows)
private def box21932_15_gram42_run32 : Option (Grid 12) := box21932_15_gram42_run32Rows.map Grid.ofRows
private theorem box21932_15_gram42_run32_eq : (box21932_15_gram42_run0.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b054849395439043)) = box21932_15_gram42_run32 := by decide +kernel

private def box21932_15_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram42_run32.bind (run row21932Orientation.signs 12 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a4853284328132))).map Grid.toRows)
private def box21932_15_gram42_run64 : Option (Grid 12) := box21932_15_gram42_run64Rows.map Grid.ofRows
private theorem box21932_15_gram42_run64_eq : (box21932_15_gram42_run32.bind (run row21932Orientation.signs 12 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a4853284328132)) = box21932_15_gram42_run64 := by decide +kernel

private theorem box21932_15_gram42_run : box21932_15_gram41_left.bind (run row21932Orientation.signs 76 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b0548493954390436572a142a04275328132803285718271b490986094608675b065a674a274a743b043904365726072764265427342714261427042853281328271542143214021) = box21932_15_gram42_run64 :=
  run_from_eq row21932Orientation.signs 32 44 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b0548493954390436572a142a04275328132803285718271b490986094608675b065a674a274a743b043904365726072764265427342714261427042853281328271542143214021 box21932_15_gram42_run0_eq (run_from_eq row21932Orientation.signs 32 12 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b054849395439043 box21932_15_gram42_run32_eq (box21932_15_gram42_run64_eq))

def box21932_15_gram42 : Tree 12 := .close 76 0xb1a8a1b6b1a6b175b865b765a1b4b8a4b7a485328432813286718271a6b0b6a0b4a0b690b490a0b9b175b065b7a4b054b74381328271a9b0b6a0b4a0b690b490a960a086b06581328271b6909460b695b0548493954390436572a142a04275328132803285718271b490986094608675b065a674a274a743b043904365726072764265427342714261427042853281328271542143214021
private theorem box21932_15_gram42_checked : box21932_15_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram42_run (by decide +kernel)

private def box21932_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram41_right.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054954390436572a142a04285327532843281328032867185718271b4909460b065a274b04390438672607276426542734271426142704281328271542143214021))).map Grid.toRows)
private def box21932_15_gram43_run0 : Option (Grid 12) := box21932_15_gram43_run0Rows.map Grid.ofRows
private theorem box21932_15_gram43_run0_eq : (box21932_15_gram41_right.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054954390436572a142a04285327532843281328032867185718271b4909460b065a274b04390438672607276426542734271426142704281328271542143214021)) = box21932_15_gram43_run0 := by decide +kernel

private def box21932_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram43_run0.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054))).map Grid.toRows)
private def box21932_15_gram43_run32 : Option (Grid 12) := box21932_15_gram43_run32Rows.map Grid.ofRows
private theorem box21932_15_gram43_run32_eq : (box21932_15_gram43_run0.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054)) = box21932_15_gram43_run32 := by decide +kernel

private def box21932_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram43_run32.bind (run row21932Orientation.signs 4 0xb1a8a1b6b1a6b175))).map Grid.toRows)
private def box21932_15_gram43_run64 : Option (Grid 12) := box21932_15_gram43_run64Rows.map Grid.ofRows
private theorem box21932_15_gram43_run64_eq : (box21932_15_gram43_run32.bind (run row21932Orientation.signs 4 0xb1a8a1b6b1a6b175)) = box21932_15_gram43_run64 := by decide +kernel

private theorem box21932_15_gram43_run : box21932_15_gram41_right.bind (run row21932Orientation.signs 68 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054954390436572a142a04285327532843281328032867185718271b4909460b065a274b04390438672607276426542734271426142704281328271542143214021) = box21932_15_gram43_run64 :=
  run_from_eq row21932Orientation.signs 32 36 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054954390436572a142a04285327532843281328032867185718271b4909460b065a274b04390438672607276426542734271426142704281328271542143214021 box21932_15_gram43_run0_eq (run_from_eq row21932Orientation.signs 32 4 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054 box21932_15_gram43_run32_eq (box21932_15_gram43_run64_eq))

def box21932_15_gram43 : Tree 12 := .close 68 0xb1a8a1b6b1a6b175b865a1b4b8a4b7a4b6a0b4a0b690b490a640a0b9b175b065b7a4b4a0b690b490a960a0b9a086b065a784b154803286718271b690a9609460a940a086b695b054954390436572a142a04285327532843281328032867185718271b4909460b065a274b04390438672607276426542734271426142704281328271542143214021
private theorem box21932_15_gram43_checked : box21932_15_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram43_run (by decide +kernel)

def box21932_15_gram41 : Tree 12 := .split 11 0x9460a743607270427532732153214321502140213210 2 4 (-82071858887978) box21932_15_gram42 box21932_15_gram43
private theorem box21932_15_gram41_checked : box21932_15_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram41_run box21932_15_gram41_left_eq box21932_15_gram41_right_eq box21932_15_gram42_checked box21932_15_gram43_checked

def box21932_15_gram37 : Tree 12 := .split 0 0x0 1 2 (81032679906177) box21932_15_gram38 box21932_15_gram41
private theorem box21932_15_gram37_checked : box21932_15_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram37_run box21932_15_gram37_left_eq box21932_15_gram37_right_eq box21932_15_gram38_checked box21932_15_gram41_checked

private def box21932_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram36_right.bind (run row21932Orientation.signs 17 0x94609043946090439460904394609043a0429460a264607276427142704243214021))).map Grid.toRows)
private def box21932_15_gram44_run0 : Option (Grid 12) := box21932_15_gram44_run0Rows.map Grid.ofRows
private theorem box21932_15_gram44_run0_eq : (box21932_15_gram36_right.bind (run row21932Orientation.signs 17 0x94609043946090439460904394609043a0429460a264607276427142704243214021)) = box21932_15_gram44_run0 := by decide +kernel

private theorem box21932_15_gram44_run : box21932_15_gram36_right.bind (run row21932Orientation.signs 17 0x94609043946090439460904394609043a0429460a264607276427142704243214021) = box21932_15_gram44_run0 :=
  box21932_15_gram44_run0_eq

private def box21932_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram44_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21932_15_gram44_left : Option (Grid 12) := box21932_15_gram44_leftRows.map Grid.ofRows
private theorem box21932_15_gram44_left_eq : splitChild? row21932Orientation.signs box21932_15_gram44_run0 0 0 1 2 (81032679906177) false = box21932_15_gram44_left := by decide +kernel

private def box21932_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram44_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21932_15_gram44_right : Option (Grid 12) := box21932_15_gram44_rightRows.map Grid.ofRows
private theorem box21932_15_gram44_right_eq : splitChild? row21932Orientation.signs box21932_15_gram44_run0 0 0 1 2 (81032679906177) true = box21932_15_gram44_right := by decide +kernel

private def box21932_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram44_left.bind (run row21932Orientation.signs 32 0x54a8a587a5b685b6b8a6a5b4b8a4a6b0b6a0b4a0b690b490a760a0b9a0868675b065853286718271b690a9609460a086b065904384328132803286718271b6909460b0659043813282719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21932_15_gram45_run0 : Option (Grid 12) := box21932_15_gram45_run0Rows.map Grid.ofRows
private theorem box21932_15_gram45_run0_eq : (box21932_15_gram44_left.bind (run row21932Orientation.signs 32 0x54a8a587a5b685b6b8a6a5b4b8a4a6b0b6a0b4a0b690b490a760a0b9a0868675b065853286718271b690a9609460a086b065904384328132803286718271b6909460b0659043813282719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210)) = box21932_15_gram45_run0 := by decide +kernel

private def box21932_15_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram45_run0.bind (run row21932Orientation.signs 32 0x54a8a587a5b685b6b8a6a5b4b8a4a6b0b6a0b4a0b690b490a760a0b9a0868675b065853286718271b690a9609460a086b065904384328132803286718271b690))).map Grid.toRows)
private def box21932_15_gram45_run32 : Option (Grid 12) := box21932_15_gram45_run32Rows.map Grid.ofRows
private theorem box21932_15_gram45_run32_eq : (box21932_15_gram45_run0.bind (run row21932Orientation.signs 32 0x54a8a587a5b685b6b8a6a5b4b8a4a6b0b6a0b4a0b690b490a760a0b9a0868675b065853286718271b690a9609460a086b065904384328132803286718271b690)) = box21932_15_gram45_run32 := by decide +kernel

private theorem box21932_15_gram45_run : box21932_15_gram44_left.bind (run row21932Orientation.signs 64 0x54a8a587a5b685b6b8a6a5b4b8a4a6b0b6a0b4a0b690b490a760a0b9a0868675b065853286718271b690a9609460a086b065904384328132803286718271b6909460b0659043813282719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210) = box21932_15_gram45_run32 :=
  run_from_eq row21932Orientation.signs 32 32 0x54a8a587a5b685b6b8a6a5b4b8a4a6b0b6a0b4a0b690b490a760a0b9a0868675b065853286718271b690a9609460a086b065904384328132803286718271b6909460b0659043813282719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210 box21932_15_gram45_run0_eq (box21932_15_gram45_run32_eq)

def box21932_15_gram45 : Tree 12 := .close 64 0x54a8a587a5b685b6b8a6a5b4b8a4a6b0b6a0b4a0b690b490a760a0b9a0868675b065853286718271b690a9609460a086b065904384328132803286718271b6909460b0659043813282719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210
private theorem box21932_15_gram45_checked : box21932_15_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram45_run (by decide +kernel)

private def box21932_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram44_right.bind (run row21932Orientation.signs 19 0xb490b0659043813282719460b043904360726542704275325421732153214321502140213210))).map Grid.toRows)
private def box21932_15_gram46_run0 : Option (Grid 12) := box21932_15_gram46_run0Rows.map Grid.ofRows
private theorem box21932_15_gram46_run0_eq : (box21932_15_gram44_right.bind (run row21932Orientation.signs 19 0xb490b0659043813282719460b043904360726542704275325421732153214321502140213210)) = box21932_15_gram46_run0 := by decide +kernel

private theorem box21932_15_gram46_run : box21932_15_gram44_right.bind (run row21932Orientation.signs 19 0xb490b0659043813282719460b043904360726542704275325421732153214321502140213210) = box21932_15_gram46_run0 :=
  box21932_15_gram46_run0_eq

private def box21932_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram46_run0 0 0 2 4 (-72581770354455) false).map Grid.toRows)
private def box21932_15_gram46_left : Option (Grid 12) := box21932_15_gram46_leftRows.map Grid.ofRows
private theorem box21932_15_gram46_left_eq : splitChild? row21932Orientation.signs box21932_15_gram46_run0 0 0 2 4 (-72581770354455) false = box21932_15_gram46_left := by decide +kernel

private def box21932_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram46_run0 0 0 2 4 (-72581770354455) true).map Grid.toRows)
private def box21932_15_gram46_right : Option (Grid 12) := box21932_15_gram46_rightRows.map Grid.ofRows
private theorem box21932_15_gram46_right_eq : splitChild? row21932Orientation.signs box21932_15_gram46_run0 0 0 2 4 (-72581770354455) true = box21932_15_gram46_right := by decide +kernel

private def box21932_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram46_left.bind (run row21932Orientation.signs 32 0xb68585b4b8a484328271b4a0b690b490b86086ba84bab0a6a0868675b865b065b8a485328432813286718271b6a0b4a0b690b4909460a640a0b9a0868675b06584939043657275328132867185718271b690a96098609460a0868675b065b054b043904360727642654273427142614270428532813280328271542143214021))).map Grid.toRows)
private def box21932_15_gram47_run0 : Option (Grid 12) := box21932_15_gram47_run0Rows.map Grid.ofRows
private theorem box21932_15_gram47_run0_eq : (box21932_15_gram46_left.bind (run row21932Orientation.signs 32 0xb68585b4b8a484328271b4a0b690b490b86086ba84bab0a6a0868675b865b065b8a485328432813286718271b6a0b4a0b690b4909460a640a0b9a0868675b06584939043657275328132867185718271b690a96098609460a0868675b065b054b043904360727642654273427142614270428532813280328271542143214021)) = box21932_15_gram47_run0 := by decide +kernel

private def box21932_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram47_run0.bind (run row21932Orientation.signs 32 0xb68585b4b8a484328271b4a0b690b490b86086ba84bab0a6a0868675b865b065b8a485328432813286718271b6a0b4a0b690b4909460a640a0b9a0868675b065))).map Grid.toRows)
private def box21932_15_gram47_run32 : Option (Grid 12) := box21932_15_gram47_run32Rows.map Grid.ofRows
private theorem box21932_15_gram47_run32_eq : (box21932_15_gram47_run0.bind (run row21932Orientation.signs 32 0xb68585b4b8a484328271b4a0b690b490b86086ba84bab0a6a0868675b865b065b8a485328432813286718271b6a0b4a0b690b4909460a640a0b9a0868675b065)) = box21932_15_gram47_run32 := by decide +kernel

private theorem box21932_15_gram47_run : box21932_15_gram46_left.bind (run row21932Orientation.signs 64 0xb68585b4b8a484328271b4a0b690b490b86086ba84bab0a6a0868675b865b065b8a485328432813286718271b6a0b4a0b690b4909460a640a0b9a0868675b06584939043657275328132867185718271b690a96098609460a0868675b065b054b043904360727642654273427142614270428532813280328271542143214021) = box21932_15_gram47_run32 :=
  run_from_eq row21932Orientation.signs 32 32 0xb68585b4b8a484328271b4a0b690b490b86086ba84bab0a6a0868675b865b065b8a485328432813286718271b6a0b4a0b690b4909460a640a0b9a0868675b06584939043657275328132867185718271b690a96098609460a0868675b065b054b043904360727642654273427142614270428532813280328271542143214021 box21932_15_gram47_run0_eq (box21932_15_gram47_run32_eq)

def box21932_15_gram47 : Tree 12 := .close 64 0xb68585b4b8a484328271b4a0b690b490b86086ba84bab0a6a0868675b865b065b8a485328432813286718271b6a0b4a0b690b4909460a640a0b9a0868675b06584939043657275328132867185718271b690a96098609460a0868675b065b054b043904360727642654273427142614270428532813280328271542143214021
private theorem box21932_15_gram47_checked : box21932_15_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram47_run (by decide +kernel)

private def box21932_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram46_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_15_gram48_run0 : Option (Grid 12) := box21932_15_gram48_run0Rows.map Grid.ofRows
private theorem box21932_15_gram48_run0_eq : (box21932_15_gram46_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_15_gram48_run0 := by decide +kernel

private theorem box21932_15_gram48_run : box21932_15_gram46_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_15_gram48_run0 :=
  box21932_15_gram48_run0_eq

def box21932_15_gram48 : Tree 12 := .close 1 0x7642
private theorem box21932_15_gram48_checked : box21932_15_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram48_run (by decide +kernel)

def box21932_15_gram46 : Tree 12 := .split 19 0xb490b0659043813282719460b043904360726542704275325421732153214321502140213210 2 4 (-72581770354455) box21932_15_gram47 box21932_15_gram48
private theorem box21932_15_gram46_checked : box21932_15_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram46_run box21932_15_gram46_left_eq box21932_15_gram46_right_eq box21932_15_gram47_checked box21932_15_gram48_checked

def box21932_15_gram44 : Tree 12 := .split 17 0x94609043946090439460904394609043a0429460a264607276427142704243214021 1 2 (81032679906177) box21932_15_gram45 box21932_15_gram46
private theorem box21932_15_gram44_checked : box21932_15_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram44_run box21932_15_gram44_left_eq box21932_15_gram44_right_eq box21932_15_gram45_checked box21932_15_gram46_checked

def box21932_15_gram36 : Tree 12 := .split 1 0x6172 2 4 (-77326814621216) box21932_15_gram37 box21932_15_gram44
private theorem box21932_15_gram36_checked : box21932_15_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram34_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram36_run box21932_15_gram36_left_eq box21932_15_gram36_right_eq box21932_15_gram37_checked box21932_15_gram44_checked

def box21932_15_gram34 : Tree 12 := .split 3 0x764254314321 1 2 (73438564056865) box21932_15_gram35 box21932_15_gram36
theorem box21932_15_gram34_checked : box21932_15_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram34_run box21932_15_gram34_left_eq box21932_15_gram34_right_eq box21932_15_gram35_checked box21932_15_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

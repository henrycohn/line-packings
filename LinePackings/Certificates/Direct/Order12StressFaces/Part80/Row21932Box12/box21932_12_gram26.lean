module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box12.Bounds

/-! # Gram checks for row 21932 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram14_right.bind (run row21932Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21932_12_gram26_run0 : Option (Grid 12) := box21932_12_gram26_run0Rows.map Grid.ofRows
private theorem box21932_12_gram26_run0_eq : (box21932_12_gram14_right.bind (run row21932Orientation.signs 3 0x764254314321)) = box21932_12_gram26_run0 := by decide +kernel

private theorem box21932_12_gram26_run : box21932_12_gram14_right.bind (run row21932Orientation.signs 3 0x764254314321) = box21932_12_gram26_run0 :=
  box21932_12_gram26_run0_eq

private def box21932_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram26_run0 0 0 1 2 (70848703931598) false).map Grid.toRows)
private def box21932_12_gram26_left : Option (Grid 12) := box21932_12_gram26_leftRows.map Grid.ofRows
private theorem box21932_12_gram26_left_eq : splitChild? row21932Orientation.signs box21932_12_gram26_run0 0 0 1 2 (70848703931598) false = box21932_12_gram26_left := by decide +kernel

private def box21932_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram26_run0 0 0 1 2 (70848703931598) true).map Grid.toRows)
private def box21932_12_gram26_right : Option (Grid 12) := box21932_12_gram26_rightRows.map Grid.ofRows
private theorem box21932_12_gram26_right_eq : splitChild? row21932Orientation.signs box21932_12_gram26_run0 0 0 1 2 (70848703931598) true = box21932_12_gram26_right := by decide +kernel

private def box21932_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram26_left.bind (run row21932Orientation.signs 2 0x52105021))).map Grid.toRows)
private def box21932_12_gram27_run0 : Option (Grid 12) := box21932_12_gram27_run0Rows.map Grid.ofRows
private theorem box21932_12_gram27_run0_eq : (box21932_12_gram26_left.bind (run row21932Orientation.signs 2 0x52105021)) = box21932_12_gram27_run0 := by decide +kernel

private theorem box21932_12_gram27_run : box21932_12_gram26_left.bind (run row21932Orientation.signs 2 0x52105021) = box21932_12_gram27_run0 :=
  box21932_12_gram27_run0_eq

def box21932_12_gram27 : Tree 12 := .close 2 0x52105021
private theorem box21932_12_gram27_checked : box21932_12_gram27.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram27_run (by decide +kernel)

private def box21932_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram26_right.bind (run row21932Orientation.signs 3 0x617250213210))).map Grid.toRows)
private def box21932_12_gram28_run0 : Option (Grid 12) := box21932_12_gram28_run0Rows.map Grid.ofRows
private theorem box21932_12_gram28_run0_eq : (box21932_12_gram26_right.bind (run row21932Orientation.signs 3 0x617250213210)) = box21932_12_gram28_run0 := by decide +kernel

private theorem box21932_12_gram28_run : box21932_12_gram26_right.bind (run row21932Orientation.signs 3 0x617250213210) = box21932_12_gram28_run0 :=
  box21932_12_gram28_run0_eq

private def box21932_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram28_run0 0 0 2 4 (-76533557649456) false).map Grid.toRows)
private def box21932_12_gram28_left : Option (Grid 12) := box21932_12_gram28_leftRows.map Grid.ofRows
private theorem box21932_12_gram28_left_eq : splitChild? row21932Orientation.signs box21932_12_gram28_run0 0 0 2 4 (-76533557649456) false = box21932_12_gram28_left := by decide +kernel

private def box21932_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram28_run0 0 0 2 4 (-76533557649456) true).map Grid.toRows)
private def box21932_12_gram28_right : Option (Grid 12) := box21932_12_gram28_rightRows.map Grid.ofRows
private theorem box21932_12_gram28_right_eq : splitChild? row21932Orientation.signs box21932_12_gram28_run0 0 0 2 4 (-76533557649456) true = box21932_12_gram28_right := by decide +kernel

private def box21932_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram28_left.bind (run row21932Orientation.signs 5 0x94606072704240515421))).map Grid.toRows)
private def box21932_12_gram29_run0 : Option (Grid 12) := box21932_12_gram29_run0Rows.map Grid.ofRows
private theorem box21932_12_gram29_run0_eq : (box21932_12_gram28_left.bind (run row21932Orientation.signs 5 0x94606072704240515421)) = box21932_12_gram29_run0 := by decide +kernel

private theorem box21932_12_gram29_run : box21932_12_gram28_left.bind (run row21932Orientation.signs 5 0x94606072704240515421) = box21932_12_gram29_run0 :=
  box21932_12_gram29_run0_eq

private def box21932_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram29_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21932_12_gram29_left : Option (Grid 12) := box21932_12_gram29_leftRows.map Grid.ofRows
private theorem box21932_12_gram29_left_eq : splitChild? row21932Orientation.signs box21932_12_gram29_run0 0 0 1 2 (78468453228342) false = box21932_12_gram29_left := by decide +kernel

private def box21932_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram29_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21932_12_gram29_right : Option (Grid 12) := box21932_12_gram29_rightRows.map Grid.ofRows
private theorem box21932_12_gram29_right_eq : splitChild? row21932Orientation.signs box21932_12_gram29_run0 0 0 1 2 (78468453228342) true = box21932_12_gram29_right := by decide +kernel

private def box21932_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram29_left.bind (run row21932Orientation.signs 32 0xa086803286718271a587a784a27484939871b695a7849543976285328432813282719460924095109243914390437532654194609043867273427142614282714051542173215321432150213210))).map Grid.toRows)
private def box21932_12_gram30_run0 : Option (Grid 12) := box21932_12_gram30_run0Rows.map Grid.ofRows
private theorem box21932_12_gram30_run0_eq : (box21932_12_gram29_left.bind (run row21932Orientation.signs 32 0xa086803286718271a587a784a27484939871b695a7849543976285328432813282719460924095109243914390437532654194609043867273427142614282714051542173215321432150213210)) = box21932_12_gram30_run0 := by decide +kernel

private def box21932_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram30_run0.bind (run row21932Orientation.signs 7 0xa086803286718271a587a784a274))).map Grid.toRows)
private def box21932_12_gram30_run32 : Option (Grid 12) := box21932_12_gram30_run32Rows.map Grid.ofRows
private theorem box21932_12_gram30_run32_eq : (box21932_12_gram30_run0.bind (run row21932Orientation.signs 7 0xa086803286718271a587a784a274)) = box21932_12_gram30_run32 := by decide +kernel

private theorem box21932_12_gram30_run : box21932_12_gram29_left.bind (run row21932Orientation.signs 39 0xa086803286718271a587a784a27484939871b695a7849543976285328432813282719460924095109243914390437532654194609043867273427142614282714051542173215321432150213210) = box21932_12_gram30_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0xa086803286718271a587a784a27484939871b695a7849543976285328432813282719460924095109243914390437532654194609043867273427142614282714051542173215321432150213210 box21932_12_gram30_run0_eq (box21932_12_gram30_run32_eq)

private def box21932_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram30_run32 0 0 2 4 (-81528097265956) false).map Grid.toRows)
private def box21932_12_gram30_left : Option (Grid 12) := box21932_12_gram30_leftRows.map Grid.ofRows
private theorem box21932_12_gram30_left_eq : splitChild? row21932Orientation.signs box21932_12_gram30_run32 0 0 2 4 (-81528097265956) false = box21932_12_gram30_left := by decide +kernel

private def box21932_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram30_run32 0 0 2 4 (-81528097265956) true).map Grid.toRows)
private def box21932_12_gram30_right : Option (Grid 12) := box21932_12_gram30_rightRows.map Grid.ofRows
private theorem box21932_12_gram30_right_eq : splitChild? row21932Orientation.signs box21932_12_gram30_run32 0 0 2 4 (-81528097265956) true = box21932_12_gram30_right := by decide +kernel

private def box21932_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram30_left.bind (run row21932Orientation.signs 32 0xb0a4b054a043a3828271b4a0b490a240a0b9b06590436572a0427532813282716541b690a9609460b065a674a2747164a054a743b0439043657260727642654273426142a0427042542143214021))).map Grid.toRows)
private def box21932_12_gram31_run0 : Option (Grid 12) := box21932_12_gram31_run0Rows.map Grid.ofRows
private theorem box21932_12_gram31_run0_eq : (box21932_12_gram30_left.bind (run row21932Orientation.signs 32 0xb0a4b054a043a3828271b4a0b490a240a0b9b06590436572a0427532813282716541b690a9609460b065a674a2747164a054a743b0439043657260727642654273426142a0427042542143214021)) = box21932_12_gram31_run0 := by decide +kernel

private def box21932_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram31_run0.bind (run row21932Orientation.signs 7 0xb0a4b054a043a3828271b4a0b490))).map Grid.toRows)
private def box21932_12_gram31_run32 : Option (Grid 12) := box21932_12_gram31_run32Rows.map Grid.ofRows
private theorem box21932_12_gram31_run32_eq : (box21932_12_gram31_run0.bind (run row21932Orientation.signs 7 0xb0a4b054a043a3828271b4a0b490)) = box21932_12_gram31_run32 := by decide +kernel

private theorem box21932_12_gram31_run : box21932_12_gram30_left.bind (run row21932Orientation.signs 39 0xb0a4b054a043a3828271b4a0b490a240a0b9b06590436572a0427532813282716541b690a9609460b065a674a2747164a054a743b0439043657260727642654273426142a0427042542143214021) = box21932_12_gram31_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0xb0a4b054a043a3828271b4a0b490a240a0b9b06590436572a0427532813282716541b690a9609460b065a674a2747164a054a743b0439043657260727642654273426142a0427042542143214021 box21932_12_gram31_run0_eq (box21932_12_gram31_run32_eq)

def box21932_12_gram31 : Tree 12 := .close 39 0xb0a4b054a043a3828271b4a0b490a240a0b9b06590436572a0427532813282716541b690a9609460b065a674a2747164a054a743b0439043657260727642654273426142a0427042542143214021
private theorem box21932_12_gram31_checked : box21932_12_gram31.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram31_run (by decide +kernel)

private def box21932_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram30_right.bind (run row21932Orientation.signs 32 0xb86585b4b8a48432b4a0b690b49084baa0b9a0868675b865b0658532867182716541b690b490a9609460b065b043904360727642654271426142a0427042542143214021))).map Grid.toRows)
private def box21932_12_gram32_run0 : Option (Grid 12) := box21932_12_gram32_run0Rows.map Grid.ofRows
private theorem box21932_12_gram32_run0_eq : (box21932_12_gram30_right.bind (run row21932Orientation.signs 32 0xb86585b4b8a48432b4a0b690b49084baa0b9a0868675b865b0658532867182716541b690b490a9609460b065b043904360727642654271426142a0427042542143214021)) = box21932_12_gram32_run0 := by decide +kernel

private def box21932_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram32_run0.bind (run row21932Orientation.signs 2 0xb86585b4))).map Grid.toRows)
private def box21932_12_gram32_run32 : Option (Grid 12) := box21932_12_gram32_run32Rows.map Grid.ofRows
private theorem box21932_12_gram32_run32_eq : (box21932_12_gram32_run0.bind (run row21932Orientation.signs 2 0xb86585b4)) = box21932_12_gram32_run32 := by decide +kernel

private theorem box21932_12_gram32_run : box21932_12_gram30_right.bind (run row21932Orientation.signs 34 0xb86585b4b8a48432b4a0b690b49084baa0b9a0868675b865b0658532867182716541b690b490a9609460b065b043904360727642654271426142a0427042542143214021) = box21932_12_gram32_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0xb86585b4b8a48432b4a0b690b49084baa0b9a0868675b865b0658532867182716541b690b490a9609460b065b043904360727642654271426142a0427042542143214021 box21932_12_gram32_run0_eq (box21932_12_gram32_run32_eq)

def box21932_12_gram32 : Tree 12 := .close 34 0xb86585b4b8a48432b4a0b690b49084baa0b9a0868675b865b0658532867182716541b690b490a9609460b065b043904360727642654271426142a0427042542143214021
private theorem box21932_12_gram32_checked : box21932_12_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram32_run (by decide +kernel)

def box21932_12_gram30 : Tree 12 := .split 39 0xa086803286718271a587a784a27484939871b695a7849543976285328432813282719460924095109243914390437532654194609043867273427142614282714051542173215321432150213210 2 4 (-81528097265956) box21932_12_gram31 box21932_12_gram32
private theorem box21932_12_gram30_checked : box21932_12_gram30.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram30_run box21932_12_gram30_left_eq box21932_12_gram30_right_eq box21932_12_gram31_checked box21932_12_gram32_checked

private def box21932_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram29_right.bind (run row21932Orientation.signs 31 0xa086a2748672853281328032987182719143976275328132827194609240a587a74392439043734271428532753281328271732153214321502140213210))).map Grid.toRows)
private def box21932_12_gram33_run0 : Option (Grid 12) := box21932_12_gram33_run0Rows.map Grid.ofRows
private theorem box21932_12_gram33_run0_eq : (box21932_12_gram29_right.bind (run row21932Orientation.signs 31 0xa086a2748672853281328032987182719143976275328132827194609240a587a74392439043734271428532753281328271732153214321502140213210)) = box21932_12_gram33_run0 := by decide +kernel

private theorem box21932_12_gram33_run : box21932_12_gram29_right.bind (run row21932Orientation.signs 31 0xa086a2748672853281328032987182719143976275328132827194609240a587a74392439043734271428532753281328271732153214321502140213210) = box21932_12_gram33_run0 :=
  box21932_12_gram33_run0_eq

private def box21932_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram33_run0 0 0 2 4 (-81528097265956) false).map Grid.toRows)
private def box21932_12_gram33_left : Option (Grid 12) := box21932_12_gram33_leftRows.map Grid.ofRows
private theorem box21932_12_gram33_left_eq : splitChild? row21932Orientation.signs box21932_12_gram33_run0 0 0 2 4 (-81528097265956) false = box21932_12_gram33_left := by decide +kernel

private def box21932_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram33_run0 0 0 2 4 (-81528097265956) true).map Grid.toRows)
private def box21932_12_gram33_right : Option (Grid 12) := box21932_12_gram33_rightRows.map Grid.ofRows
private theorem box21932_12_gram33_right_eq : splitChild? row21932Orientation.signs box21932_12_gram33_run0 0 0 2 4 (-81528097265956) true = box21932_12_gram33_right := by decide +kernel

private def box21932_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram33_left.bind (run row21932Orientation.signs 32 0xa9b5a532a251a96095baa5b9a9b5a974a754a154a05497629460924095baa5b9a587a9b5954392439043a342a142a042853275328271a9609460a587a086a674a274a743904386726072764273427142a0427042542143214021))).map Grid.toRows)
private def box21932_12_gram34_run0 : Option (Grid 12) := box21932_12_gram34_run0Rows.map Grid.ofRows
private theorem box21932_12_gram34_run0_eq : (box21932_12_gram33_left.bind (run row21932Orientation.signs 32 0xa9b5a532a251a96095baa5b9a9b5a974a754a154a05497629460924095baa5b9a587a9b5954392439043a342a142a042853275328271a9609460a587a086a674a274a743904386726072764273427142a0427042542143214021)) = box21932_12_gram34_run0 := by decide +kernel

private def box21932_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram34_run0.bind (run row21932Orientation.signs 13 0xa9b5a532a251a96095baa5b9a9b5a974a754a154a05497629460))).map Grid.toRows)
private def box21932_12_gram34_run32 : Option (Grid 12) := box21932_12_gram34_run32Rows.map Grid.ofRows
private theorem box21932_12_gram34_run32_eq : (box21932_12_gram34_run0.bind (run row21932Orientation.signs 13 0xa9b5a532a251a96095baa5b9a9b5a974a754a154a05497629460)) = box21932_12_gram34_run32 := by decide +kernel

private theorem box21932_12_gram34_run : box21932_12_gram33_left.bind (run row21932Orientation.signs 45 0xa9b5a532a251a96095baa5b9a9b5a974a754a154a05497629460924095baa5b9a587a9b5954392439043a342a142a042853275328271a9609460a587a086a674a274a743904386726072764273427142a0427042542143214021) = box21932_12_gram34_run32 :=
  run_from_eq row21932Orientation.signs 32 13 0xa9b5a532a251a96095baa5b9a9b5a974a754a154a05497629460924095baa5b9a587a9b5954392439043a342a142a042853275328271a9609460a587a086a674a274a743904386726072764273427142a0427042542143214021 box21932_12_gram34_run0_eq (box21932_12_gram34_run32_eq)

def box21932_12_gram34 : Tree 12 := .close 45 0xa9b5a532a251a96095baa5b9a9b5a974a754a154a05497629460924095baa5b9a587a9b5954392439043a342a142a042853275328271a9609460a587a086a674a274a743904386726072764273427142a0427042542143214021
private theorem box21932_12_gram34_checked : box21932_12_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram34_run (by decide +kernel)

private def box21932_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram33_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a9b5a974a7549543976294609240a5b9a587a9b5a78484939543924390438532753284328271a9609460a587a784a054849390436072764273427142a04270428432542143214021))).map Grid.toRows)
private def box21932_12_gram35_run0 : Option (Grid 12) := box21932_12_gram35_run0Rows.map Grid.ofRows
private theorem box21932_12_gram35_run0_eq : (box21932_12_gram33_right.bind (run row21932Orientation.signs 32 0xa096a9b5a05495baa5b9a9b5a974a7549543976294609240a5b9a587a9b5a78484939543924390438532753284328271a9609460a587a784a054849390436072764273427142a04270428432542143214021)) = box21932_12_gram35_run0 := by decide +kernel

private def box21932_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram35_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a05495baa5b9a9b5a974a7549543))).map Grid.toRows)
private def box21932_12_gram35_run32 : Option (Grid 12) := box21932_12_gram35_run32Rows.map Grid.ofRows
private theorem box21932_12_gram35_run32_eq : (box21932_12_gram35_run0.bind (run row21932Orientation.signs 9 0xa096a9b5a05495baa5b9a9b5a974a7549543)) = box21932_12_gram35_run32 := by decide +kernel

private theorem box21932_12_gram35_run : box21932_12_gram33_right.bind (run row21932Orientation.signs 41 0xa096a9b5a05495baa5b9a9b5a974a7549543976294609240a5b9a587a9b5a78484939543924390438532753284328271a9609460a587a784a054849390436072764273427142a04270428432542143214021) = box21932_12_gram35_run32 :=
  run_from_eq row21932Orientation.signs 32 9 0xa096a9b5a05495baa5b9a9b5a974a7549543976294609240a5b9a587a9b5a78484939543924390438532753284328271a9609460a587a784a054849390436072764273427142a04270428432542143214021 box21932_12_gram35_run0_eq (box21932_12_gram35_run32_eq)

def box21932_12_gram35 : Tree 12 := .close 41 0xa096a9b5a05495baa5b9a9b5a974a7549543976294609240a5b9a587a9b5a78484939543924390438532753284328271a9609460a587a784a054849390436072764273427142a04270428432542143214021
private theorem box21932_12_gram35_checked : box21932_12_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram35_run (by decide +kernel)

def box21932_12_gram33 : Tree 12 := .split 31 0xa086a2748672853281328032987182719143976275328132827194609240a587a74392439043734271428532753281328271732153214321502140213210 2 4 (-81528097265956) box21932_12_gram34 box21932_12_gram35
private theorem box21932_12_gram33_checked : box21932_12_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram33_run box21932_12_gram33_left_eq box21932_12_gram33_right_eq box21932_12_gram34_checked box21932_12_gram35_checked

def box21932_12_gram29 : Tree 12 := .split 5 0x94606072704240515421 1 2 (78468453228342) box21932_12_gram30 box21932_12_gram33
private theorem box21932_12_gram29_checked : box21932_12_gram29.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box21932_12_gram29_run box21932_12_gram29_left_eq box21932_12_gram29_right_eq box21932_12_gram30_checked box21932_12_gram33_checked

private def box21932_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram28_right.bind (run row21932Orientation.signs 17 0x9460904394609043946090439460a2647164a0646072764261427042405154214321))).map Grid.toRows)
private def box21932_12_gram36_run0 : Option (Grid 12) := box21932_12_gram36_run0Rows.map Grid.ofRows
private theorem box21932_12_gram36_run0_eq : (box21932_12_gram28_right.bind (run row21932Orientation.signs 17 0x9460904394609043946090439460a2647164a0646072764261427042405154214321)) = box21932_12_gram36_run0 := by decide +kernel

private theorem box21932_12_gram36_run : box21932_12_gram28_right.bind (run row21932Orientation.signs 17 0x9460904394609043946090439460a2647164a0646072764261427042405154214321) = box21932_12_gram36_run0 :=
  box21932_12_gram36_run0_eq

private def box21932_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram36_run0 0 0 1 2 (78468453228342) false).map Grid.toRows)
private def box21932_12_gram36_left : Option (Grid 12) := box21932_12_gram36_leftRows.map Grid.ofRows
private theorem box21932_12_gram36_left_eq : splitChild? row21932Orientation.signs box21932_12_gram36_run0 0 0 1 2 (78468453228342) false = box21932_12_gram36_left := by decide +kernel

private def box21932_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram36_run0 0 0 1 2 (78468453228342) true).map Grid.toRows)
private def box21932_12_gram36_right : Option (Grid 12) := box21932_12_gram36_rightRows.map Grid.ofRows
private theorem box21932_12_gram36_right_eq : splitChild? row21932Orientation.signs box21932_12_gram36_run0 0 0 1 2 (78468453228342) true = box21932_12_gram36_right := by decide +kernel

private def box21932_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram36_left.bind (run row21932Orientation.signs 32 0xb8a686b5b685b865b8a48493843298718271b4a0b690b490a640a0b9a0868675b065914390439762853281328271b6909460a9409240a0868675b06590438532753281328032827165419460b69571649543b043904360726542614270424051542173215321432150213210))).map Grid.toRows)
private def box21932_12_gram37_run0 : Option (Grid 12) := box21932_12_gram37_run0Rows.map Grid.ofRows
private theorem box21932_12_gram37_run0_eq : (box21932_12_gram36_left.bind (run row21932Orientation.signs 32 0xb8a686b5b685b865b8a48493843298718271b4a0b690b490a640a0b9a0868675b065914390439762853281328271b6909460a9409240a0868675b06590438532753281328032827165419460b69571649543b043904360726542614270424051542173215321432150213210)) = box21932_12_gram37_run0 := by decide +kernel

private def box21932_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram37_run0.bind (run row21932Orientation.signs 22 0xb8a686b5b685b865b8a48493843298718271b4a0b690b490a640a0b9a0868675b06591439043976285328132))).map Grid.toRows)
private def box21932_12_gram37_run32 : Option (Grid 12) := box21932_12_gram37_run32Rows.map Grid.ofRows
private theorem box21932_12_gram37_run32_eq : (box21932_12_gram37_run0.bind (run row21932Orientation.signs 22 0xb8a686b5b685b865b8a48493843298718271b4a0b690b490a640a0b9a0868675b06591439043976285328132)) = box21932_12_gram37_run32 := by decide +kernel

private theorem box21932_12_gram37_run : box21932_12_gram36_left.bind (run row21932Orientation.signs 54 0xb8a686b5b685b865b8a48493843298718271b4a0b690b490a640a0b9a0868675b065914390439762853281328271b6909460a9409240a0868675b06590438532753281328032827165419460b69571649543b043904360726542614270424051542173215321432150213210) = box21932_12_gram37_run32 :=
  run_from_eq row21932Orientation.signs 32 22 0xb8a686b5b685b865b8a48493843298718271b4a0b690b490a640a0b9a0868675b065914390439762853281328271b6909460a9409240a0868675b06590438532753281328032827165419460b69571649543b043904360726542614270424051542173215321432150213210 box21932_12_gram37_run0_eq (box21932_12_gram37_run32_eq)

def box21932_12_gram37 : Tree 12 := .close 54 0xb8a686b5b685b865b8a48493843298718271b4a0b690b490a640a0b9a0868675b065914390439762853281328271b6909460a9409240a0868675b06590438532753281328032827165419460b69571649543b043904360726542614270424051542173215321432150213210
private theorem box21932_12_gram37_checked : box21932_12_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram37_run (by decide +kernel)

private def box21932_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram36_right.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460a940a086867592439043853275328132803286718271a54165419460a1647164904386726072a342734261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21932_12_gram38_run0 : Option (Grid 12) := box21932_12_gram38_run0Rows.map Grid.ofRows
private theorem box21932_12_gram38_run0_eq : (box21932_12_gram36_right.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460a940a086867592439043853275328132803286718271a54165419460a1647164904386726072a342734261427042813282714051542173215321432150213210)) = box21932_12_gram38_run0 := by decide +kernel

private def box21932_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram38_run0.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460))).map Grid.toRows)
private def box21932_12_gram38_run32 : Option (Grid 12) := box21932_12_gram38_run32Rows.map Grid.ofRows
private theorem box21932_12_gram38_run32_eq : (box21932_12_gram38_run0.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460)) = box21932_12_gram38_run32 := by decide +kernel

private def box21932_12_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram38_run32.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9))).map Grid.toRows)
private def box21932_12_gram38_run64 : Option (Grid 12) := box21932_12_gram38_run64Rows.map Grid.ofRows
private theorem box21932_12_gram38_run64_eq : (box21932_12_gram38_run32.bind (run row21932Orientation.signs 32 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9)) = box21932_12_gram38_run64 := by decide +kernel

private def box21932_12_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram38_run64.bind (run row21932Orientation.signs 3 0xa5b9a587a9b5))).map Grid.toRows)
private def box21932_12_gram38_run96 : Option (Grid 12) := box21932_12_gram38_run96Rows.map Grid.ofRows
private theorem box21932_12_gram38_run96_eq : (box21932_12_gram38_run64.bind (run row21932Orientation.signs 3 0xa5b9a587a9b5)) = box21932_12_gram38_run96 := by decide +kernel

private theorem box21932_12_gram38_run : box21932_12_gram36_right.bind (run row21932Orientation.signs 99 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460a940a086867592439043853275328132803286718271a54165419460a1647164904386726072a342734261427042813282714051542173215321432150213210) = box21932_12_gram38_run96 :=
  run_from_eq row21932Orientation.signs 32 67 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460a940a086867592439043853275328132803286718271a54165419460a1647164904386726072a342734261427042813282714051542173215321432150213210 box21932_12_gram38_run0_eq (run_from_eq row21932Orientation.signs 32 35 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460 box21932_12_gram38_run32_eq (run_from_eq row21932Orientation.signs 32 3 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9 box21932_12_gram38_run64_eq (box21932_12_gram38_run96_eq)))

private def box21932_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram38_run96 0 0 2 4 (-71539018032956) false).map Grid.toRows)
private def box21932_12_gram38_left : Option (Grid 12) := box21932_12_gram38_leftRows.map Grid.ofRows
private theorem box21932_12_gram38_left_eq : splitChild? row21932Orientation.signs box21932_12_gram38_run96 0 0 2 4 (-71539018032956) false = box21932_12_gram38_left := by decide +kernel

private def box21932_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_12_gram38_run96 0 0 2 4 (-71539018032956) true).map Grid.toRows)
private def box21932_12_gram38_right : Option (Grid 12) := box21932_12_gram38_rightRows.map Grid.ofRows
private theorem box21932_12_gram38_right_eq : splitChild? row21932Orientation.signs box21932_12_gram38_run96 0 0 2 4 (-71539018032956) true = box21932_12_gram38_right := by decide +kernel

private def box21932_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram38_left.bind (run row21932Orientation.signs 32 0x95baa5b9a58785a6a9b5867585a4849398739543976285327532843282716541a9609460a640924095baa5b9a587a086a9b58675a0549543924390436072764265427342714261427042a732542143214021a960a240))).map Grid.toRows)
private def box21932_12_gram39_run0 : Option (Grid 12) := box21932_12_gram39_run0Rows.map Grid.ofRows
private theorem box21932_12_gram39_run0_eq : (box21932_12_gram38_left.bind (run row21932Orientation.signs 32 0x95baa5b9a58785a6a9b5867585a4849398739543976285327532843282716541a9609460a640924095baa5b9a587a086a9b58675a0549543924390436072764265427342714261427042a732542143214021a960a240)) = box21932_12_gram39_run0 := by decide +kernel

private def box21932_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram39_run0.bind (run row21932Orientation.signs 11 0x95baa5b9a58785a6a9b5867585a48493987395439762))).map Grid.toRows)
private def box21932_12_gram39_run32 : Option (Grid 12) := box21932_12_gram39_run32Rows.map Grid.ofRows
private theorem box21932_12_gram39_run32_eq : (box21932_12_gram39_run0.bind (run row21932Orientation.signs 11 0x95baa5b9a58785a6a9b5867585a48493987395439762)) = box21932_12_gram39_run32 := by decide +kernel

private theorem box21932_12_gram39_run : box21932_12_gram38_left.bind (run row21932Orientation.signs 43 0x95baa5b9a58785a6a9b5867585a4849398739543976285327532843282716541a9609460a640924095baa5b9a587a086a9b58675a0549543924390436072764265427342714261427042a732542143214021a960a240) = box21932_12_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0x95baa5b9a58785a6a9b5867585a4849398739543976285327532843282716541a9609460a640924095baa5b9a587a086a9b58675a0549543924390436072764265427342714261427042a732542143214021a960a240 box21932_12_gram39_run0_eq (box21932_12_gram39_run32_eq)

def box21932_12_gram39 : Tree 12 := .close 43 0x95baa5b9a58785a6a9b5867585a4849398739543976285327532843282716541a9609460a640924095baa5b9a587a086a9b58675a0549543924390436072764265427342714261427042a732542143214021a960a240
private theorem box21932_12_gram39_checked : box21932_12_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_12_gram39_run (by decide +kernel)

private def box21932_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_12_gram38_right.bind (run row21932Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21932_12_gram40_run0 : Option (Grid 12) := box21932_12_gram40_run0Rows.map Grid.ofRows
private theorem box21932_12_gram40_run0_eq : (box21932_12_gram38_right.bind (run row21932Orientation.signs 3 0x764242767642)) = box21932_12_gram40_run0 := by decide +kernel

private theorem box21932_12_gram40_run : box21932_12_gram38_right.bind (run row21932Orientation.signs 3 0x764242767642) = box21932_12_gram40_run0 :=
  box21932_12_gram40_run0_eq

def box21932_12_gram40 : Tree 12 := .close 3 0x764242767642
private theorem box21932_12_gram40_checked : box21932_12_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_12_gram40_run (by decide +kernel)

def box21932_12_gram38 : Tree 12 := .split 99 0xa5b9a587a9b5a354a05485328271a960a5b9a587a086a9b5a0548532813286718271a960a5b9a587a9b5a784a05484328132a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a9b5a054a960a5b9a587a0868675a784a05484938532987186718271a960a940a5b9a0549762843281328271a9409240a5b9954391439460a940a086867592439043853275328132803286718271a54165419460a1647164904386726072a342734261427042813282714051542173215321432150213210 2 4 (-71539018032956) box21932_12_gram39 box21932_12_gram40
private theorem box21932_12_gram38_checked : box21932_12_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram38_run box21932_12_gram38_left_eq box21932_12_gram38_right_eq box21932_12_gram39_checked box21932_12_gram40_checked

def box21932_12_gram36 : Tree 12 := .split 17 0x9460904394609043946090439460a2647164a0646072764261427042405154214321 1 2 (78468453228342) box21932_12_gram37 box21932_12_gram38
private theorem box21932_12_gram36_checked : box21932_12_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram36_run box21932_12_gram36_left_eq box21932_12_gram36_right_eq box21932_12_gram37_checked box21932_12_gram38_checked

def box21932_12_gram28 : Tree 12 := .split 3 0x617250213210 2 4 (-76533557649456) box21932_12_gram29 box21932_12_gram36
private theorem box21932_12_gram28_checked : box21932_12_gram28.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram28_run box21932_12_gram28_left_eq box21932_12_gram28_right_eq box21932_12_gram29_checked box21932_12_gram36_checked

def box21932_12_gram26 : Tree 12 := .split 3 0x764254314321 1 2 (70848703931598) box21932_12_gram27 box21932_12_gram28
theorem box21932_12_gram26_checked : box21932_12_gram26.checkToFrom row21932Orientation.signs (fun _ => false) box21932_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box21932_12_gram26_run box21932_12_gram26_left_eq box21932_12_gram26_right_eq box21932_12_gram27_checked box21932_12_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

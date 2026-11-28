module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box13.Bounds

/-! # Gram checks for row 21932 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram16_right.bind (run row21932Orientation.signs 3 0x764254314321))).map Grid.toRows)
private def box21932_13_gram32_run0 : Option (Grid 12) := box21932_13_gram32_run0Rows.map Grid.ofRows
private theorem box21932_13_gram32_run0_eq : (box21932_13_gram16_right.bind (run row21932Orientation.signs 3 0x764254314321)) = box21932_13_gram32_run0 := by decide +kernel

private theorem box21932_13_gram32_run : box21932_13_gram16_right.bind (run row21932Orientation.signs 3 0x764254314321) = box21932_13_gram32_run0 :=
  box21932_13_gram32_run0_eq

private def box21932_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram32_run0 0 0 1 2 (71708405539838) false).map Grid.toRows)
private def box21932_13_gram32_left : Option (Grid 12) := box21932_13_gram32_leftRows.map Grid.ofRows
private theorem box21932_13_gram32_left_eq : splitChild? row21932Orientation.signs box21932_13_gram32_run0 0 0 1 2 (71708405539838) false = box21932_13_gram32_left := by decide +kernel

private def box21932_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram32_run0 0 0 1 2 (71708405539838) true).map Grid.toRows)
private def box21932_13_gram32_right : Option (Grid 12) := box21932_13_gram32_rightRows.map Grid.ofRows
private theorem box21932_13_gram32_right_eq : splitChild? row21932Orientation.signs box21932_13_gram32_run0 0 0 1 2 (71708405539838) true = box21932_13_gram32_right := by decide +kernel

private def box21932_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram32_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_13_gram33_run0 : Option (Grid 12) := box21932_13_gram33_run0Rows.map Grid.ofRows
private theorem box21932_13_gram33_run0_eq : (box21932_13_gram32_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_13_gram33_run0 := by decide +kernel

private theorem box21932_13_gram33_run : box21932_13_gram32_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_13_gram33_run0 :=
  box21932_13_gram33_run0_eq

def box21932_13_gram33 : Tree 12 := .close 2 0x10323251
private theorem box21932_13_gram33_checked : box21932_13_gram33.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram33_run (by decide +kernel)

private def box21932_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram32_right.bind (run row21932Orientation.signs 1 0x6172))).map Grid.toRows)
private def box21932_13_gram34_run0 : Option (Grid 12) := box21932_13_gram34_run0Rows.map Grid.ofRows
private theorem box21932_13_gram34_run0_eq : (box21932_13_gram32_right.bind (run row21932Orientation.signs 1 0x6172)) = box21932_13_gram34_run0 := by decide +kernel

private theorem box21932_13_gram34_run : box21932_13_gram32_right.bind (run row21932Orientation.signs 1 0x6172) = box21932_13_gram34_run0 :=
  box21932_13_gram34_run0_eq

private def box21932_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram34_run0 0 0 2 4 (-76844296824412) false).map Grid.toRows)
private def box21932_13_gram34_left : Option (Grid 12) := box21932_13_gram34_leftRows.map Grid.ofRows
private theorem box21932_13_gram34_left_eq : splitChild? row21932Orientation.signs box21932_13_gram34_run0 0 0 2 4 (-76844296824412) false = box21932_13_gram34_left := by decide +kernel

private def box21932_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram34_run0 0 0 2 4 (-76844296824412) true).map Grid.toRows)
private def box21932_13_gram34_right : Option (Grid 12) := box21932_13_gram34_rightRows.map Grid.ofRows
private theorem box21932_13_gram34_right_eq : splitChild? row21932Orientation.signs box21932_13_gram34_run0 0 0 2 4 (-76844296824412) true = box21932_13_gram34_right := by decide +kernel

private def box21932_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram34_left.bind (run row21932Orientation.signs 4 0x9460607270424021))).map Grid.toRows)
private def box21932_13_gram35_run0 : Option (Grid 12) := box21932_13_gram35_run0Rows.map Grid.ofRows
private theorem box21932_13_gram35_run0_eq : (box21932_13_gram34_left.bind (run row21932Orientation.signs 4 0x9460607270424021)) = box21932_13_gram35_run0 := by decide +kernel

private theorem box21932_13_gram35_run : box21932_13_gram34_left.bind (run row21932Orientation.signs 4 0x9460607270424021) = box21932_13_gram35_run0 :=
  box21932_13_gram35_run0_eq

private def box21932_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram35_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21932_13_gram35_left : Option (Grid 12) := box21932_13_gram35_leftRows.map Grid.ofRows
private theorem box21932_13_gram35_left_eq : splitChild? row21932Orientation.signs box21932_13_gram35_run0 0 0 1 2 (79316586079542) false = box21932_13_gram35_left := by decide +kernel

private def box21932_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram35_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21932_13_gram35_right : Option (Grid 12) := box21932_13_gram35_rightRows.map Grid.ofRows
private theorem box21932_13_gram35_right_eq : splitChild? row21932Orientation.signs box21932_13_gram35_run0 0 0 1 2 (79316586079542) true = box21932_13_gram35_right := by decide +kernel

private def box21932_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram35_left.bind (run row21932Orientation.signs 27 0xb695954394609510a0869143904375328132803286718271654194609043867273427142614282714051542173215321432150213210))).map Grid.toRows)
private def box21932_13_gram36_run0 : Option (Grid 12) := box21932_13_gram36_run0Rows.map Grid.ofRows
private theorem box21932_13_gram36_run0_eq : (box21932_13_gram35_left.bind (run row21932Orientation.signs 27 0xb695954394609510a0869143904375328132803286718271654194609043867273427142614282714051542173215321432150213210)) = box21932_13_gram36_run0 := by decide +kernel

private theorem box21932_13_gram36_run : box21932_13_gram35_left.bind (run row21932Orientation.signs 27 0xb695954394609510a0869143904375328132803286718271654194609043867273427142614282714051542173215321432150213210) = box21932_13_gram36_run0 :=
  box21932_13_gram36_run0_eq

private def box21932_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram36_run0 0 0 2 4 (-81760497296621) false).map Grid.toRows)
private def box21932_13_gram36_left : Option (Grid 12) := box21932_13_gram36_leftRows.map Grid.ofRows
private theorem box21932_13_gram36_left_eq : splitChild? row21932Orientation.signs box21932_13_gram36_run0 0 0 2 4 (-81760497296621) false = box21932_13_gram36_left := by decide +kernel

private def box21932_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram36_run0 0 0 2 4 (-81760497296621) true).map Grid.toRows)
private def box21932_13_gram36_right : Option (Grid 12) := box21932_13_gram36_rightRows.map Grid.ofRows
private theorem box21932_13_gram36_right_eq : splitChild? row21932Orientation.signs box21932_13_gram36_run0 0 0 2 4 (-81760497296621) true = box21932_13_gram36_right := by decide +kernel

private def box21932_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram36_left.bind (run row21932Orientation.signs 32 0x907697b5b785b86585b4b8a4b7a4b854954384328271b4a0b690b490a086b065849390436572a04285327532813280329871867182716541b6909460b065a674a274a743b04390436572607297627642654273427142614270425421432140219240))).map Grid.toRows)
private def box21932_13_gram37_run0 : Option (Grid 12) := box21932_13_gram37_run0Rows.map Grid.ofRows
private theorem box21932_13_gram37_run0_eq : (box21932_13_gram36_left.bind (run row21932Orientation.signs 32 0x907697b5b785b86585b4b8a4b7a4b854954384328271b4a0b690b490a086b065849390436572a04285327532813280329871867182716541b6909460b065a674a274a743b04390436572607297627642654273427142614270425421432140219240)) = box21932_13_gram37_run0 := by decide +kernel

private def box21932_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram37_run0.bind (run row21932Orientation.signs 17 0x907697b5b785b86585b4b8a4b7a4b854954384328271b4a0b690b490a086b0658493))).map Grid.toRows)
private def box21932_13_gram37_run32 : Option (Grid 12) := box21932_13_gram37_run32Rows.map Grid.ofRows
private theorem box21932_13_gram37_run32_eq : (box21932_13_gram37_run0.bind (run row21932Orientation.signs 17 0x907697b5b785b86585b4b8a4b7a4b854954384328271b4a0b690b490a086b0658493)) = box21932_13_gram37_run32 := by decide +kernel

private theorem box21932_13_gram37_run : box21932_13_gram36_left.bind (run row21932Orientation.signs 49 0x907697b5b785b86585b4b8a4b7a4b854954384328271b4a0b690b490a086b065849390436572a04285327532813280329871867182716541b6909460b065a674a274a743b04390436572607297627642654273427142614270425421432140219240) = box21932_13_gram37_run32 :=
  run_from_eq row21932Orientation.signs 32 17 0x907697b5b785b86585b4b8a4b7a4b854954384328271b4a0b690b490a086b065849390436572a04285327532813280329871867182716541b6909460b065a674a274a743b04390436572607297627642654273427142614270425421432140219240 box21932_13_gram37_run0_eq (box21932_13_gram37_run32_eq)

def box21932_13_gram37 : Tree 12 := .close 49 0x907697b5b785b86585b4b8a4b7a4b854954384328271b4a0b690b490a086b065849390436572a04285327532813280329871867182716541b6909460b065a674a274a743b04390436572607297627642654273427142614270425421432140219240
private theorem box21932_13_gram37_checked : box21932_13_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram37_run (by decide +kernel)

private def box21932_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram36_right.bind (run row21932Orientation.signs 32 0x85b6b8a686b5b685b8a4849385328432987186718271b4a0b690b4909460b065914390439762a0426541b6909460b065a274a7439243b043904360727642654273427142614270425421432140219240))).map Grid.toRows)
private def box21932_13_gram38_run0 : Option (Grid 12) := box21932_13_gram38_run0Rows.map Grid.ofRows
private theorem box21932_13_gram38_run0_eq : (box21932_13_gram36_right.bind (run row21932Orientation.signs 32 0x85b6b8a686b5b685b8a4849385328432987186718271b4a0b690b4909460b065914390439762a0426541b6909460b065a274a7439243b043904360727642654273427142614270425421432140219240)) = box21932_13_gram38_run0 := by decide +kernel

private def box21932_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram38_run0.bind (run row21932Orientation.signs 8 0x85b6b8a686b5b685b8a4849385328432))).map Grid.toRows)
private def box21932_13_gram38_run32 : Option (Grid 12) := box21932_13_gram38_run32Rows.map Grid.ofRows
private theorem box21932_13_gram38_run32_eq : (box21932_13_gram38_run0.bind (run row21932Orientation.signs 8 0x85b6b8a686b5b685b8a4849385328432)) = box21932_13_gram38_run32 := by decide +kernel

private theorem box21932_13_gram38_run : box21932_13_gram36_right.bind (run row21932Orientation.signs 40 0x85b6b8a686b5b685b8a4849385328432987186718271b4a0b690b4909460b065914390439762a0426541b6909460b065a274a7439243b043904360727642654273427142614270425421432140219240) = box21932_13_gram38_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0x85b6b8a686b5b685b8a4849385328432987186718271b4a0b690b4909460b065914390439762a0426541b6909460b065a274a7439243b043904360727642654273427142614270425421432140219240 box21932_13_gram38_run0_eq (box21932_13_gram38_run32_eq)

def box21932_13_gram38 : Tree 12 := .close 40 0x85b6b8a686b5b685b8a4849385328432987186718271b4a0b690b4909460b065914390439762a0426541b6909460b065a274a7439243b043904360727642654273427142614270425421432140219240
private theorem box21932_13_gram38_checked : box21932_13_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram38_run (by decide +kernel)

def box21932_13_gram36 : Tree 12 := .split 27 0xb695954394609510a0869143904375328132803286718271654194609043867273427142614282714051542173215321432150213210 2 4 (-81760497296621) box21932_13_gram37 box21932_13_gram38
private theorem box21932_13_gram36_checked : box21932_13_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram36_run box21932_13_gram36_left_eq box21932_13_gram36_right_eq box21932_13_gram37_checked box21932_13_gram38_checked

private def box21932_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram35_right.bind (run row21932Orientation.signs 28 0xa784a27484938532843281328032867182719860753281328032867182719460904386727142614281328271732153214321502140213210))).map Grid.toRows)
private def box21932_13_gram39_run0 : Option (Grid 12) := box21932_13_gram39_run0Rows.map Grid.ofRows
private theorem box21932_13_gram39_run0_eq : (box21932_13_gram35_right.bind (run row21932Orientation.signs 28 0xa784a27484938532843281328032867182719860753281328032867182719460904386727142614281328271732153214321502140213210)) = box21932_13_gram39_run0 := by decide +kernel

private theorem box21932_13_gram39_run : box21932_13_gram35_right.bind (run row21932Orientation.signs 28 0xa784a27484938532843281328032867182719860753281328032867182719460904386727142614281328271732153214321502140213210) = box21932_13_gram39_run0 :=
  box21932_13_gram39_run0_eq

private def box21932_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram39_run0 0 0 2 4 (-81760497296621) false).map Grid.toRows)
private def box21932_13_gram39_left : Option (Grid 12) := box21932_13_gram39_leftRows.map Grid.ofRows
private theorem box21932_13_gram39_left_eq : splitChild? row21932Orientation.signs box21932_13_gram39_run0 0 0 2 4 (-81760497296621) false = box21932_13_gram39_left := by decide +kernel

private def box21932_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram39_run0 0 0 2 4 (-81760497296621) true).map Grid.toRows)
private def box21932_13_gram39_right : Option (Grid 12) := box21932_13_gram39_rightRows.map Grid.ofRows
private theorem box21932_13_gram39_right_eq : splitChild? row21932Orientation.signs box21932_13_gram39_run0 0 0 2 4 (-81760497296621) true = box21932_13_gram39_right := by decide +kernel

private def box21932_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram39_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a25195baa5b9a587a9b5a754a154a96095baa5b9a587a9b5a754a05495439460a940a5b9a587a086a9b5a784849395439043a342a142a04285327532803286718271a9609460a587a0868675a674a274a7439043867260727642654273427142a0427042542143214021))).map Grid.toRows)
private def box21932_13_gram40_run0 : Option (Grid 12) := box21932_13_gram40_run0Rows.map Grid.ofRows
private theorem box21932_13_gram40_run0_eq : (box21932_13_gram39_left.bind (run row21932Orientation.signs 32 0xa096a9b5a054a532a25195baa5b9a587a9b5a754a154a96095baa5b9a587a9b5a754a05495439460a940a5b9a587a086a9b5a784849395439043a342a142a04285327532803286718271a9609460a587a0868675a674a274a7439043867260727642654273427142a0427042542143214021)) = box21932_13_gram40_run0 := by decide +kernel

private def box21932_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram40_run0.bind (run row21932Orientation.signs 25 0xa096a9b5a054a532a25195baa5b9a587a9b5a754a154a96095baa5b9a587a9b5a754a05495439460a940a5b9a587a086a9b5))).map Grid.toRows)
private def box21932_13_gram40_run32 : Option (Grid 12) := box21932_13_gram40_run32Rows.map Grid.ofRows
private theorem box21932_13_gram40_run32_eq : (box21932_13_gram40_run0.bind (run row21932Orientation.signs 25 0xa096a9b5a054a532a25195baa5b9a587a9b5a754a154a96095baa5b9a587a9b5a754a05495439460a940a5b9a587a086a9b5)) = box21932_13_gram40_run32 := by decide +kernel

private theorem box21932_13_gram40_run : box21932_13_gram39_left.bind (run row21932Orientation.signs 57 0xa096a9b5a054a532a25195baa5b9a587a9b5a754a154a96095baa5b9a587a9b5a754a05495439460a940a5b9a587a086a9b5a784849395439043a342a142a04285327532803286718271a9609460a587a0868675a674a274a7439043867260727642654273427142a0427042542143214021) = box21932_13_gram40_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0xa096a9b5a054a532a25195baa5b9a587a9b5a754a154a96095baa5b9a587a9b5a754a05495439460a940a5b9a587a086a9b5a784849395439043a342a142a04285327532803286718271a9609460a587a0868675a674a274a7439043867260727642654273427142a0427042542143214021 box21932_13_gram40_run0_eq (box21932_13_gram40_run32_eq)

def box21932_13_gram40 : Tree 12 := .close 57 0xa096a9b5a054a532a25195baa5b9a587a9b5a754a154a96095baa5b9a587a9b5a754a05495439460a940a5b9a587a086a9b5a784849395439043a342a142a04285327532803286718271a9609460a587a0868675a674a274a7439043867260727642654273427142a0427042542143214021
private theorem box21932_13_gram40_checked : box21932_13_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram40_run (by decide +kernel)

private def box21932_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram39_right.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695a78484939543924390436572a042853275328132803286718271a9609460a940a0868675a274b0439043607276426542734271426142a0427042542143214021))).map Grid.toRows)
private def box21932_13_gram41_run0 : Option (Grid 12) := box21932_13_gram41_run0Rows.map Grid.ofRows
private theorem box21932_13_gram41_run0_eq : (box21932_13_gram39_right.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695a78484939543924390436572a042853275328132803286718271a9609460a940a0868675a274b0439043607276426542734271426142a0427042542143214021)) = box21932_13_gram41_run0 := by decide +kernel

private def box21932_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram41_run0.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695))).map Grid.toRows)
private def box21932_13_gram41_run32 : Option (Grid 12) := box21932_13_gram41_run32Rows.map Grid.ofRows
private theorem box21932_13_gram41_run32_eq : (box21932_13_gram41_run0.bind (run row21932Orientation.signs 32 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695)) = box21932_13_gram41_run32 := by decide +kernel

private def box21932_13_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram41_run32.bind (run row21932Orientation.signs 7 0xb1a8a1b6b1a6b175b865b8a4b7a4))).map Grid.toRows)
private def box21932_13_gram41_run64 : Option (Grid 12) := box21932_13_gram41_run64Rows.map Grid.ofRows
private theorem box21932_13_gram41_run64_eq : (box21932_13_gram41_run32.bind (run row21932Orientation.signs 7 0xb1a8a1b6b1a6b175b865b8a4b7a4)) = box21932_13_gram41_run64 := by decide +kernel

private theorem box21932_13_gram41_run : box21932_13_gram39_right.bind (run row21932Orientation.signs 71 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695a78484939543924390436572a042853275328132803286718271a9609460a940a0868675a274b0439043607276426542734271426142a0427042542143214021) = box21932_13_gram41_run64 :=
  run_from_eq row21932Orientation.signs 32 39 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695a78484939543924390436572a042853275328132803286718271a9609460a940a0868675a274b0439043607276426542734271426142a0427042542143214021 box21932_13_gram41_run0_eq (run_from_eq row21932Orientation.signs 32 7 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695 box21932_13_gram41_run32_eq (box21932_13_gram41_run64_eq))

def box21932_13_gram41 : Tree 12 := .close 71 0xb1a8a1b6b1a6b175b865b8a4b7a4a154a142b6a0b4a0b690b490a640a5b9a0b9b0a9a9b5b065a974a274a754a0549762b6909240a5b9a587a9b5b0659543853282719460a940a5b9a587a086b695a78484939543924390436572a042853275328132803286718271a9609460a940a0868675a274b0439043607276426542734271426142a0427042542143214021
private theorem box21932_13_gram41_checked : box21932_13_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram41_run (by decide +kernel)

def box21932_13_gram39 : Tree 12 := .split 28 0xa784a27484938532843281328032867182719860753281328032867182719460904386727142614281328271732153214321502140213210 2 4 (-81760497296621) box21932_13_gram40 box21932_13_gram41
private theorem box21932_13_gram39_checked : box21932_13_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram39_run box21932_13_gram39_left_eq box21932_13_gram39_right_eq box21932_13_gram40_checked box21932_13_gram41_checked

def box21932_13_gram35 : Tree 12 := .split 4 0x9460607270424021 1 2 (79316586079542) box21932_13_gram36 box21932_13_gram39
private theorem box21932_13_gram35_checked : box21932_13_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram34_left = true :=
  Tree.checkToFrom_split_eq box21932_13_gram35_run box21932_13_gram35_left_eq box21932_13_gram35_right_eq box21932_13_gram36_checked box21932_13_gram39_checked

private def box21932_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram34_right.bind (run row21932Orientation.signs 10 0x94609043a0429460a26460727642704243214021))).map Grid.toRows)
private def box21932_13_gram42_run0 : Option (Grid 12) := box21932_13_gram42_run0Rows.map Grid.ofRows
private theorem box21932_13_gram42_run0_eq : (box21932_13_gram34_right.bind (run row21932Orientation.signs 10 0x94609043a0429460a26460727642704243214021)) = box21932_13_gram42_run0 := by decide +kernel

private theorem box21932_13_gram42_run : box21932_13_gram34_right.bind (run row21932Orientation.signs 10 0x94609043a0429460a26460727642704243214021) = box21932_13_gram42_run0 :=
  box21932_13_gram42_run0_eq

private def box21932_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram42_run0 0 0 1 2 (79316586079542) false).map Grid.toRows)
private def box21932_13_gram42_left : Option (Grid 12) := box21932_13_gram42_leftRows.map Grid.ofRows
private theorem box21932_13_gram42_left_eq : splitChild? row21932Orientation.signs box21932_13_gram42_run0 0 0 1 2 (79316586079542) false = box21932_13_gram42_left := by decide +kernel

private def box21932_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram42_run0 0 0 1 2 (79316586079542) true).map Grid.toRows)
private def box21932_13_gram42_right : Option (Grid 12) := box21932_13_gram42_rightRows.map Grid.ofRows
private theorem box21932_13_gram42_right_eq : splitChild? row21932Orientation.signs box21932_13_gram42_run0 0 0 1 2 (79316586079542) true = box21932_13_gram42_right := by decide +kernel

private def box21932_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram42_left.bind (run row21932Orientation.signs 32 0x85b6b8a686b5b8a4b6a0b4a0b690b49084baa0b9a0868675b865b0659043853284328271b690b4909460a940a086b065b69586759543904385327532813280328271654194607164b04390436072614270424051542173215321432150213210))).map Grid.toRows)
private def box21932_13_gram43_run0 : Option (Grid 12) := box21932_13_gram43_run0Rows.map Grid.ofRows
private theorem box21932_13_gram43_run0_eq : (box21932_13_gram42_left.bind (run row21932Orientation.signs 32 0x85b6b8a686b5b8a4b6a0b4a0b690b49084baa0b9a0868675b865b0659043853284328271b690b4909460a940a086b065b69586759543904385327532813280328271654194607164b04390436072614270424051542173215321432150213210)) = box21932_13_gram43_run0 := by decide +kernel

private def box21932_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram43_run0.bind (run row21932Orientation.signs 16 0x85b6b8a686b5b8a4b6a0b4a0b690b49084baa0b9a0868675b865b06590438532))).map Grid.toRows)
private def box21932_13_gram43_run32 : Option (Grid 12) := box21932_13_gram43_run32Rows.map Grid.ofRows
private theorem box21932_13_gram43_run32_eq : (box21932_13_gram43_run0.bind (run row21932Orientation.signs 16 0x85b6b8a686b5b8a4b6a0b4a0b690b49084baa0b9a0868675b865b06590438532)) = box21932_13_gram43_run32 := by decide +kernel

private theorem box21932_13_gram43_run : box21932_13_gram42_left.bind (run row21932Orientation.signs 48 0x85b6b8a686b5b8a4b6a0b4a0b690b49084baa0b9a0868675b865b0659043853284328271b690b4909460a940a086b065b69586759543904385327532813280328271654194607164b04390436072614270424051542173215321432150213210) = box21932_13_gram43_run32 :=
  run_from_eq row21932Orientation.signs 32 16 0x85b6b8a686b5b8a4b6a0b4a0b690b49084baa0b9a0868675b865b0659043853284328271b690b4909460a940a086b065b69586759543904385327532813280328271654194607164b04390436072614270424051542173215321432150213210 box21932_13_gram43_run0_eq (box21932_13_gram43_run32_eq)

def box21932_13_gram43 : Tree 12 := .close 48 0x85b6b8a686b5b8a4b6a0b4a0b690b49084baa0b9a0868675b865b0659043853284328271b690b4909460a940a086b065b69586759543904385327532813280328271654194607164b04390436072614270424051542173215321432150213210
private theorem box21932_13_gram43_checked : box21932_13_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram43_run (by decide +kernel)

private def box21932_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram42_right.bind (run row21932Orientation.signs 24 0x853281328032987191439762827194609240924390436072714270427532813282714051542173215321432150213210))).map Grid.toRows)
private def box21932_13_gram44_run0 : Option (Grid 12) := box21932_13_gram44_run0Rows.map Grid.ofRows
private theorem box21932_13_gram44_run0_eq : (box21932_13_gram42_right.bind (run row21932Orientation.signs 24 0x853281328032987191439762827194609240924390436072714270427532813282714051542173215321432150213210)) = box21932_13_gram44_run0 := by decide +kernel

private theorem box21932_13_gram44_run : box21932_13_gram42_right.bind (run row21932Orientation.signs 24 0x853281328032987191439762827194609240924390436072714270427532813282714051542173215321432150213210) = box21932_13_gram44_run0 :=
  box21932_13_gram44_run0_eq

private def box21932_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram44_run0 0 0 2 4 (-71928096352204) false).map Grid.toRows)
private def box21932_13_gram44_left : Option (Grid 12) := box21932_13_gram44_leftRows.map Grid.ofRows
private theorem box21932_13_gram44_left_eq : splitChild? row21932Orientation.signs box21932_13_gram44_run0 0 0 2 4 (-71928096352204) false = box21932_13_gram44_left := by decide +kernel

private def box21932_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_13_gram44_run0 0 0 2 4 (-71928096352204) true).map Grid.toRows)
private def box21932_13_gram44_right : Option (Grid 12) := box21932_13_gram44_rightRows.map Grid.ofRows
private theorem box21932_13_gram44_right_eq : splitChild? row21932Orientation.signs box21932_13_gram44_run0 0 0 2 4 (-71928096352204) true = box21932_13_gram44_right := by decide +kernel

private def box21932_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram44_left.bind (run row21932Orientation.signs 32 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a274849398739543924390436572976285327532843281329871827165419460a9409240a086b6958675a7848493954392439143b0439043657260727642654273427142614270428432542143214021))).map Grid.toRows)
private def box21932_13_gram45_run0 : Option (Grid 12) := box21932_13_gram45_run0Rows.map Grid.ofRows
private theorem box21932_13_gram45_run0_eq : (box21932_13_gram44_left.bind (run row21932Orientation.signs 32 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a274849398739543924390436572976285327532843281329871827165419460a9409240a086b6958675a7848493954392439143b0439043657260727642654273427142614270428432542143214021)) = box21932_13_gram45_run0 := by decide +kernel

private def box21932_13_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram45_run0.bind (run row21932Orientation.signs 32 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a2748493987395439243904365729762))).map Grid.toRows)
private def box21932_13_gram45_run32 : Option (Grid 12) := box21932_13_gram45_run32Rows.map Grid.ofRows
private theorem box21932_13_gram45_run32_eq : (box21932_13_gram45_run0.bind (run row21932Orientation.signs 32 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a2748493987395439243904365729762)) = box21932_13_gram45_run32 := by decide +kernel

private def box21932_13_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram45_run32.bind (run row21932Orientation.signs 10 0xb685867585b4b8a4b85484a2853284328271b4a0))).map Grid.toRows)
private def box21932_13_gram45_run64 : Option (Grid 12) := box21932_13_gram45_run64Rows.map Grid.ofRows
private theorem box21932_13_gram45_run64_eq : (box21932_13_gram45_run32.bind (run row21932Orientation.signs 10 0xb685867585b4b8a4b85484a2853284328271b4a0)) = box21932_13_gram45_run64 := by decide +kernel

private theorem box21932_13_gram45_run : box21932_13_gram44_left.bind (run row21932Orientation.signs 74 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a274849398739543924390436572976285327532843281329871827165419460a9409240a086b6958675a7848493954392439143b0439043657260727642654273427142614270428432542143214021) = box21932_13_gram45_run64 :=
  run_from_eq row21932Orientation.signs 32 42 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a274849398739543924390436572976285327532843281329871827165419460a9409240a086b6958675a7848493954392439143b0439043657260727642654273427142614270428432542143214021 box21932_13_gram45_run0_eq (run_from_eq row21932Orientation.signs 32 10 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a2748493987395439243904365729762 box21932_13_gram45_run32_eq (box21932_13_gram45_run64_eq))

def box21932_13_gram45 : Tree 12 := .close 74 0xb685867585b4b8a4b85484a2853284328271b4a0b690b490a240a0b9b0a9a086a9b58675b065a974a05497628532813286718271b69094609240a5b9a587b065a784a974a274849398739543924390436572976285327532843281329871827165419460a9409240a086b6958675a7848493954392439143b0439043657260727642654273427142614270428432542143214021
private theorem box21932_13_gram45_checked : box21932_13_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box21932_13_gram45_run (by decide +kernel)

private def box21932_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_13_gram44_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_13_gram46_run0 : Option (Grid 12) := box21932_13_gram46_run0Rows.map Grid.ofRows
private theorem box21932_13_gram46_run0_eq : (box21932_13_gram44_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_13_gram46_run0 := by decide +kernel

private theorem box21932_13_gram46_run : box21932_13_gram44_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_13_gram46_run0 :=
  box21932_13_gram46_run0_eq

def box21932_13_gram46 : Tree 12 := .close 1 0x7642
private theorem box21932_13_gram46_checked : box21932_13_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box21932_13_gram46_run (by decide +kernel)

def box21932_13_gram44 : Tree 12 := .split 24 0x853281328032987191439762827194609240924390436072714270427532813282714051542173215321432150213210 2 4 (-71928096352204) box21932_13_gram45 box21932_13_gram46
private theorem box21932_13_gram44_checked : box21932_13_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram44_run box21932_13_gram44_left_eq box21932_13_gram44_right_eq box21932_13_gram45_checked box21932_13_gram46_checked

def box21932_13_gram42 : Tree 12 := .split 10 0x94609043a0429460a26460727642704243214021 1 2 (79316586079542) box21932_13_gram43 box21932_13_gram44
private theorem box21932_13_gram42_checked : box21932_13_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram42_run box21932_13_gram42_left_eq box21932_13_gram42_right_eq box21932_13_gram43_checked box21932_13_gram44_checked

def box21932_13_gram34 : Tree 12 := .split 1 0x6172 2 4 (-76844296824412) box21932_13_gram35 box21932_13_gram42
private theorem box21932_13_gram34_checked : box21932_13_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram34_run box21932_13_gram34_left_eq box21932_13_gram34_right_eq box21932_13_gram35_checked box21932_13_gram42_checked

def box21932_13_gram32 : Tree 12 := .split 3 0x764254314321 1 2 (71708405539838) box21932_13_gram33 box21932_13_gram34
theorem box21932_13_gram32_checked : box21932_13_gram32.checkToFrom row21932Orientation.signs (fun _ => false) box21932_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_13_gram32_run box21932_13_gram32_left_eq box21932_13_gram32_right_eq box21932_13_gram33_checked box21932_13_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

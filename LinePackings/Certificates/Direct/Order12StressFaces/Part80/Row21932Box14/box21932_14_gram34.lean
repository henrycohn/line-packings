module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

/-! # Gram checks for row 21932 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram16_right.bind (run row21932Orientation.signs 3 0x764254324321))).map Grid.toRows)
private def box21932_14_gram34_run0 : Option (Grid 12) := box21932_14_gram34_run0Rows.map Grid.ofRows
private theorem box21932_14_gram34_run0_eq : (box21932_14_gram16_right.bind (run row21932Orientation.signs 3 0x764254324321)) = box21932_14_gram34_run0 := by decide +kernel

private theorem box21932_14_gram34_run : box21932_14_gram16_right.bind (run row21932Orientation.signs 3 0x764254324321) = box21932_14_gram34_run0 :=
  box21932_14_gram34_run0_eq

private def box21932_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram34_run0 0 0 1 2 (72571688768672) false).map Grid.toRows)
private def box21932_14_gram34_left : Option (Grid 12) := box21932_14_gram34_leftRows.map Grid.ofRows
private theorem box21932_14_gram34_left_eq : splitChild? row21932Orientation.signs box21932_14_gram34_run0 0 0 1 2 (72571688768672) false = box21932_14_gram34_left := by decide +kernel

private def box21932_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram34_run0 0 0 1 2 (72571688768672) true).map Grid.toRows)
private def box21932_14_gram34_right : Option (Grid 12) := box21932_14_gram34_rightRows.map Grid.ofRows
private theorem box21932_14_gram34_right_eq : splitChild? row21932Orientation.signs box21932_14_gram34_run0 0 0 1 2 (72571688768672) true = box21932_14_gram34_right := by decide +kernel

private def box21932_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram34_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_14_gram35_run0 : Option (Grid 12) := box21932_14_gram35_run0Rows.map Grid.ofRows
private theorem box21932_14_gram35_run0_eq : (box21932_14_gram34_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_14_gram35_run0 := by decide +kernel

private theorem box21932_14_gram35_run : box21932_14_gram34_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_14_gram35_run0 :=
  box21932_14_gram35_run0_eq

def box21932_14_gram35 : Tree 12 := .close 2 0x10323251
private theorem box21932_14_gram35_checked : box21932_14_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram35_run (by decide +kernel)

private def box21932_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram34_right.bind (run row21932Orientation.signs 3 0x617250213210))).map Grid.toRows)
private def box21932_14_gram36_run0 : Option (Grid 12) := box21932_14_gram36_run0Rows.map Grid.ofRows
private theorem box21932_14_gram36_run0_eq : (box21932_14_gram34_right.bind (run row21932Orientation.signs 3 0x617250213210)) = box21932_14_gram36_run0 := by decide +kernel

private theorem box21932_14_gram36_run : box21932_14_gram34_right.bind (run row21932Orientation.signs 3 0x617250213210) = box21932_14_gram36_run0 :=
  box21932_14_gram36_run0_eq

private def box21932_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram36_run0 0 0 2 4 (-77110009097065) false).map Grid.toRows)
private def box21932_14_gram36_left : Option (Grid 12) := box21932_14_gram36_leftRows.map Grid.ofRows
private theorem box21932_14_gram36_left_eq : splitChild? row21932Orientation.signs box21932_14_gram36_run0 0 0 2 4 (-77110009097065) false = box21932_14_gram36_left := by decide +kernel

private def box21932_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram36_run0 0 0 2 4 (-77110009097065) true).map Grid.toRows)
private def box21932_14_gram36_right : Option (Grid 12) := box21932_14_gram36_rightRows.map Grid.ofRows
private theorem box21932_14_gram36_right_eq : splitChild? row21932Orientation.signs box21932_14_gram36_run0 0 0 2 4 (-77110009097065) true = box21932_14_gram36_right := by decide +kernel

private def box21932_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram36_left.bind (run row21932Orientation.signs 3 0x607270424021))).map Grid.toRows)
private def box21932_14_gram37_run0 : Option (Grid 12) := box21932_14_gram37_run0Rows.map Grid.ofRows
private theorem box21932_14_gram37_run0_eq : (box21932_14_gram36_left.bind (run row21932Orientation.signs 3 0x607270424021)) = box21932_14_gram37_run0 := by decide +kernel

private theorem box21932_14_gram37_run : box21932_14_gram36_left.bind (run row21932Orientation.signs 3 0x607270424021) = box21932_14_gram37_run0 :=
  box21932_14_gram37_run0_eq

private def box21932_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram37_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21932_14_gram37_left : Option (Grid 12) := box21932_14_gram37_leftRows.map Grid.ofRows
private theorem box21932_14_gram37_left_eq : splitChild? row21932Orientation.signs box21932_14_gram37_run0 0 0 1 2 (80171199045677) false = box21932_14_gram37_left := by decide +kernel

private def box21932_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram37_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21932_14_gram37_right : Option (Grid 12) := box21932_14_gram37_rightRows.map Grid.ofRows
private theorem box21932_14_gram37_right_eq : splitChild? row21932Orientation.signs box21932_14_gram37_run0 0 0 1 2 (80171199045677) true = box21932_14_gram37_right := by decide +kernel

private def box21932_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram37_left.bind (run row21932Orientation.signs 32 0xa0868132803286718271b490946090439460a587904385327532813282719460a274b054a743b043867273427142614282714051542173215321432150213210))).map Grid.toRows)
private def box21932_14_gram38_run0 : Option (Grid 12) := box21932_14_gram38_run0Rows.map Grid.ofRows
private theorem box21932_14_gram38_run0_eq : (box21932_14_gram37_left.bind (run row21932Orientation.signs 32 0xa0868132803286718271b490946090439460a587904385327532813282719460a274b054a743b043867273427142614282714051542173215321432150213210)) = box21932_14_gram38_run0 := by decide +kernel

private theorem box21932_14_gram38_run : box21932_14_gram37_left.bind (run row21932Orientation.signs 32 0xa0868132803286718271b490946090439460a587904385327532813282719460a274b054a743b043867273427142614282714051542173215321432150213210) = box21932_14_gram38_run0 :=
  box21932_14_gram38_run0_eq

private def box21932_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram38_run0 0 0 2 4 (-81943173780901) false).map Grid.toRows)
private def box21932_14_gram38_left : Option (Grid 12) := box21932_14_gram38_leftRows.map Grid.ofRows
private theorem box21932_14_gram38_left_eq : splitChild? row21932Orientation.signs box21932_14_gram38_run0 0 0 2 4 (-81943173780901) false = box21932_14_gram38_left := by decide +kernel

private def box21932_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram38_run0 0 0 2 4 (-81943173780901) true).map Grid.toRows)
private def box21932_14_gram38_right : Option (Grid 12) := box21932_14_gram38_rightRows.map Grid.ofRows
private theorem box21932_14_gram38_right_eq : splitChild? row21932Orientation.signs box21932_14_gram38_run0 0 0 2 4 (-81943173780901) true = box21932_14_gram38_right := by decide +kernel

private def box21932_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram38_left.bind (run row21932Orientation.signs 32 0x54a8a5b685b6b8a6a5b4b8a4a674a732b6a0b4a0b690b4909460a240a0b9a086b0656572a04285327532867182716541b690a960a274b054a054b043904360727642a342734271426142a04270428432542143214021))).map Grid.toRows)
private def box21932_14_gram39_run0 : Option (Grid 12) := box21932_14_gram39_run0Rows.map Grid.ofRows
private theorem box21932_14_gram39_run0_eq : (box21932_14_gram38_left.bind (run row21932Orientation.signs 32 0x54a8a5b685b6b8a6a5b4b8a4a674a732b6a0b4a0b690b4909460a240a0b9a086b0656572a04285327532867182716541b690a960a274b054a054b043904360727642a342734271426142a04270428432542143214021)) = box21932_14_gram39_run0 := by decide +kernel

private def box21932_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram39_run0.bind (run row21932Orientation.signs 11 0x54a8a5b685b6b8a6a5b4b8a4a674a732b6a0b4a0b690))).map Grid.toRows)
private def box21932_14_gram39_run32 : Option (Grid 12) := box21932_14_gram39_run32Rows.map Grid.ofRows
private theorem box21932_14_gram39_run32_eq : (box21932_14_gram39_run0.bind (run row21932Orientation.signs 11 0x54a8a5b685b6b8a6a5b4b8a4a674a732b6a0b4a0b690)) = box21932_14_gram39_run32 := by decide +kernel

private theorem box21932_14_gram39_run : box21932_14_gram38_left.bind (run row21932Orientation.signs 43 0x54a8a5b685b6b8a6a5b4b8a4a674a732b6a0b4a0b690b4909460a240a0b9a086b0656572a04285327532867182716541b690a960a274b054a054b043904360727642a342734271426142a04270428432542143214021) = box21932_14_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 11 0x54a8a5b685b6b8a6a5b4b8a4a674a732b6a0b4a0b690b4909460a240a0b9a086b0656572a04285327532867182716541b690a960a274b054a054b043904360727642a342734271426142a04270428432542143214021 box21932_14_gram39_run0_eq (box21932_14_gram39_run32_eq)

def box21932_14_gram39 : Tree 12 := .close 43 0x54a8a5b685b6b8a6a5b4b8a4a674a732b6a0b4a0b690b4909460a240a0b9a086b0656572a04285327532867182716541b690a960a274b054a054b043904360727642a342734271426142a04270428432542143214021
private theorem box21932_14_gram39_checked : box21932_14_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram39_run (by decide +kernel)

private def box21932_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram38_right.bind (run row21932Orientation.signs 32 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a2409240a0b9b06592439043a042813282716541b690a9609460b695a274b054a054a7439543b0439043607276426542a342734271426142a0427042542143214021))).map Grid.toRows)
private def box21932_14_gram40_run0 : Option (Grid 12) := box21932_14_gram40_run0Rows.map Grid.ofRows
private theorem box21932_14_gram40_run0_eq : (box21932_14_gram38_right.bind (run row21932Orientation.signs 32 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a2409240a0b9b06592439043a042813282716541b690a9609460b695a274b054a054a7439543b0439043607276426542a342734271426142a0427042542143214021)) = box21932_14_gram40_run0 := by decide +kernel

private def box21932_14_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram40_run0.bind (run row21932Orientation.signs 32 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a240))).map Grid.toRows)
private def box21932_14_gram40_run32 : Option (Grid 12) := box21932_14_gram40_run32Rows.map Grid.ofRows
private theorem box21932_14_gram40_run32_eq : (box21932_14_gram40_run0.bind (run row21932Orientation.signs 32 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a240)) = box21932_14_gram40_run32 := by decide +kernel

private def box21932_14_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram40_run32.bind (run row21932Orientation.signs 4 0xa382a34282518241))).map Grid.toRows)
private def box21932_14_gram40_run64 : Option (Grid 12) := box21932_14_gram40_run64Rows.map Grid.ofRows
private theorem box21932_14_gram40_run64_eq : (box21932_14_gram40_run32.bind (run row21932Orientation.signs 4 0xa382a34282518241)) = box21932_14_gram40_run64 := by decide +kernel

private theorem box21932_14_gram40_run : box21932_14_gram38_right.bind (run row21932Orientation.signs 68 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a2409240a0b9b06592439043a042813282716541b690a9609460b695a274b054a054a7439543b0439043607276426542a342734271426142a0427042542143214021) = box21932_14_gram40_run64 :=
  run_from_eq row21932Orientation.signs 32 36 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a2409240a0b9b06592439043a042813282716541b690a9609460b695a274b054a054a7439543b0439043607276426542a342734271426142a0427042542143214021 box21932_14_gram40_run0_eq (run_from_eq row21932Orientation.signs 32 4 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a240 box21932_14_gram40_run32_eq (box21932_14_gram40_run64_eq))

def box21932_14_gram40 : Tree 12 := .close 68 0xa382a34282518241a24085ba84baa5b995b7a58785b6a0b6b8a68675b865b065b8a4b7a4a274b74395439762a7328532843286718271a9b0b6a0b4a0b690b490a9609460a640a2409240a0b9b06592439043a042813282716541b690a9609460b695a274b054a054a7439543b0439043607276426542a342734271426142a0427042542143214021
private theorem box21932_14_gram40_checked : box21932_14_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram40_run (by decide +kernel)

def box21932_14_gram38 : Tree 12 := .split 32 0xa0868132803286718271b490946090439460a587904385327532813282719460a274b054a743b043867273427142614282714051542173215321432150213210 2 4 (-81943173780901) box21932_14_gram39 box21932_14_gram40
private theorem box21932_14_gram38_checked : box21932_14_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram38_run box21932_14_gram38_left_eq box21932_14_gram38_right_eq box21932_14_gram39_checked box21932_14_gram40_checked

private def box21932_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram37_right.bind (run row21932Orientation.signs 22 0xa274813280328271a78484328132827181328271946071427532813282718231732153214321502140213210))).map Grid.toRows)
private def box21932_14_gram41_run0 : Option (Grid 12) := box21932_14_gram41_run0Rows.map Grid.ofRows
private theorem box21932_14_gram41_run0_eq : (box21932_14_gram37_right.bind (run row21932Orientation.signs 22 0xa274813280328271a78484328132827181328271946071427532813282718231732153214321502140213210)) = box21932_14_gram41_run0 := by decide +kernel

private theorem box21932_14_gram41_run : box21932_14_gram37_right.bind (run row21932Orientation.signs 22 0xa274813280328271a78484328132827181328271946071427532813282718231732153214321502140213210) = box21932_14_gram41_run0 :=
  box21932_14_gram41_run0_eq

private def box21932_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram41_run0 0 0 2 4 (-81943173780901) false).map Grid.toRows)
private def box21932_14_gram41_left : Option (Grid 12) := box21932_14_gram41_leftRows.map Grid.ofRows
private theorem box21932_14_gram41_left_eq : splitChild? row21932Orientation.signs box21932_14_gram41_run0 0 0 2 4 (-81943173780901) false = box21932_14_gram41_left := by decide +kernel

private def box21932_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram41_run0 0 0 2 4 (-81943173780901) true).map Grid.toRows)
private def box21932_14_gram41_right : Option (Grid 12) := box21932_14_gram41_rightRows.map Grid.ofRows
private theorem box21932_14_gram41_right_eq : splitChild? row21932Orientation.signs box21932_14_gram41_run0 0 0 2 4 (-81943173780901) true = box21932_14_gram41_right := by decide +kernel

private def box21932_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram41_left.bind (run row21932Orientation.signs 32 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784849395439043a342a142a0428532753281328032867185718271a9609460a940a086a674a274a7439043867260727642734271426142a0427042542143214021))).map Grid.toRows)
private def box21932_14_gram42_run0 : Option (Grid 12) := box21932_14_gram42_run0Rows.map Grid.ofRows
private theorem box21932_14_gram42_run0_eq : (box21932_14_gram41_left.bind (run row21932Orientation.signs 32 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784849395439043a342a142a0428532753281328032867185718271a9609460a940a086a674a274a7439043867260727642734271426142a0427042542143214021)) = box21932_14_gram42_run0 := by decide +kernel

private def box21932_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram42_run0.bind (run row21932Orientation.signs 32 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784))).map Grid.toRows)
private def box21932_14_gram42_run32 : Option (Grid 12) := box21932_14_gram42_run32Rows.map Grid.ofRows
private theorem box21932_14_gram42_run32_eq : (box21932_14_gram42_run0.bind (run row21932Orientation.signs 32 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784)) = box21932_14_gram42_run32 := by decide +kernel

private def box21932_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram42_run32.bind (run row21932Orientation.signs 18 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154))).map Grid.toRows)
private def box21932_14_gram42_run64 : Option (Grid 12) := box21932_14_gram42_run64Rows.map Grid.ofRows
private theorem box21932_14_gram42_run64_eq : (box21932_14_gram42_run32.bind (run row21932Orientation.signs 18 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154)) = box21932_14_gram42_run64 := by decide +kernel

private theorem box21932_14_gram42_run : box21932_14_gram41_left.bind (run row21932Orientation.signs 82 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784849395439043a342a142a0428532753281328032867185718271a9609460a940a086a674a274a7439043867260727642734271426142a0427042542143214021) = box21932_14_gram42_run64 :=
  run_from_eq row21932Orientation.signs 32 50 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784849395439043a342a142a0428532753281328032867185718271a9609460a940a086a674a274a7439043867260727642734271426142a0427042542143214021 box21932_14_gram42_run0_eq (run_from_eq row21932Orientation.signs 32 18 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784 box21932_14_gram42_run32_eq (box21932_14_gram42_run64_eq))

def box21932_14_gram42 : Tree 12 := .close 82 0xa9b5a9749764a75497539453a532a25195baa5b9a9b5a532a960a24095baa5b9a9b5a154a054a532a960a24095baa5b9a9b5a054a532a960a240a5b9a9b5a054a960a5b9a587a086a9b5a75495438532803286718271a96097609460a5b9a587a086a784849395439043a342a142a0428532753281328032867185718271a9609460a940a086a674a274a7439043867260727642734271426142a0427042542143214021
private theorem box21932_14_gram42_checked : box21932_14_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram42_run (by decide +kernel)

private def box21932_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram41_right.bind (run row21932Orientation.signs 32 0xb0a6a08686b58675b06585b4b8a4b6a0b4a0b690b490a64084baa0b6b0a6b865b065a0b4b0a4b054b6a0b4a0b690b490a0b9b065b6909460a940a086b695b054954390436572a04275328432867185718271b4909460a274b054b043904386726072764265427342714261427042542143214021))).map Grid.toRows)
private def box21932_14_gram43_run0 : Option (Grid 12) := box21932_14_gram43_run0Rows.map Grid.ofRows
private theorem box21932_14_gram43_run0_eq : (box21932_14_gram41_right.bind (run row21932Orientation.signs 32 0xb0a6a08686b58675b06585b4b8a4b6a0b4a0b690b490a64084baa0b6b0a6b865b065a0b4b0a4b054b6a0b4a0b690b490a0b9b065b6909460a940a086b695b054954390436572a04275328432867185718271b4909460a274b054b043904386726072764265427342714261427042542143214021)) = box21932_14_gram43_run0 := by decide +kernel

private def box21932_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram43_run0.bind (run row21932Orientation.signs 26 0xb0a6a08686b58675b06585b4b8a4b6a0b4a0b690b490a64084baa0b6b0a6b865b065a0b4b0a4b054b6a0b4a0b690b490a0b9b065))).map Grid.toRows)
private def box21932_14_gram43_run32 : Option (Grid 12) := box21932_14_gram43_run32Rows.map Grid.ofRows
private theorem box21932_14_gram43_run32_eq : (box21932_14_gram43_run0.bind (run row21932Orientation.signs 26 0xb0a6a08686b58675b06585b4b8a4b6a0b4a0b690b490a64084baa0b6b0a6b865b065a0b4b0a4b054b6a0b4a0b690b490a0b9b065)) = box21932_14_gram43_run32 := by decide +kernel

private theorem box21932_14_gram43_run : box21932_14_gram41_right.bind (run row21932Orientation.signs 58 0xb0a6a08686b58675b06585b4b8a4b6a0b4a0b690b490a64084baa0b6b0a6b865b065a0b4b0a4b054b6a0b4a0b690b490a0b9b065b6909460a940a086b695b054954390436572a04275328432867185718271b4909460a274b054b043904386726072764265427342714261427042542143214021) = box21932_14_gram43_run32 :=
  run_from_eq row21932Orientation.signs 32 26 0xb0a6a08686b58675b06585b4b8a4b6a0b4a0b690b490a64084baa0b6b0a6b865b065a0b4b0a4b054b6a0b4a0b690b490a0b9b065b6909460a940a086b695b054954390436572a04275328432867185718271b4909460a274b054b043904386726072764265427342714261427042542143214021 box21932_14_gram43_run0_eq (box21932_14_gram43_run32_eq)

def box21932_14_gram43 : Tree 12 := .close 58 0xb0a6a08686b58675b06585b4b8a4b6a0b4a0b690b490a64084baa0b6b0a6b865b065a0b4b0a4b054b6a0b4a0b690b490a0b9b065b6909460a940a086b695b054954390436572a04275328432867185718271b4909460a274b054b043904386726072764265427342714261427042542143214021
private theorem box21932_14_gram43_checked : box21932_14_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram43_run (by decide +kernel)

def box21932_14_gram41 : Tree 12 := .split 22 0xa274813280328271a78484328132827181328271946071427532813282718231732153214321502140213210 2 4 (-81943173780901) box21932_14_gram42 box21932_14_gram43
private theorem box21932_14_gram41_checked : box21932_14_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram41_run box21932_14_gram41_left_eq box21932_14_gram41_right_eq box21932_14_gram42_checked box21932_14_gram43_checked

def box21932_14_gram37 : Tree 12 := .split 3 0x607270424021 1 2 (80171199045677) box21932_14_gram38 box21932_14_gram41
private theorem box21932_14_gram37_checked : box21932_14_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram37_run box21932_14_gram37_left_eq box21932_14_gram37_right_eq box21932_14_gram38_checked box21932_14_gram41_checked

private def box21932_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram36_right.bind (run row21932Orientation.signs 16 0x9460904394609043946090439460a264a0646072764271427042405154214321))).map Grid.toRows)
private def box21932_14_gram44_run0 : Option (Grid 12) := box21932_14_gram44_run0Rows.map Grid.ofRows
private theorem box21932_14_gram44_run0_eq : (box21932_14_gram36_right.bind (run row21932Orientation.signs 16 0x9460904394609043946090439460a264a0646072764271427042405154214321)) = box21932_14_gram44_run0 := by decide +kernel

private theorem box21932_14_gram44_run : box21932_14_gram36_right.bind (run row21932Orientation.signs 16 0x9460904394609043946090439460a264a0646072764271427042405154214321) = box21932_14_gram44_run0 :=
  box21932_14_gram44_run0_eq

private def box21932_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram44_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21932_14_gram44_left : Option (Grid 12) := box21932_14_gram44_leftRows.map Grid.ofRows
private theorem box21932_14_gram44_left_eq : splitChild? row21932Orientation.signs box21932_14_gram44_run0 0 0 1 2 (80171199045677) false = box21932_14_gram44_left := by decide +kernel

private def box21932_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram44_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21932_14_gram44_right : Option (Grid 12) := box21932_14_gram44_rightRows.map Grid.ofRows
private theorem box21932_14_gram44_right_eq : splitChild? row21932Orientation.signs box21932_14_gram44_run0 0 0 1 2 (80171199045677) true = box21932_14_gram44_right := by decide +kernel

private def box21932_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram44_left.bind (run row21932Orientation.signs 32 0xa04343a2a3828241a24084baa0b6b865b0658671b6a0b690b4909460a640a0b9a0868675b06590438532813286718271b6909460a940a086b065904381328032867182719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210))).map Grid.toRows)
private def box21932_14_gram45_run0 : Option (Grid 12) := box21932_14_gram45_run0Rows.map Grid.ofRows
private theorem box21932_14_gram45_run0_eq : (box21932_14_gram44_left.bind (run row21932Orientation.signs 32 0xa04343a2a3828241a24084baa0b6b865b0658671b6a0b690b4909460a640a0b9a0868675b06590438532813286718271b6909460a940a086b065904381328032867182719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210)) = box21932_14_gram45_run0 := by decide +kernel

private def box21932_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram45_run0.bind (run row21932Orientation.signs 29 0xa04343a2a3828241a24084baa0b6b865b0658671b6a0b690b4909460a640a0b9a0868675b06590438532813286718271b6909460a940a086b065))).map Grid.toRows)
private def box21932_14_gram45_run32 : Option (Grid 12) := box21932_14_gram45_run32Rows.map Grid.ofRows
private theorem box21932_14_gram45_run32_eq : (box21932_14_gram45_run0.bind (run row21932Orientation.signs 29 0xa04343a2a3828241a24084baa0b6b865b0658671b6a0b690b4909460a640a0b9a0868675b06590438532813286718271b6909460a940a086b065)) = box21932_14_gram45_run32 := by decide +kernel

private theorem box21932_14_gram45_run : box21932_14_gram44_left.bind (run row21932Orientation.signs 61 0xa04343a2a3828241a24084baa0b6b865b0658671b6a0b690b4909460a640a0b9a0868675b06590438532813286718271b6909460a940a086b065904381328032867182719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210) = box21932_14_gram45_run32 :=
  run_from_eq row21932Orientation.signs 32 29 0xa04343a2a3828241a24084baa0b6b865b0658671b6a0b690b4909460a640a0b9a0868675b06590438532813286718271b6909460a940a086b065904381328032867182719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210 box21932_14_gram45_run0_eq (box21932_14_gram45_run32_eq)

def box21932_14_gram45 : Tree 12 := .close 61 0xa04343a2a3828241a24084baa0b6b865b0658671b6a0b690b4909460a640a0b9a0868675b06590438532813286718271b6909460a940a086b065904381328032867182719460b6958675954390438532753281328271654194607164b04390436072734261427042813282714051542173215321432150213210
private theorem box21932_14_gram45_checked : box21932_14_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram45_run (by decide +kernel)

private def box21932_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram44_right.bind (run row21932Orientation.signs 4 0x7321532150213210))).map Grid.toRows)
private def box21932_14_gram46_run0 : Option (Grid 12) := box21932_14_gram46_run0Rows.map Grid.ofRows
private theorem box21932_14_gram46_run0_eq : (box21932_14_gram44_right.bind (run row21932Orientation.signs 4 0x7321532150213210)) = box21932_14_gram46_run0 := by decide +kernel

private theorem box21932_14_gram46_run : box21932_14_gram44_right.bind (run row21932Orientation.signs 4 0x7321532150213210) = box21932_14_gram46_run0 :=
  box21932_14_gram46_run0_eq

private def box21932_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram46_run0 0 0 2 4 (-72276844413230) false).map Grid.toRows)
private def box21932_14_gram46_left : Option (Grid 12) := box21932_14_gram46_leftRows.map Grid.ofRows
private theorem box21932_14_gram46_left_eq : splitChild? row21932Orientation.signs box21932_14_gram46_run0 0 0 2 4 (-72276844413230) false = box21932_14_gram46_left := by decide +kernel

private def box21932_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram46_run0 0 0 2 4 (-72276844413230) true).map Grid.toRows)
private def box21932_14_gram46_right : Option (Grid 12) := box21932_14_gram46_rightRows.map Grid.ofRows
private theorem box21932_14_gram46_right_eq : splitChild? row21932Orientation.signs box21932_14_gram46_run0 0 0 2 4 (-72276844413230) true = box21932_14_gram46_right := by decide +kernel

private def box21932_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram46_left.bind (run row21932Orientation.signs 32 0xa587a5b685b6b8a6a5b4b8a4a7648671b6a0b4a0b690b490a640a0b9a0868675b065a974b690a784b0548493904365728532753284328132803298718271b49097609460b0659143b0439043607297627642654273427142614270425421432140219240))).map Grid.toRows)
private def box21932_14_gram47_run0 : Option (Grid 12) := box21932_14_gram47_run0Rows.map Grid.ofRows
private theorem box21932_14_gram47_run0_eq : (box21932_14_gram46_left.bind (run row21932Orientation.signs 32 0xa587a5b685b6b8a6a5b4b8a4a7648671b6a0b4a0b690b490a640a0b9a0868675b065a974b690a784b0548493904365728532753284328132803298718271b49097609460b0659143b0439043607297627642654273427142614270425421432140219240)) = box21932_14_gram47_run0 := by decide +kernel

private def box21932_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram47_run0.bind (run row21932Orientation.signs 18 0xa587a5b685b6b8a6a5b4b8a4a7648671b6a0b4a0b690b490a640a0b9a0868675b065a974))).map Grid.toRows)
private def box21932_14_gram47_run32 : Option (Grid 12) := box21932_14_gram47_run32Rows.map Grid.ofRows
private theorem box21932_14_gram47_run32_eq : (box21932_14_gram47_run0.bind (run row21932Orientation.signs 18 0xa587a5b685b6b8a6a5b4b8a4a7648671b6a0b4a0b690b490a640a0b9a0868675b065a974)) = box21932_14_gram47_run32 := by decide +kernel

private theorem box21932_14_gram47_run : box21932_14_gram46_left.bind (run row21932Orientation.signs 50 0xa587a5b685b6b8a6a5b4b8a4a7648671b6a0b4a0b690b490a640a0b9a0868675b065a974b690a784b0548493904365728532753284328132803298718271b49097609460b0659143b0439043607297627642654273427142614270425421432140219240) = box21932_14_gram47_run32 :=
  run_from_eq row21932Orientation.signs 32 18 0xa587a5b685b6b8a6a5b4b8a4a7648671b6a0b4a0b690b490a640a0b9a0868675b065a974b690a784b0548493904365728532753284328132803298718271b49097609460b0659143b0439043607297627642654273427142614270425421432140219240 box21932_14_gram47_run0_eq (box21932_14_gram47_run32_eq)

def box21932_14_gram47 : Tree 12 := .close 50 0xa587a5b685b6b8a6a5b4b8a4a7648671b6a0b4a0b690b490a640a0b9a0868675b065a974b690a784b0548493904365728532753284328132803298718271b49097609460b0659143b0439043607297627642654273427142614270425421432140219240
private theorem box21932_14_gram47_checked : box21932_14_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram47_run (by decide +kernel)

private def box21932_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram46_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_14_gram48_run0 : Option (Grid 12) := box21932_14_gram48_run0Rows.map Grid.ofRows
private theorem box21932_14_gram48_run0_eq : (box21932_14_gram46_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_14_gram48_run0 := by decide +kernel

private theorem box21932_14_gram48_run : box21932_14_gram46_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_14_gram48_run0 :=
  box21932_14_gram48_run0_eq

def box21932_14_gram48 : Tree 12 := .close 1 0x7642
private theorem box21932_14_gram48_checked : box21932_14_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram48_run (by decide +kernel)

def box21932_14_gram46 : Tree 12 := .split 4 0x7321532150213210 2 4 (-72276844413230) box21932_14_gram47 box21932_14_gram48
private theorem box21932_14_gram46_checked : box21932_14_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram46_run box21932_14_gram46_left_eq box21932_14_gram46_right_eq box21932_14_gram47_checked box21932_14_gram48_checked

def box21932_14_gram44 : Tree 12 := .split 16 0x9460904394609043946090439460a264a0646072764271427042405154214321 1 2 (80171199045677) box21932_14_gram45 box21932_14_gram46
private theorem box21932_14_gram44_checked : box21932_14_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram44_run box21932_14_gram44_left_eq box21932_14_gram44_right_eq box21932_14_gram45_checked box21932_14_gram46_checked

def box21932_14_gram36 : Tree 12 := .split 3 0x617250213210 2 4 (-77110009097065) box21932_14_gram37 box21932_14_gram44
private theorem box21932_14_gram36_checked : box21932_14_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram36_run box21932_14_gram36_left_eq box21932_14_gram36_right_eq box21932_14_gram37_checked box21932_14_gram44_checked

def box21932_14_gram34 : Tree 12 := .split 3 0x764254324321 1 2 (72571688768672) box21932_14_gram35 box21932_14_gram36
theorem box21932_14_gram34_checked : box21932_14_gram34.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram34_run box21932_14_gram34_left_eq box21932_14_gram34_right_eq box21932_14_gram35_checked box21932_14_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

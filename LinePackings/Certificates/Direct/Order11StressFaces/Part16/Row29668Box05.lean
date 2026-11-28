module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29668 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29668_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29668Pattern row29668Cuts (198086519524310, 198516384590305)))).map Grid.toRows)
private def box29668_5_start : Option (Grid 11) := box29668_5_startRows.map Grid.ofRows
private theorem box29668_5_start_eq : (some (angleStart row29668Pattern row29668Cuts (198086519524310, 198516384590305))) = box29668_5_start := by decide +kernel

private def box29668_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_start.bind (run row29668Orientation.signs 8 0x703221303210215391402130321061949764715321534390946021303210))).map Grid.toRows)
private def box29668_5_gram0_run0 : Option (Grid 11) := box29668_5_gram0_run0Rows.map Grid.ofRows
private theorem box29668_5_gram0_run0_eq : (box29668_5_start.bind (run row29668Orientation.signs 8 0x703221303210215391402130321061949764715321534390946021303210)) = box29668_5_gram0_run0 := by decide +kernel

private def box29668_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram0_run0.bind (run row29668Orientation.signs 7 0x7032213032102153914021303210))).map Grid.toRows)
private def box29668_5_gram0_run8 : Option (Grid 11) := box29668_5_gram0_run8Rows.map Grid.ofRows
private theorem box29668_5_gram0_run8_eq : (box29668_5_gram0_run0.bind (run row29668Orientation.signs 7 0x7032213032102153914021303210)) = box29668_5_gram0_run8 := by decide +kernel

private theorem box29668_5_gram0_run : box29668_5_start.bind (run row29668Orientation.signs 15 0x703221303210215391402130321061949764715321534390946021303210) = box29668_5_gram0_run8 :=
  run_from_eq row29668Orientation.signs 8 7 0x703221303210215391402130321061949764715321534390946021303210 box29668_5_gram0_run0_eq (box29668_5_gram0_run8_eq)

private def box29668_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram0_run8 0 0 0 7 (116383059913635) false).map Grid.toRows)
private def box29668_5_gram0_left : Option (Grid 11) := box29668_5_gram0_leftRows.map Grid.ofRows
private theorem box29668_5_gram0_left_eq : splitChild? row29668Orientation.signs box29668_5_gram0_run8 0 0 0 7 (116383059913635) false = box29668_5_gram0_left := by decide +kernel

private def box29668_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram0_run8 0 0 0 7 (116383059913635) true).map Grid.toRows)
private def box29668_5_gram0_right : Option (Grid 11) := box29668_5_gram0_rightRows.map Grid.ofRows
private theorem box29668_5_gram0_right_eq : splitChild? row29668Orientation.signs box29668_5_gram0_run8 0 0 0 7 (116383059913635) true = box29668_5_gram0_right := by decide +kernel

private def box29668_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram0_left.bind (run row29668Orientation.signs 8 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462506263526052657097409540713076207320321042765076657421536072706254716570976076407130762073203210))).map Grid.toRows)
private def box29668_5_gram1_run0 : Option (Grid 11) := box29668_5_gram1_run0Rows.map Grid.ofRows
private theorem box29668_5_gram1_run0_eq : (box29668_5_gram0_left.bind (run row29668Orientation.signs 8 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462506263526052657097409540713076207320321042765076657421536072706254716570976076407130762073203210)) = box29668_5_gram1_run0 := by decide +kernel

private def box29668_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram1_run0.bind (run row29668Orientation.signs 8 0x508485748074507480647054869340938453984384919451435185415341547094609540754091754075705454625062635260526570974095407130762073203210427650766574215360727062))).map Grid.toRows)
private def box29668_5_gram1_run8 : Option (Grid 11) := box29668_5_gram1_run8Rows.map Grid.ofRows
private theorem box29668_5_gram1_run8_eq : (box29668_5_gram1_run0.bind (run row29668Orientation.signs 8 0x508485748074507480647054869340938453984384919451435185415341547094609540754091754075705454625062635260526570974095407130762073203210427650766574215360727062)) = box29668_5_gram1_run8 := by decide +kernel

private def box29668_5_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram1_run8.bind (run row29668Orientation.signs 8 0x5084857480745074806470548693409384539843849194514351854153415470946095407540917540757054546250626352605265709740954071307620))).map Grid.toRows)
private def box29668_5_gram1_run16 : Option (Grid 11) := box29668_5_gram1_run16Rows.map Grid.ofRows
private theorem box29668_5_gram1_run16_eq : (box29668_5_gram1_run8.bind (run row29668Orientation.signs 8 0x5084857480745074806470548693409384539843849194514351854153415470946095407540917540757054546250626352605265709740954071307620)) = box29668_5_gram1_run16 := by decide +kernel

private def box29668_5_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram1_run16.bind (run row29668Orientation.signs 8 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462))).map Grid.toRows)
private def box29668_5_gram1_run24 : Option (Grid 11) := box29668_5_gram1_run24Rows.map Grid.ofRows
private theorem box29668_5_gram1_run24_eq : (box29668_5_gram1_run16.bind (run row29668Orientation.signs 8 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462)) = box29668_5_gram1_run24 := by decide +kernel

private def box29668_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram1_run24.bind (run row29668Orientation.signs 8 0x508485748074507480647054869340938453984384919451435185415341))).map Grid.toRows)
private def box29668_5_gram1_run32 : Option (Grid 11) := box29668_5_gram1_run32Rows.map Grid.ofRows
private theorem box29668_5_gram1_run32_eq : (box29668_5_gram1_run24.bind (run row29668Orientation.signs 8 0x508485748074507480647054869340938453984384919451435185415341)) = box29668_5_gram1_run32 := by decide +kernel

private def box29668_5_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram1_run32.bind (run row29668Orientation.signs 7 0x5084857480745074806470548693))).map Grid.toRows)
private def box29668_5_gram1_run40 : Option (Grid 11) := box29668_5_gram1_run40Rows.map Grid.ofRows
private theorem box29668_5_gram1_run40_eq : (box29668_5_gram1_run32.bind (run row29668Orientation.signs 7 0x5084857480745074806470548693)) = box29668_5_gram1_run40 := by decide +kernel

private theorem box29668_5_gram1_run : box29668_5_gram0_left.bind (run row29668Orientation.signs 47 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462506263526052657097409540713076207320321042765076657421536072706254716570976076407130762073203210) = box29668_5_gram1_run40 :=
  run_from_eq row29668Orientation.signs 8 39 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462506263526052657097409540713076207320321042765076657421536072706254716570976076407130762073203210 box29668_5_gram1_run0_eq (run_from_eq row29668Orientation.signs 8 31 0x508485748074507480647054869340938453984384919451435185415341547094609540754091754075705454625062635260526570974095407130762073203210427650766574215360727062 box29668_5_gram1_run8_eq (run_from_eq row29668Orientation.signs 8 23 0x5084857480745074806470548693409384539843849194514351854153415470946095407540917540757054546250626352605265709740954071307620 box29668_5_gram1_run16_eq (run_from_eq row29668Orientation.signs 8 15 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462 box29668_5_gram1_run24_eq (run_from_eq row29668Orientation.signs 8 7 0x508485748074507480647054869340938453984384919451435185415341 box29668_5_gram1_run32_eq (box29668_5_gram1_run40_eq)))))

def box29668_5_gram1 : Tree 11 := .close 47 0x50848574807450748064705486934093845398438491945143518541534154709460954075409175407570545462506263526052657097409540713076207320321042765076657421536072706254716570976076407130762073203210
private theorem box29668_5_gram1_checked : box29668_5_gram1.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box29668_5_gram1_run (by decide +kernel)

private def box29668_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram0_right.bind (run row29668Orientation.signs 4 0x5021213032102153))).map Grid.toRows)
private def box29668_5_gram2_run0 : Option (Grid 11) := box29668_5_gram2_run0Rows.map Grid.ofRows
private theorem box29668_5_gram2_run0_eq : (box29668_5_gram0_right.bind (run row29668Orientation.signs 4 0x5021213032102153)) = box29668_5_gram2_run0 := by decide +kernel

private theorem box29668_5_gram2_run : box29668_5_gram0_right.bind (run row29668Orientation.signs 4 0x5021213032102153) = box29668_5_gram2_run0 :=
  box29668_5_gram2_run0_eq

private def box29668_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram2_run0 0 0 1 7 (-68409184180212) false).map Grid.toRows)
private def box29668_5_gram2_left : Option (Grid 11) := box29668_5_gram2_leftRows.map Grid.ofRows
private theorem box29668_5_gram2_left_eq : splitChild? row29668Orientation.signs box29668_5_gram2_run0 0 0 1 7 (-68409184180212) false = box29668_5_gram2_left := by decide +kernel

private def box29668_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram2_run0 0 0 1 7 (-68409184180212) true).map Grid.toRows)
private def box29668_5_gram2_right : Option (Grid 11) := box29668_5_gram2_rightRows.map Grid.ofRows
private theorem box29668_5_gram2_right_eq : splitChild? row29668Orientation.signs box29668_5_gram2_run0 0 0 1 7 (-68409184180212) true = box29668_5_gram2_right := by decide +kernel

private def box29668_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram2_left.bind (run row29668Orientation.signs 8 0x987198419741946091609175719497549143847154714031954043756174978371535471735197417621))).map Grid.toRows)
private def box29668_5_gram3_run0 : Option (Grid 11) := box29668_5_gram3_run0Rows.map Grid.ofRows
private theorem box29668_5_gram3_run0_eq : (box29668_5_gram2_left.bind (run row29668Orientation.signs 8 0x987198419741946091609175719497549143847154714031954043756174978371535471735197417621)) = box29668_5_gram3_run0 := by decide +kernel

private def box29668_5_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram3_run0.bind (run row29668Orientation.signs 8 0x9871984197419460916091757194975491438471547140319540))).map Grid.toRows)
private def box29668_5_gram3_run8 : Option (Grid 11) := box29668_5_gram3_run8Rows.map Grid.ofRows
private theorem box29668_5_gram3_run8_eq : (box29668_5_gram3_run0.bind (run row29668Orientation.signs 8 0x9871984197419460916091757194975491438471547140319540)) = box29668_5_gram3_run8 := by decide +kernel

private def box29668_5_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram3_run8.bind (run row29668Orientation.signs 5 0x98719841974194609160))).map Grid.toRows)
private def box29668_5_gram3_run16 : Option (Grid 11) := box29668_5_gram3_run16Rows.map Grid.ofRows
private theorem box29668_5_gram3_run16_eq : (box29668_5_gram3_run8.bind (run row29668Orientation.signs 5 0x98719841974194609160)) = box29668_5_gram3_run16 := by decide +kernel

private theorem box29668_5_gram3_run : box29668_5_gram2_left.bind (run row29668Orientation.signs 21 0x987198419741946091609175719497549143847154714031954043756174978371535471735197417621) = box29668_5_gram3_run16 :=
  run_from_eq row29668Orientation.signs 8 13 0x987198419741946091609175719497549143847154714031954043756174978371535471735197417621 box29668_5_gram3_run0_eq (run_from_eq row29668Orientation.signs 8 5 0x9871984197419460916091757194975491438471547140319540 box29668_5_gram3_run8_eq (box29668_5_gram3_run16_eq))

def box29668_5_gram3 : Tree 11 := .close 21 0x987198419741946091609175719497549143847154714031954043756174978371535471735197417621
private theorem box29668_5_gram3_checked : box29668_5_gram3.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box29668_5_gram3_run (by decide +kernel)

private def box29668_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram2_right.bind (run row29668Orientation.signs 1 0xa185))).map Grid.toRows)
private def box29668_5_gram4_run0 : Option (Grid 11) := box29668_5_gram4_run0Rows.map Grid.ofRows
private theorem box29668_5_gram4_run0_eq : (box29668_5_gram2_right.bind (run row29668Orientation.signs 1 0xa185)) = box29668_5_gram4_run0 := by decide +kernel

private theorem box29668_5_gram4_run : box29668_5_gram2_right.bind (run row29668Orientation.signs 1 0xa185) = box29668_5_gram4_run0 :=
  box29668_5_gram4_run0_eq

private def box29668_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram4_run0 0 0 0 7 (157449722251970) false).map Grid.toRows)
private def box29668_5_gram4_left : Option (Grid 11) := box29668_5_gram4_leftRows.map Grid.ofRows
private theorem box29668_5_gram4_left_eq : splitChild? row29668Orientation.signs box29668_5_gram4_run0 0 0 0 7 (157449722251970) false = box29668_5_gram4_left := by decide +kernel

private def box29668_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram4_run0 0 0 0 7 (157449722251970) true).map Grid.toRows)
private def box29668_5_gram4_right : Option (Grid 11) := box29668_5_gram4_rightRows.map Grid.ofRows
private theorem box29668_5_gram4_right_eq : splitChild? row29668Orientation.signs box29668_5_gram4_run0 0 0 0 7 (157449722251970) true = box29668_5_gram4_right := by decide +kernel

private def box29668_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram4_left.bind (run row29668Orientation.signs 3 0xa781a1858571))).map Grid.toRows)
private def box29668_5_gram5_run0 : Option (Grid 11) := box29668_5_gram5_run0Rows.map Grid.ofRows
private theorem box29668_5_gram5_run0_eq : (box29668_5_gram4_left.bind (run row29668Orientation.signs 3 0xa781a1858571)) = box29668_5_gram5_run0 := by decide +kernel

private theorem box29668_5_gram5_run : box29668_5_gram4_left.bind (run row29668Orientation.signs 3 0xa781a1858571) = box29668_5_gram5_run0 :=
  box29668_5_gram5_run0_eq

private def box29668_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram5_run0 0 0 1 7 (-33816010369537) false).map Grid.toRows)
private def box29668_5_gram5_left : Option (Grid 11) := box29668_5_gram5_leftRows.map Grid.ofRows
private theorem box29668_5_gram5_left_eq : splitChild? row29668Orientation.signs box29668_5_gram5_run0 0 0 1 7 (-33816010369537) false = box29668_5_gram5_left := by decide +kernel

private def box29668_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram5_run0 0 0 1 7 (-33816010369537) true).map Grid.toRows)
private def box29668_5_gram5_right : Option (Grid 11) := box29668_5_gram5_rightRows.map Grid.ofRows
private theorem box29668_5_gram5_right_eq : splitChild? row29668Orientation.signs box29668_5_gram5_run0 0 0 1 7 (-33816010369537) true = box29668_5_gram5_right := by decide +kernel

private def box29668_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram5_left.bind (run row29668Orientation.signs 8 0x9174915497819840954097a59175958497548571847154719741))).map Grid.toRows)
private def box29668_5_gram6_run0 : Option (Grid 11) := box29668_5_gram6_run0Rows.map Grid.ofRows
private theorem box29668_5_gram6_run0_eq : (box29668_5_gram5_left.bind (run row29668Orientation.signs 8 0x9174915497819840954097a59175958497548571847154719741)) = box29668_5_gram6_run0 := by decide +kernel

private def box29668_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram6_run0.bind (run row29668Orientation.signs 5 0x91749154978198409540))).map Grid.toRows)
private def box29668_5_gram6_run8 : Option (Grid 11) := box29668_5_gram6_run8Rows.map Grid.ofRows
private theorem box29668_5_gram6_run8_eq : (box29668_5_gram6_run0.bind (run row29668Orientation.signs 5 0x91749154978198409540)) = box29668_5_gram6_run8 := by decide +kernel

private theorem box29668_5_gram6_run : box29668_5_gram5_left.bind (run row29668Orientation.signs 13 0x9174915497819840954097a59175958497548571847154719741) = box29668_5_gram6_run8 :=
  run_from_eq row29668Orientation.signs 8 5 0x9174915497819840954097a59175958497548571847154719741 box29668_5_gram6_run0_eq (box29668_5_gram6_run8_eq)

def box29668_5_gram6 : Tree 11 := .close 13 0x9174915497819840954097a59175958497548571847154719741
private theorem box29668_5_gram6_checked : box29668_5_gram6.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box29668_5_gram6_run (by decide +kernel)

private def box29668_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram5_right.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a1758032a781847154718271705197417321))).map Grid.toRows)
private def box29668_5_gram7_run0 : Option (Grid 11) := box29668_5_gram7_run0Rows.map Grid.ofRows
private theorem box29668_5_gram7_run0_eq : (box29668_5_gram5_right.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a1758032a781847154718271705197417321)) = box29668_5_gram7_run0 := by decide +kernel

private def box29668_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram7_run0.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a175))).map Grid.toRows)
private def box29668_5_gram7_run8 : Option (Grid 11) := box29668_5_gram7_run8Rows.map Grid.ofRows
private theorem box29668_5_gram7_run8_eq : (box29668_5_gram7_run0.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a175)) = box29668_5_gram7_run8 := by decide +kernel

private def box29668_5_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram7_run8.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a2718271735132518521))).map Grid.toRows)
private def box29668_5_gram7_run16 : Option (Grid 11) := box29668_5_gram7_run16Rows.map Grid.ofRows
private theorem box29668_5_gram7_run16_eq : (box29668_5_gram7_run8.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a2718271735132518521)) = box29668_5_gram7_run16 := by decide +kernel

private def box29668_5_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram7_run16.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532))).map Grid.toRows)
private def box29668_5_gram7_run24 : Option (Grid 11) := box29668_5_gram7_run24Rows.map Grid.ofRows
private theorem box29668_5_gram7_run24_eq : (box29668_5_gram7_run16.bind (run row29668Orientation.signs 8 0x40a94098a09798a597a5a475a075a4938073a352a05285327532)) = box29668_5_gram7_run24 := by decide +kernel

private def box29668_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram7_run24.bind (run row29668Orientation.signs 5 0x40a94098a09798a597a5))).map Grid.toRows)
private def box29668_5_gram7_run32 : Option (Grid 11) := box29668_5_gram7_run32Rows.map Grid.ofRows
private theorem box29668_5_gram7_run32_eq : (box29668_5_gram7_run24.bind (run row29668Orientation.signs 5 0x40a94098a09798a597a5)) = box29668_5_gram7_run32 := by decide +kernel

private theorem box29668_5_gram7_run : box29668_5_gram5_right.bind (run row29668Orientation.signs 37 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a1758032a781847154718271705197417321) = box29668_5_gram7_run32 :=
  run_from_eq row29668Orientation.signs 8 29 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a1758032a781847154718271705197417321 box29668_5_gram7_run0_eq (run_from_eq row29668Orientation.signs 8 21 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a175 box29668_5_gram7_run8_eq (run_from_eq row29668Orientation.signs 8 13 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a2718271735132518521 box29668_5_gram7_run16_eq (run_from_eq row29668Orientation.signs 8 5 0x40a94098a09798a597a5a475a075a4938073a352a05285327532 box29668_5_gram7_run24_eq (box29668_5_gram7_run32_eq))))

def box29668_5_gram7 : Tree 11 := .close 37 0x40a94098a09798a597a5a475a075a4938073a352a05285327532a78154714371a27182717351325185215321502121709840954071207310a1758032a781847154718271705197417321
private theorem box29668_5_gram7_checked : box29668_5_gram7.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box29668_5_gram7_run (by decide +kernel)

def box29668_5_gram5 : Tree 11 := .split 3 0xa781a1858571 1 7 (-33816010369537) box29668_5_gram6 box29668_5_gram7
private theorem box29668_5_gram5_checked : box29668_5_gram5.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box29668_5_gram5_run box29668_5_gram5_left_eq box29668_5_gram5_right_eq box29668_5_gram6_checked box29668_5_gram7_checked

private def box29668_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram4_right.bind (run row29668Orientation.signs 1 0x7320))).map Grid.toRows)
private def box29668_5_gram8_run0 : Option (Grid 11) := box29668_5_gram8_run0Rows.map Grid.ofRows
private theorem box29668_5_gram8_run0_eq : (box29668_5_gram4_right.bind (run row29668Orientation.signs 1 0x7320)) = box29668_5_gram8_run0 := by decide +kernel

private theorem box29668_5_gram8_run : box29668_5_gram4_right.bind (run row29668Orientation.signs 1 0x7320) = box29668_5_gram8_run0 :=
  box29668_5_gram8_run0_eq

private def box29668_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram8_run0 0 0 1 7 (-32869439515375) false).map Grid.toRows)
private def box29668_5_gram8_left : Option (Grid 11) := box29668_5_gram8_leftRows.map Grid.ofRows
private theorem box29668_5_gram8_left_eq : splitChild? row29668Orientation.signs box29668_5_gram8_run0 0 0 1 7 (-32869439515375) false = box29668_5_gram8_left := by decide +kernel

private def box29668_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29668Orientation.signs box29668_5_gram8_run0 0 0 1 7 (-32869439515375) true).map Grid.toRows)
private def box29668_5_gram8_right : Option (Grid 11) := box29668_5_gram8_rightRows.map Grid.ofRows
private theorem box29668_5_gram8_right_eq : splitChild? row29668Orientation.signs box29668_5_gram8_run0 0 0 1 7 (-32869439515375) true = box29668_5_gram8_right := by decide +kernel

private def box29668_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram8_left.bind (run row29668Orientation.signs 8 0x71a9a18581947194917491549783a78197419840954091759584975485718471547173519741))).map Grid.toRows)
private def box29668_5_gram9_run0 : Option (Grid 11) := box29668_5_gram9_run0Rows.map Grid.ofRows
private theorem box29668_5_gram9_run0_eq : (box29668_5_gram8_left.bind (run row29668Orientation.signs 8 0x71a9a18581947194917491549783a78197419840954091759584975485718471547173519741)) = box29668_5_gram9_run0 := by decide +kernel

private def box29668_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram9_run0.bind (run row29668Orientation.signs 8 0x71a9a18581947194917491549783a781974198409540))).map Grid.toRows)
private def box29668_5_gram9_run8 : Option (Grid 11) := box29668_5_gram9_run8Rows.map Grid.ofRows
private theorem box29668_5_gram9_run8_eq : (box29668_5_gram9_run0.bind (run row29668Orientation.signs 8 0x71a9a18581947194917491549783a781974198409540)) = box29668_5_gram9_run8 := by decide +kernel

private def box29668_5_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram9_run8.bind (run row29668Orientation.signs 3 0x71a9a1858194))).map Grid.toRows)
private def box29668_5_gram9_run16 : Option (Grid 11) := box29668_5_gram9_run16Rows.map Grid.ofRows
private theorem box29668_5_gram9_run16_eq : (box29668_5_gram9_run8.bind (run row29668Orientation.signs 3 0x71a9a1858194)) = box29668_5_gram9_run16 := by decide +kernel

private theorem box29668_5_gram9_run : box29668_5_gram8_left.bind (run row29668Orientation.signs 19 0x71a9a18581947194917491549783a78197419840954091759584975485718471547173519741) = box29668_5_gram9_run16 :=
  run_from_eq row29668Orientation.signs 8 11 0x71a9a18581947194917491549783a78197419840954091759584975485718471547173519741 box29668_5_gram9_run0_eq (run_from_eq row29668Orientation.signs 8 3 0x71a9a18581947194917491549783a781974198409540 box29668_5_gram9_run8_eq (box29668_5_gram9_run16_eq))

def box29668_5_gram9 : Tree 11 := .close 19 0x71a9a18581947194917491549783a78197419840954091759584975485718471547173519741
private theorem box29668_5_gram9_checked : box29668_5_gram9.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box29668_5_gram9_run (by decide +kernel)

private def box29668_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram8_right.bind (run row29668Orientation.signs 8 0x974191a797a5a175a7819540a175a78154719741))).map Grid.toRows)
private def box29668_5_gram10_run0 : Option (Grid 11) := box29668_5_gram10_run0Rows.map Grid.ofRows
private theorem box29668_5_gram10_run0_eq : (box29668_5_gram8_right.bind (run row29668Orientation.signs 8 0x974191a797a5a175a7819540a175a78154719741)) = box29668_5_gram10_run0 := by decide +kernel

private def box29668_5_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29668_5_gram10_run0.bind (run row29668Orientation.signs 2 0x974191a7))).map Grid.toRows)
private def box29668_5_gram10_run8 : Option (Grid 11) := box29668_5_gram10_run8Rows.map Grid.ofRows
private theorem box29668_5_gram10_run8_eq : (box29668_5_gram10_run0.bind (run row29668Orientation.signs 2 0x974191a7)) = box29668_5_gram10_run8 := by decide +kernel

private theorem box29668_5_gram10_run : box29668_5_gram8_right.bind (run row29668Orientation.signs 10 0x974191a797a5a175a7819540a175a78154719741) = box29668_5_gram10_run8 :=
  run_from_eq row29668Orientation.signs 8 2 0x974191a797a5a175a7819540a175a78154719741 box29668_5_gram10_run0_eq (box29668_5_gram10_run8_eq)

def box29668_5_gram10 : Tree 11 := .close 10 0x974191a797a5a175a7819540a175a78154719741
private theorem box29668_5_gram10_checked : box29668_5_gram10.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box29668_5_gram10_run (by decide +kernel)

def box29668_5_gram8 : Tree 11 := .split 1 0x7320 1 7 (-32869439515375) box29668_5_gram9 box29668_5_gram10
private theorem box29668_5_gram8_checked : box29668_5_gram8.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box29668_5_gram8_run box29668_5_gram8_left_eq box29668_5_gram8_right_eq box29668_5_gram9_checked box29668_5_gram10_checked

def box29668_5_gram4 : Tree 11 := .split 1 0xa185 0 7 (157449722251970) box29668_5_gram5 box29668_5_gram8
private theorem box29668_5_gram4_checked : box29668_5_gram4.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box29668_5_gram4_run box29668_5_gram4_left_eq box29668_5_gram4_right_eq box29668_5_gram5_checked box29668_5_gram8_checked

def box29668_5_gram2 : Tree 11 := .split 4 0x5021213032102153 1 7 (-68409184180212) box29668_5_gram3 box29668_5_gram4
private theorem box29668_5_gram2_checked : box29668_5_gram2.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29668_5_gram2_run box29668_5_gram2_left_eq box29668_5_gram2_right_eq box29668_5_gram3_checked box29668_5_gram4_checked

def box29668_5_gram0 : Tree 11 := .split 15 0x703221303210215391402130321061949764715321534390946021303210 0 7 (116383059913635) box29668_5_gram1 box29668_5_gram2
private theorem box29668_5_gram0_checked : box29668_5_gram0.checkToFrom row29668Orientation.signs (fun _ => false) box29668_5_start = true :=
  Tree.checkToFrom_split_eq box29668_5_gram0_run box29668_5_gram0_left_eq box29668_5_gram0_right_eq box29668_5_gram1_checked box29668_5_gram2_checked

def box29668_5 : CoherenceTree 11 := .box box29668_5_gram0

theorem box29668_5_checked : box29668_5.withAngles row29668Pattern row29668Orientation.signs row29668Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29668Pattern) (s := row29668Orientation.signs) (cuts := row29668Cuts)
    (finish := (fun _ _ => false)) (b := (198086519524310, 198516384590305)) (t := box29668_5_gram0)
    box29668_5_start_eq box29668_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

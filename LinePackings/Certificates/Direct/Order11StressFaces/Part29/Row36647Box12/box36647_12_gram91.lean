module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram57_right.bind (run row36647Orientation.signs 5 0xa452425142a621a66194))).map Grid.toRows)
private def box36647_12_gram91_run0 : Option (Grid 11) := box36647_12_gram91_run0Rows.map Grid.ofRows
private theorem box36647_12_gram91_run0_eq : (box36647_12_gram57_right.bind (run row36647Orientation.signs 5 0xa452425142a621a66194)) = box36647_12_gram91_run0 := by decide +kernel

private theorem box36647_12_gram91_run : box36647_12_gram57_right.bind (run row36647Orientation.signs 5 0xa452425142a621a66194) = box36647_12_gram91_run0 :=
  box36647_12_gram91_run0_eq

private def box36647_12_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram91_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram91_left : Option (Grid 11) := box36647_12_gram91_leftRows.map Grid.ofRows
private theorem box36647_12_gram91_left_eq : splitChild? row36647Orientation.signs box36647_12_gram91_run0 0 0 5 6 (75534551577465) false = box36647_12_gram91_left := by decide +kernel

private def box36647_12_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram91_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram91_right : Option (Grid 11) := box36647_12_gram91_rightRows.map Grid.ofRows
private theorem box36647_12_gram91_right_eq : splitChild? row36647Orientation.signs box36647_12_gram91_run0 0 0 5 6 (75534551577465) true = box36647_12_gram91_right := by decide +kernel

private def box36647_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram91_left.bind (run row36647Orientation.signs 4 0x9154a26595646152))).map Grid.toRows)
private def box36647_12_gram92_run0 : Option (Grid 11) := box36647_12_gram92_run0Rows.map Grid.ofRows
private theorem box36647_12_gram92_run0_eq : (box36647_12_gram91_left.bind (run row36647Orientation.signs 4 0x9154a26595646152)) = box36647_12_gram92_run0 := by decide +kernel

private theorem box36647_12_gram92_run : box36647_12_gram91_left.bind (run row36647Orientation.signs 4 0x9154a26595646152) = box36647_12_gram92_run0 :=
  box36647_12_gram92_run0_eq

private def box36647_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram92_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram92_left : Option (Grid 11) := box36647_12_gram92_leftRows.map Grid.ofRows
private theorem box36647_12_gram92_left_eq : splitChild? row36647Orientation.signs box36647_12_gram92_run0 0 0 4 5 (38253123114217) false = box36647_12_gram92_left := by decide +kernel

private def box36647_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram92_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram92_right : Option (Grid 11) := box36647_12_gram92_rightRows.map Grid.ofRows
private theorem box36647_12_gram92_right_eq : splitChild? row36647Orientation.signs box36647_12_gram92_run0 0 0 4 5 (38253123114217) true = box36647_12_gram92_right := by decide +kernel

private def box36647_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram92_left.bind (run row36647Orientation.signs 8 0x725474927254749272547492725474924051502186a492542154a4654265216595644251))).map Grid.toRows)
private def box36647_12_gram93_run0 : Option (Grid 11) := box36647_12_gram93_run0Rows.map Grid.ofRows
private theorem box36647_12_gram93_run0_eq : (box36647_12_gram92_left.bind (run row36647Orientation.signs 8 0x725474927254749272547492725474924051502186a492542154a4654265216595644251)) = box36647_12_gram93_run0 := by decide +kernel

private def box36647_12_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram93_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749240515021))).map Grid.toRows)
private def box36647_12_gram93_run8 : Option (Grid 11) := box36647_12_gram93_run8Rows.map Grid.ofRows
private theorem box36647_12_gram93_run8_eq : (box36647_12_gram93_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474927254749240515021)) = box36647_12_gram93_run8 := by decide +kernel

private def box36647_12_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram93_run8.bind (run row36647Orientation.signs 2 0x72547492))).map Grid.toRows)
private def box36647_12_gram93_run16 : Option (Grid 11) := box36647_12_gram93_run16Rows.map Grid.ofRows
private theorem box36647_12_gram93_run16_eq : (box36647_12_gram93_run8.bind (run row36647Orientation.signs 2 0x72547492)) = box36647_12_gram93_run16 := by decide +kernel

private theorem box36647_12_gram93_run : box36647_12_gram92_left.bind (run row36647Orientation.signs 18 0x725474927254749272547492725474924051502186a492542154a4654265216595644251) = box36647_12_gram93_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x725474927254749272547492725474924051502186a492542154a4654265216595644251 box36647_12_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x7254749272547492725474927254749240515021 box36647_12_gram93_run8_eq (box36647_12_gram93_run16_eq))

private def box36647_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram93_run16 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram93_left : Option (Grid 11) := box36647_12_gram93_leftRows.map Grid.ofRows
private theorem box36647_12_gram93_left_eq : splitChild? row36647Orientation.signs box36647_12_gram93_run16 0 0 4 6 (-162524551325044) false = box36647_12_gram93_left := by decide +kernel

private def box36647_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram93_run16 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram93_right : Option (Grid 11) := box36647_12_gram93_rightRows.map Grid.ofRows
private theorem box36647_12_gram93_right_eq : splitChild? row36647Orientation.signs box36647_12_gram93_run16 0 0 4 6 (-162524551325044) true = box36647_12_gram93_right := by decide +kernel

private def box36647_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram93_left.bind (run row36647Orientation.signs 8 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4a9649864856492549154a46586949564))).map Grid.toRows)
private def box36647_12_gram94_run0 : Option (Grid 11) := box36647_12_gram94_run0Rows.map Grid.ofRows
private theorem box36647_12_gram94_run0_eq : (box36647_12_gram93_left.bind (run row36647Orientation.signs 8 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4a9649864856492549154a46586949564)) = box36647_12_gram94_run0 := by decide +kernel

private def box36647_12_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram94_run0.bind (run row36647Orientation.signs 8 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4))).map Grid.toRows)
private def box36647_12_gram94_run8 : Option (Grid 11) := box36647_12_gram94_run8Rows.map Grid.ofRows
private theorem box36647_12_gram94_run8_eq : (box36647_12_gram94_run0.bind (run row36647Orientation.signs 8 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4)) = box36647_12_gram94_run8 := by decide +kernel

private def box36647_12_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram94_run8.bind (run row36647Orientation.signs 8 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a99864))).map Grid.toRows)
private def box36647_12_gram94_run16 : Option (Grid 11) := box36647_12_gram94_run16Rows.map Grid.ofRows
private theorem box36647_12_gram94_run16_eq : (box36647_12_gram94_run8.bind (run row36647Orientation.signs 8 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a99864)) = box36647_12_gram94_run16 := by decide +kernel

private def box36647_12_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram94_run16.bind (run row36647Orientation.signs 8 0x7210708380738072704171547083749280929072407272547083))).map Grid.toRows)
private def box36647_12_gram94_run24 : Option (Grid 11) := box36647_12_gram94_run24Rows.map Grid.ofRows
private theorem box36647_12_gram94_run24_eq : (box36647_12_gram94_run16.bind (run row36647Orientation.signs 8 0x7210708380738072704171547083749280929072407272547083)) = box36647_12_gram94_run24 := by decide +kernel

private def box36647_12_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram94_run24.bind (run row36647Orientation.signs 5 0x72107083807380727041))).map Grid.toRows)
private def box36647_12_gram94_run32 : Option (Grid 11) := box36647_12_gram94_run32Rows.map Grid.ofRows
private theorem box36647_12_gram94_run32_eq : (box36647_12_gram94_run24.bind (run row36647Orientation.signs 5 0x72107083807380727041)) = box36647_12_gram94_run32 := by decide +kernel

private theorem box36647_12_gram94_run : box36647_12_gram93_left.bind (run row36647Orientation.signs 37 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4a9649864856492549154a46586949564) = box36647_12_gram94_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4a9649864856492549154a46586949564 box36647_12_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4 box36647_12_gram94_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a99864 box36647_12_gram94_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x7210708380738072704171547083749280929072407272547083 box36647_12_gram94_run24_eq (box36647_12_gram94_run32_eq))))

def box36647_12_gram94 : Tree 11 := .close 37 0x721070838073807270417154708374928092907240727254708382738092874282737492874282a998647254827374928742904182a982a586a4a9649864856492549154a46586949564
private theorem box36647_12_gram94_checked : box36647_12_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram93_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram94_run (by decide +kernel)

private def box36647_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram93_right.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a96498648564916476547254615476927492))).map Grid.toRows)
private def box36647_12_gram95_run0 : Option (Grid 11) := box36647_12_gram95_run0Rows.map Grid.ofRows
private theorem box36647_12_gram95_run0_eq : (box36647_12_gram93_right.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a96498648564916476547254615476927492)) = box36647_12_gram95_run0 := by decide +kernel

private def box36647_12_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram95_run0.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a964))).map Grid.toRows)
private def box36647_12_gram95_run8 : Option (Grid 11) := box36647_12_gram95_run8Rows.map Grid.ofRows
private theorem box36647_12_gram95_run8_eq : (box36647_12_gram95_run0.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a964)) = box36647_12_gram95_run8 := by decide +kernel

private def box36647_12_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram95_run8.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a140515021))).map Grid.toRows)
private def box36647_12_gram95_run16 : Option (Grid 11) := box36647_12_gram95_run16Rows.map Grid.ofRows
private theorem box36647_12_gram95_run16_eq : (box36647_12_gram95_run8.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a140515021)) = box36647_12_gram95_run16 := by decide +kernel

private def box36647_12_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram95_run16.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a96498649264))).map Grid.toRows)
private def box36647_12_gram95_run24 : Option (Grid 11) := box36647_12_gram95_run24Rows.map Grid.ofRows
private theorem box36647_12_gram95_run24_eq : (box36647_12_gram95_run16.bind (run row36647Orientation.signs 8 0x2071702121707120725471547054708374928092984287429041502182a97496a96498649264)) = box36647_12_gram95_run24 := by decide +kernel

private def box36647_12_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram95_run24.bind (run row36647Orientation.signs 8 0x20717021217071207254715470547083749280929842))).map Grid.toRows)
private def box36647_12_gram95_run32 : Option (Grid 11) := box36647_12_gram95_run32Rows.map Grid.ofRows
private theorem box36647_12_gram95_run32_eq : (box36647_12_gram95_run24.bind (run row36647Orientation.signs 8 0x20717021217071207254715470547083749280929842)) = box36647_12_gram95_run32 := by decide +kernel

private def box36647_12_gram95_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram95_run32.bind (run row36647Orientation.signs 3 0x207170212170))).map Grid.toRows)
private def box36647_12_gram95_run40 : Option (Grid 11) := box36647_12_gram95_run40Rows.map Grid.ofRows
private theorem box36647_12_gram95_run40_eq : (box36647_12_gram95_run32.bind (run row36647Orientation.signs 3 0x207170212170)) = box36647_12_gram95_run40 := by decide +kernel

private theorem box36647_12_gram95_run : box36647_12_gram93_right.bind (run row36647Orientation.signs 43 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a96498648564916476547254615476927492) = box36647_12_gram95_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a96498648564916476547254615476927492 box36647_12_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a964 box36647_12_gram95_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a140515021 box36647_12_gram95_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x2071702121707120725471547054708374928092984287429041502182a97496a96498649264 box36647_12_gram95_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x20717021217071207254715470547083749280929842 box36647_12_gram95_run32_eq (box36647_12_gram95_run40_eq)))))

def box36647_12_gram95 : Tree 11 := .close 43 0x2071702121707120725471547054708374928092984287429041502182a97496a964986492647654725421548273874286a14051502182a9749682a5a465426521658194a96498648564916476547254615476927492
private theorem box36647_12_gram95_checked : box36647_12_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram95_run (by decide +kernel)

def box36647_12_gram93 : Tree 11 := .split 18 0x725474927254749272547492725474924051502186a492542154a4654265216595644251 4 6 (-162524551325044) box36647_12_gram94 box36647_12_gram95
private theorem box36647_12_gram93_checked : box36647_12_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram93_run box36647_12_gram93_left_eq box36647_12_gram93_right_eq box36647_12_gram94_checked box36647_12_gram95_checked

private def box36647_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram92_right.bind (run row36647Orientation.signs 8 0x725474927254749272547492a06260524051502186a492542154a465426595644251))).map Grid.toRows)
private def box36647_12_gram96_run0 : Option (Grid 11) := box36647_12_gram96_run0Rows.map Grid.ofRows
private theorem box36647_12_gram96_run0_eq : (box36647_12_gram92_right.bind (run row36647Orientation.signs 8 0x725474927254749272547492a06260524051502186a492542154a465426595644251)) = box36647_12_gram96_run0 := by decide +kernel

private def box36647_12_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram96_run0.bind (run row36647Orientation.signs 8 0x725474927254749272547492a06260524051))).map Grid.toRows)
private def box36647_12_gram96_run8 : Option (Grid 11) := box36647_12_gram96_run8Rows.map Grid.ofRows
private theorem box36647_12_gram96_run8_eq : (box36647_12_gram96_run0.bind (run row36647Orientation.signs 8 0x725474927254749272547492a06260524051)) = box36647_12_gram96_run8 := by decide +kernel

private def box36647_12_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram96_run8.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_12_gram96_run16 : Option (Grid 11) := box36647_12_gram96_run16Rows.map Grid.ofRows
private theorem box36647_12_gram96_run16_eq : (box36647_12_gram96_run8.bind (run row36647Orientation.signs 1 0x7254)) = box36647_12_gram96_run16 := by decide +kernel

private theorem box36647_12_gram96_run : box36647_12_gram92_right.bind (run row36647Orientation.signs 17 0x725474927254749272547492a06260524051502186a492542154a465426595644251) = box36647_12_gram96_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x725474927254749272547492a06260524051502186a492542154a465426595644251 box36647_12_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x725474927254749272547492a06260524051 box36647_12_gram96_run8_eq (box36647_12_gram96_run16_eq))

private def box36647_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram96_run16 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram96_left : Option (Grid 11) := box36647_12_gram96_leftRows.map Grid.ofRows
private theorem box36647_12_gram96_left_eq : splitChild? row36647Orientation.signs box36647_12_gram96_run16 0 0 4 6 (-162524551325044) false = box36647_12_gram96_left := by decide +kernel

private def box36647_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram96_run16 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram96_right : Option (Grid 11) := box36647_12_gram96_rightRows.map Grid.ofRows
private theorem box36647_12_gram96_right_eq : splitChild? row36647Orientation.signs box36647_12_gram96_run16 0 0 4 6 (-162524551325044) true = box36647_12_gram96_right := by decide +kernel

private def box36647_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram96_left.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a46586a48694a96498649564916472547492))).map Grid.toRows)
private def box36647_12_gram97_run0 : Option (Grid 11) := box36647_12_gram97_run0Rows.map Grid.ofRows
private theorem box36647_12_gram97_run0_eq : (box36647_12_gram96_left.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a46586a48694a96498649564916472547492)) = box36647_12_gram97_run0 := by decide +kernel

private def box36647_12_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram97_run0.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a465))).map Grid.toRows)
private def box36647_12_gram97_run8 : Option (Grid 11) := box36647_12_gram97_run8Rows.map Grid.ofRows
private theorem box36647_12_gram97_run8_eq : (box36647_12_gram97_run0.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a465)) = box36647_12_gram97_run8 := by decide +kernel

private def box36647_12_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram97_run8.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a9649864))).map Grid.toRows)
private def box36647_12_gram97_run16 : Option (Grid 11) := box36647_12_gram97_run16Rows.map Grid.ofRows
private theorem box36647_12_gram97_run16_eq : (box36647_12_gram97_run8.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a9649864)) = box36647_12_gram97_run16 := by decide +kernel

private def box36647_12_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram97_run16.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a7657654725471547083))).map Grid.toRows)
private def box36647_12_gram97_run24 : Option (Grid 11) := box36647_12_gram97_run24Rows.map Grid.ofRows
private theorem box36647_12_gram97_run24_eq : (box36647_12_gram97_run16.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a7657654725471547083)) = box36647_12_gram97_run24 := by decide +kernel

private def box36647_12_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram97_run24.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a7517021))).map Grid.toRows)
private def box36647_12_gram97_run32 : Option (Grid 11) := box36647_12_gram97_run32Rows.map Grid.ofRows
private theorem box36647_12_gram97_run32_eq : (box36647_12_gram97_run24.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492809290724072984287428542a7517021)) = box36647_12_gram97_run32 := by decide +kernel

private def box36647_12_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram97_run32.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492))).map Grid.toRows)
private def box36647_12_gram97_run40 : Option (Grid 11) := box36647_12_gram97_run40Rows.map Grid.ofRows
private theorem box36647_12_gram97_run40_eq : (box36647_12_gram97_run32.bind (run row36647Orientation.signs 8 0x521050a8a098a07550747083408380737492)) = box36647_12_gram97_run40 := by decide +kernel

private def box36647_12_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram97_run40.bind (run row36647Orientation.signs 1 0x5210))).map Grid.toRows)
private def box36647_12_gram97_run48 : Option (Grid 11) := box36647_12_gram97_run48Rows.map Grid.ofRows
private theorem box36647_12_gram97_run48_eq : (box36647_12_gram97_run40.bind (run row36647Orientation.signs 1 0x5210)) = box36647_12_gram97_run48 := by decide +kernel

private theorem box36647_12_gram97_run : box36647_12_gram96_left.bind (run row36647Orientation.signs 49 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a46586a48694a96498649564916472547492) = box36647_12_gram97_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a46586a48694a96498649564916472547492 box36647_12_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a465 box36647_12_gram97_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a9649864 box36647_12_gram97_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a7657654725471547083 box36647_12_gram97_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x521050a8a098a07550747083408380737492809290724072984287428542a7517021 box36647_12_gram97_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x521050a8a098a07550747083408380737492 box36647_12_gram97_run40_eq (box36647_12_gram97_run48_eq))))))

def box36647_12_gram97 : Tree 11 := .close 49 0x521050a8a098a07550747083408380737492809290724072984287428542a751702182a943a8a475a76576547254715470838273749280929842874282a9a96498649264925482738742904182a982a6a46586a48694a96498649564916472547492
private theorem box36647_12_gram97_checked : box36647_12_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram96_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram97_run (by decide +kernel)

private def box36647_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram96_right.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a982a5a2654265a96498648564926491646542))).map Grid.toRows)
private def box36647_12_gram98_run0 : Option (Grid 11) := box36647_12_gram98_run0Rows.map Grid.ofRows
private theorem box36647_12_gram98_run0_eq : (box36647_12_gram96_right.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a982a5a2654265a96498648564926491646542)) = box36647_12_gram98_run0 := by decide +kernel

private def box36647_12_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram98_run0.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a982a5))).map Grid.toRows)
private def box36647_12_gram98_run8 : Option (Grid 11) := box36647_12_gram98_run8Rows.map Grid.ofRows
private theorem box36647_12_gram98_run8_eq : (box36647_12_gram98_run0.bind (run row36647Orientation.signs 8 0x72107254715470838792749280929842904182a982a5)) = box36647_12_gram98_run8 := by decide +kernel

private def box36647_12_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram98_run8.bind (run row36647Orientation.signs 3 0x721072547154))).map Grid.toRows)
private def box36647_12_gram98_run16 : Option (Grid 11) := box36647_12_gram98_run16Rows.map Grid.ofRows
private theorem box36647_12_gram98_run16_eq : (box36647_12_gram98_run8.bind (run row36647Orientation.signs 3 0x721072547154)) = box36647_12_gram98_run16 := by decide +kernel

private theorem box36647_12_gram98_run : box36647_12_gram96_right.bind (run row36647Orientation.signs 19 0x72107254715470838792749280929842904182a982a5a2654265a96498648564926491646542) = box36647_12_gram98_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x72107254715470838792749280929842904182a982a5a2654265a96498648564926491646542 box36647_12_gram98_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x72107254715470838792749280929842904182a982a5 box36647_12_gram98_run8_eq (box36647_12_gram98_run16_eq))

def box36647_12_gram98 : Tree 11 := .close 19 0x72107254715470838792749280929842904182a982a5a2654265a96498648564926491646542
private theorem box36647_12_gram98_checked : box36647_12_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram96_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram98_run (by decide +kernel)

def box36647_12_gram96 : Tree 11 := .split 17 0x725474927254749272547492a06260524051502186a492542154a465426595644251 4 6 (-162524551325044) box36647_12_gram97 box36647_12_gram98
private theorem box36647_12_gram96_checked : box36647_12_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram96_run box36647_12_gram96_left_eq box36647_12_gram96_right_eq box36647_12_gram97_checked box36647_12_gram98_checked

def box36647_12_gram92 : Tree 11 := .split 4 0x9154a26595646152 4 5 (38253123114217) box36647_12_gram93 box36647_12_gram96
private theorem box36647_12_gram92_checked : box36647_12_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram91_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram92_run box36647_12_gram92_left_eq box36647_12_gram92_right_eq box36647_12_gram93_checked box36647_12_gram96_checked

private def box36647_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram91_right.bind (run row36647Orientation.signs 4 0xa265426521656154))).map Grid.toRows)
private def box36647_12_gram99_run0 : Option (Grid 11) := box36647_12_gram99_run0Rows.map Grid.ofRows
private theorem box36647_12_gram99_run0_eq : (box36647_12_gram91_right.bind (run row36647Orientation.signs 4 0xa265426521656154)) = box36647_12_gram99_run0 := by decide +kernel

private theorem box36647_12_gram99_run : box36647_12_gram91_right.bind (run row36647Orientation.signs 4 0xa265426521656154) = box36647_12_gram99_run0 :=
  box36647_12_gram99_run0_eq

private def box36647_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram99_run0 0 0 4 5 (38253123114217) false).map Grid.toRows)
private def box36647_12_gram99_left : Option (Grid 11) := box36647_12_gram99_leftRows.map Grid.ofRows
private theorem box36647_12_gram99_left_eq : splitChild? row36647Orientation.signs box36647_12_gram99_run0 0 0 4 5 (38253123114217) false = box36647_12_gram99_left := by decide +kernel

private def box36647_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram99_run0 0 0 4 5 (38253123114217) true).map Grid.toRows)
private def box36647_12_gram99_right : Option (Grid 11) := box36647_12_gram99_rightRows.map Grid.ofRows
private theorem box36647_12_gram99_right_eq : splitChild? row36647Orientation.signs box36647_12_gram99_run0 0 0 4 5 (38253123114217) true = box36647_12_gram99_right := by decide +kernel

private def box36647_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram99_left.bind (run row36647Orientation.signs 8 0x72547492a0529254405150217495a4654265956421544251))).map Grid.toRows)
private def box36647_12_gram100_run0 : Option (Grid 11) := box36647_12_gram100_run0Rows.map Grid.ofRows
private theorem box36647_12_gram100_run0_eq : (box36647_12_gram99_left.bind (run row36647Orientation.signs 8 0x72547492a0529254405150217495a4654265956421544251)) = box36647_12_gram100_run0 := by decide +kernel

private def box36647_12_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram100_run0.bind (run row36647Orientation.signs 4 0x72547492a0529254))).map Grid.toRows)
private def box36647_12_gram100_run8 : Option (Grid 11) := box36647_12_gram100_run8Rows.map Grid.ofRows
private theorem box36647_12_gram100_run8_eq : (box36647_12_gram100_run0.bind (run row36647Orientation.signs 4 0x72547492a0529254)) = box36647_12_gram100_run8 := by decide +kernel

private theorem box36647_12_gram100_run : box36647_12_gram99_left.bind (run row36647Orientation.signs 12 0x72547492a0529254405150217495a4654265956421544251) = box36647_12_gram100_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x72547492a0529254405150217495a4654265956421544251 box36647_12_gram100_run0_eq (box36647_12_gram100_run8_eq)

private def box36647_12_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram100_run8 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram100_left : Option (Grid 11) := box36647_12_gram100_leftRows.map Grid.ofRows
private theorem box36647_12_gram100_left_eq : splitChild? row36647Orientation.signs box36647_12_gram100_run8 0 0 4 6 (-162524551325044) false = box36647_12_gram100_left := by decide +kernel

private def box36647_12_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram100_run8 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram100_right : Option (Grid 11) := box36647_12_gram100_rightRows.map Grid.ofRows
private theorem box36647_12_gram100_right_eq : splitChild? row36647Orientation.signs box36647_12_gram100_run8 0 0 4 6 (-162524551325044) true = box36647_12_gram100_right := by decide +kernel

private def box36647_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram100_left.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4a9648564925472547495a46586949564))).map Grid.toRows)
private def box36647_12_gram101_run0 : Option (Grid 11) := box36647_12_gram101_run0Rows.map Grid.ofRows
private theorem box36647_12_gram101_run0_eq : (box36647_12_gram100_left.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4a9648564925472547495a46586949564)) = box36647_12_gram101_run0 := by decide +kernel

private def box36647_12_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram101_run0.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4))).map Grid.toRows)
private def box36647_12_gram101_run8 : Option (Grid 11) := box36647_12_gram101_run8Rows.map Grid.ofRows
private theorem box36647_12_gram101_run8_eq : (box36647_12_gram101_run0.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4)) = box36647_12_gram101_run8 := by decide +kernel

private def box36647_12_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram101_run8.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a83284725482737492437287427254827374928742))).map Grid.toRows)
private def box36647_12_gram101_run16 : Option (Grid 11) := box36647_12_gram101_run16Rows.map Grid.ofRows
private theorem box36647_12_gram101_run16_eq : (box36647_12_gram101_run8.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a83284725482737492437287427254827374928742)) = box36647_12_gram101_run16 := by decide +kernel

private def box36647_12_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram101_run16.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a832847254))).map Grid.toRows)
private def box36647_12_gram101_run24 : Option (Grid 11) := box36647_12_gram101_run24Rows.map Grid.ofRows
private theorem box36647_12_gram101_run24_eq : (box36647_12_gram101_run16.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a832847254)) = box36647_12_gram101_run24 := by decide +kernel

private def box36647_12_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram101_run24.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a532848273))).map Grid.toRows)
private def box36647_12_gram101_run32 : Option (Grid 11) := box36647_12_gram101_run32Rows.map Grid.ofRows
private theorem box36647_12_gram101_run32_eq : (box36647_12_gram101_run24.bind (run row36647Orientation.signs 8 0x547374924382437253413120321082a9928686a532848273)) = box36647_12_gram101_run32 := by decide +kernel

private def box36647_12_gram101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram101_run32.bind (run row36647Orientation.signs 4 0x5473749243824372))).map Grid.toRows)
private def box36647_12_gram101_run40 : Option (Grid 11) := box36647_12_gram101_run40Rows.map Grid.ofRows
private theorem box36647_12_gram101_run40_eq : (box36647_12_gram101_run32.bind (run row36647Orientation.signs 4 0x5473749243824372)) = box36647_12_gram101_run40 := by decide +kernel

private theorem box36647_12_gram101_run : box36647_12_gram100_left.bind (run row36647Orientation.signs 44 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4a9648564925472547495a46586949564) = box36647_12_gram101_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4a9648564925472547495a46586949564 box36647_12_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4 box36647_12_gram101_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a83284725482737492437287427254827374928742 box36647_12_gram101_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a832847254 box36647_12_gram101_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x547374924382437253413120321082a9928686a532848273 box36647_12_gram101_run32_eq (box36647_12_gram101_run40_eq)))))

def box36647_12_gram101 : Tree 11 := .close 44 0x547374924382437253413120321082a9928686a5328482734382437287428542312043a8328472548273749243728742725482737492874282a9986482547254749285a682a686a4a9648564925472547495a46586949564
private theorem box36647_12_gram101_checked : box36647_12_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram100_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram101_run (by decide +kernel)

private def box36647_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram100_right.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194a9649864916472546154749261526542))).map Grid.toRows)
private def box36647_12_gram102_run0 : Option (Grid 11) := box36647_12_gram102_run0Rows.map Grid.ofRows
private theorem box36647_12_gram102_run0_eq : (box36647_12_gram100_right.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194a9649864916472546154749261526542)) = box36647_12_gram102_run0 := by decide +kernel

private def box36647_12_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram102_run0.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194))).map Grid.toRows)
private def box36647_12_gram102_run8 : Option (Grid 11) := box36647_12_gram102_run8Rows.map Grid.ofRows
private theorem box36647_12_gram102_run8_eq : (box36647_12_gram102_run0.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194)) = box36647_12_gram102_run8 := by decide +kernel

private def box36647_12_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram102_run8.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a1925140519541))).map Grid.toRows)
private def box36647_12_gram102_run16 : Option (Grid 11) := box36647_12_gram102_run16Rows.map Grid.ofRows
private theorem box36647_12_gram102_run16_eq : (box36647_12_gram102_run8.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a1925140519541)) = box36647_12_gram102_run16 := by decide +kernel

private def box36647_12_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram102_run16.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a452))).map Grid.toRows)
private def box36647_12_gram102_run24 : Option (Grid 11) := box36647_12_gram102_run24Rows.map Grid.ofRows
private theorem box36647_12_gram102_run24_eq : (box36647_12_gram102_run16.bind (run row36647Orientation.signs 8 0x9382937298428290327082a980a9a265a96498649264725470547492a452)) = box36647_12_gram102_run24 := by decide +kernel

private def box36647_12_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram102_run24.bind (run row36647Orientation.signs 7 0x9382937298428290327082a980a9))).map Grid.toRows)
private def box36647_12_gram102_run32 : Option (Grid 11) := box36647_12_gram102_run32Rows.map Grid.ofRows
private theorem box36647_12_gram102_run32_eq : (box36647_12_gram102_run24.bind (run row36647Orientation.signs 7 0x9382937298428290327082a980a9)) = box36647_12_gram102_run32 := by decide +kernel

private theorem box36647_12_gram102_run : box36647_12_gram100_right.bind (run row36647Orientation.signs 39 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194a9649864916472546154749261526542) = box36647_12_gram102_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194a9649864916472546154749261526542 box36647_12_gram102_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194 box36647_12_gram102_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a1925140519541 box36647_12_gram102_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x9382937298428290327082a980a9a265a96498649264725470547492a452 box36647_12_gram102_run24_eq (box36647_12_gram102_run32_eq))))

def box36647_12_gram102 : Tree 11 := .close 39 0x9382937298428290327082a980a9a265a96498649264725470547492a4526452a052654286a190a19251405195419041a021502121a6a2654265a1658194a9649864916472546154749261526542
private theorem box36647_12_gram102_checked : box36647_12_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram102_run (by decide +kernel)

def box36647_12_gram100 : Tree 11 := .split 12 0x72547492a0529254405150217495a4654265956421544251 4 6 (-162524551325044) box36647_12_gram101 box36647_12_gram102
private theorem box36647_12_gram100_checked : box36647_12_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram99_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram100_run box36647_12_gram100_left_eq box36647_12_gram100_right_eq box36647_12_gram101_checked box36647_12_gram102_checked

private def box36647_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram99_right.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864956491646154a4526452615265424251))).map Grid.toRows)
private def box36647_12_gram103_run0 : Option (Grid 11) := box36647_12_gram103_run0Rows.map Grid.ofRows
private theorem box36647_12_gram103_run0_eq : (box36647_12_gram99_right.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864956491646154a4526452615265424251)) = box36647_12_gram103_run0 := by decide +kernel

private def box36647_12_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram103_run0.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864))).map Grid.toRows)
private def box36647_12_gram103_run8 : Option (Grid 11) := box36647_12_gram103_run8Rows.map Grid.ofRows
private theorem box36647_12_gram103_run8_eq : (box36647_12_gram103_run0.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864)) = box36647_12_gram103_run8 := by decide +kernel

private def box36647_12_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram103_run8.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a192514051954165415021))).map Grid.toRows)
private def box36647_12_gram103_run16 : Option (Grid 11) := box36647_12_gram103_run16Rows.map Grid.ofRows
private theorem box36647_12_gram103_run16_eq : (box36647_12_gram103_run8.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a192514051954165415021)) = box36647_12_gram103_run16 := by decide +kernel

private def box36647_12_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram103_run16.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492))).map Grid.toRows)
private def box36647_12_gram103_run24 : Option (Grid 11) := box36647_12_gram103_run24Rows.map Grid.ofRows
private theorem box36647_12_gram103_run24_eq : (box36647_12_gram103_run16.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492)) = box36647_12_gram103_run24 := by decide +kernel

private def box36647_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram103_run24.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265))).map Grid.toRows)
private def box36647_12_gram103_run32 : Option (Grid 11) := box36647_12_gram103_run32Rows.map Grid.ofRows
private theorem box36647_12_gram103_run32_eq : (box36647_12_gram103_run24.bind (run row36647Orientation.signs 8 0x8073874387927492439280927092438293729842904182a943a8a265)) = box36647_12_gram103_run32 := by decide +kernel

private def box36647_12_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram103_run32.bind (run row36647Orientation.signs 6 0x807387438792749243928092))).map Grid.toRows)
private def box36647_12_gram103_run40 : Option (Grid 11) := box36647_12_gram103_run40Rows.map Grid.ofRows
private theorem box36647_12_gram103_run40_eq : (box36647_12_gram103_run32.bind (run row36647Orientation.signs 6 0x807387438792749243928092)) = box36647_12_gram103_run40 := by decide +kernel

private theorem box36647_12_gram103_run : box36647_12_gram99_right.bind (run row36647Orientation.signs 46 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864956491646154a4526452615265424251) = box36647_12_gram103_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864956491646154a4526452615265424251 box36647_12_gram103_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864 box36647_12_gram103_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a192514051954165415021 box36647_12_gram103_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492 box36647_12_gram103_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x8073874387927492439280927092438293729842904182a943a8a265 box36647_12_gram103_run32_eq (box36647_12_gram103_run40_eq)))))

def box36647_12_gram103 : Tree 11 := .close 46 0x8073874387927492439280927092438293729842904182a943a8a265a9649864926491649254725491547492a452645286a19251405195416541502121a6a2654265a16586a4869481949864956491646154a4526452615265424251
private theorem box36647_12_gram103_checked : box36647_12_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram103_run (by decide +kernel)

def box36647_12_gram99 : Tree 11 := .split 4 0xa265426521656154 4 5 (38253123114217) box36647_12_gram100 box36647_12_gram103
private theorem box36647_12_gram99_checked : box36647_12_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram91_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram99_run box36647_12_gram99_left_eq box36647_12_gram99_right_eq box36647_12_gram100_checked box36647_12_gram103_checked

def box36647_12_gram91 : Tree 11 := .split 5 0xa452425142a621a66194 5 6 (75534551577465) box36647_12_gram92 box36647_12_gram99
theorem box36647_12_gram91_checked : box36647_12_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram57_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram91_run box36647_12_gram91_left_eq box36647_12_gram91_right_eq box36647_12_gram92_checked box36647_12_gram99_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

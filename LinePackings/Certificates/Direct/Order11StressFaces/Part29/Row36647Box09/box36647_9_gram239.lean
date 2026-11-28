module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_9_gram239_run : box36647_9_gram217_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram217_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram217_right

private def box36647_9_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram217_right 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram239_left : Option (Grid 11) := box36647_9_gram239_leftRows.map Grid.ofRows
private theorem box36647_9_gram239_left_eq : splitChild? row36647Orientation.signs box36647_9_gram217_right 0 0 4 6 (-173368048372835) false = box36647_9_gram239_left := by decide +kernel

private def box36647_9_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram217_right 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram239_right : Option (Grid 11) := box36647_9_gram239_rightRows.map Grid.ofRows
private theorem box36647_9_gram239_right_eq : splitChild? row36647Orientation.signs box36647_9_gram217_right 0 0 4 6 (-173368048372835) true = box36647_9_gram239_right := by decide +kernel

private def box36647_9_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram239_left.bind (run row36647Orientation.signs 4 0x82a642a6a4968694))).map Grid.toRows)
private def box36647_9_gram240_run0 : Option (Grid 11) := box36647_9_gram240_run0Rows.map Grid.ofRows
private theorem box36647_9_gram240_run0_eq : (box36647_9_gram239_left.bind (run row36647Orientation.signs 4 0x82a642a6a4968694)) = box36647_9_gram240_run0 := by decide +kernel

private theorem box36647_9_gram240_run : box36647_9_gram239_left.bind (run row36647Orientation.signs 4 0x82a642a6a4968694) = box36647_9_gram240_run0 :=
  box36647_9_gram240_run0_eq

private def box36647_9_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram240_run0 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram240_left : Option (Grid 11) := box36647_9_gram240_leftRows.map Grid.ofRows
private theorem box36647_9_gram240_left_eq : splitChild? row36647Orientation.signs box36647_9_gram240_run0 0 0 4 5 (35052199176743) false = box36647_9_gram240_left := by decide +kernel

private def box36647_9_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram240_run0 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram240_right : Option (Grid 11) := box36647_9_gram240_rightRows.map Grid.ofRows
private theorem box36647_9_gram240_right_eq : splitChild? row36647Orientation.signs box36647_9_gram240_run0 0 0 4 5 (35052199176743) true = box36647_9_gram240_right := by decide +kernel

private def box36647_9_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram240_left.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_9_gram241_run0 : Option (Grid 11) := box36647_9_gram241_run0Rows.map Grid.ofRows
private theorem box36647_9_gram241_run0_eq : (box36647_9_gram240_left.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_9_gram241_run0 := by decide +kernel

private theorem box36647_9_gram241_run : box36647_9_gram240_left.bind (run row36647Orientation.signs 2 0x61949154) = box36647_9_gram241_run0 :=
  box36647_9_gram241_run0_eq

private def box36647_9_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram241_run0 0 0 5 6 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram241_left : Option (Grid 11) := box36647_9_gram241_leftRows.map Grid.ofRows
private theorem box36647_9_gram241_left_eq : splitChild? row36647Orientation.signs box36647_9_gram241_run0 0 0 5 6 (135645544046627) false = box36647_9_gram241_left := by decide +kernel

private def box36647_9_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram241_run0 0 0 5 6 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram241_right : Option (Grid 11) := box36647_9_gram241_rightRows.map Grid.ofRows
private theorem box36647_9_gram241_right_eq : splitChild? row36647Orientation.signs box36647_9_gram241_run0 0 0 5 6 (135645544046627) true = box36647_9_gram241_right := by decide +kernel

private def box36647_9_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram241_left.bind (run row36647Orientation.signs 8 0x85a68654615461526052502185a686542154a052425185a6216586a461949154615221a6a465a26542659564))).map Grid.toRows)
private def box36647_9_gram242_run0 : Option (Grid 11) := box36647_9_gram242_run0Rows.map Grid.ofRows
private theorem box36647_9_gram242_run0_eq : (box36647_9_gram241_left.bind (run row36647Orientation.signs 8 0x85a68654615461526052502185a686542154a052425185a6216586a461949154615221a6a465a26542659564)) = box36647_9_gram242_run0 := by decide +kernel

private def box36647_9_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram242_run0.bind (run row36647Orientation.signs 8 0x85a68654615461526052502185a686542154a052425185a6216586a4))).map Grid.toRows)
private def box36647_9_gram242_run8 : Option (Grid 11) := box36647_9_gram242_run8Rows.map Grid.ofRows
private theorem box36647_9_gram242_run8_eq : (box36647_9_gram242_run0.bind (run row36647Orientation.signs 8 0x85a68654615461526052502185a686542154a052425185a6216586a4)) = box36647_9_gram242_run8 := by decide +kernel

private def box36647_9_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram242_run8.bind (run row36647Orientation.signs 6 0x85a686546154615260525021))).map Grid.toRows)
private def box36647_9_gram242_run16 : Option (Grid 11) := box36647_9_gram242_run16Rows.map Grid.ofRows
private theorem box36647_9_gram242_run16_eq : (box36647_9_gram242_run8.bind (run row36647Orientation.signs 6 0x85a686546154615260525021)) = box36647_9_gram242_run16 := by decide +kernel

private theorem box36647_9_gram242_run : box36647_9_gram241_left.bind (run row36647Orientation.signs 22 0x85a68654615461526052502185a686542154a052425185a6216586a461949154615221a6a465a26542659564) = box36647_9_gram242_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a68654615461526052502185a686542154a052425185a6216586a461949154615221a6a465a26542659564 box36647_9_gram242_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a68654615461526052502185a686542154a052425185a6216586a4 box36647_9_gram242_run8_eq (box36647_9_gram242_run16_eq))

private def box36647_9_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram242_run16 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram242_left : Option (Grid 11) := box36647_9_gram242_leftRows.map Grid.ofRows
private theorem box36647_9_gram242_left_eq : splitChild? row36647Orientation.signs box36647_9_gram242_run16 0 0 4 6 (-185942216481570) false = box36647_9_gram242_left := by decide +kernel

private def box36647_9_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram242_run16 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram242_right : Option (Grid 11) := box36647_9_gram242_rightRows.map Grid.ofRows
private theorem box36647_9_gram242_right_eq : splitChild? row36647Orientation.signs box36647_9_gram242_run16 0 0 4 6 (-185942216481570) true = box36647_9_gram242_right := by decide +kernel

private def box36647_9_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram242_left.bind (run row36647Orientation.signs 8 0x542040a84085508450424081a0618041812085a682a68065865460525061405185a681a6a16586948654))).map Grid.toRows)
private def box36647_9_gram243_run0 : Option (Grid 11) := box36647_9_gram243_run0Rows.map Grid.ofRows
private theorem box36647_9_gram243_run0_eq : (box36647_9_gram242_left.bind (run row36647Orientation.signs 8 0x542040a84085508450424081a0618041812085a682a68065865460525061405185a681a6a16586948654)) = box36647_9_gram243_run0 := by decide +kernel

private def box36647_9_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram243_run0.bind (run row36647Orientation.signs 8 0x542040a84085508450424081a0618041812085a682a680658654))).map Grid.toRows)
private def box36647_9_gram243_run8 : Option (Grid 11) := box36647_9_gram243_run8Rows.map Grid.ofRows
private theorem box36647_9_gram243_run8_eq : (box36647_9_gram243_run0.bind (run row36647Orientation.signs 8 0x542040a84085508450424081a0618041812085a682a680658654)) = box36647_9_gram243_run8 := by decide +kernel

private def box36647_9_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram243_run8.bind (run row36647Orientation.signs 5 0x542040a8408550845042))).map Grid.toRows)
private def box36647_9_gram243_run16 : Option (Grid 11) := box36647_9_gram243_run16Rows.map Grid.ofRows
private theorem box36647_9_gram243_run16_eq : (box36647_9_gram243_run8.bind (run row36647Orientation.signs 5 0x542040a8408550845042)) = box36647_9_gram243_run16 := by decide +kernel

private theorem box36647_9_gram243_run : box36647_9_gram242_left.bind (run row36647Orientation.signs 21 0x542040a84085508450424081a0618041812085a682a68065865460525061405185a681a6a16586948654) = box36647_9_gram243_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x542040a84085508450424081a0618041812085a682a68065865460525061405185a681a6a16586948654 box36647_9_gram243_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x542040a84085508450424081a0618041812085a682a680658654 box36647_9_gram243_run8_eq (box36647_9_gram243_run16_eq))

def box36647_9_gram243 : Tree 11 := .close 21 0x542040a84085508450424081a0618041812085a682a68065865460525061405185a681a6a16586948654
private theorem box36647_9_gram243_checked : box36647_9_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram242_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram243_run (by decide +kernel)

private def box36647_9_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram242_right.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a16521658065819498649564916486546154605250614051))).map Grid.toRows)
private def box36647_9_gram244_run0 : Option (Grid 11) := box36647_9_gram244_run0Rows.map Grid.ofRows
private theorem box36647_9_gram244_run0_eq : (box36647_9_gram242_right.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a16521658065819498649564916486546154605250614051)) = box36647_9_gram244_run0 := by decide +kernel

private def box36647_9_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram244_run0.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a165216580658194))).map Grid.toRows)
private def box36647_9_gram244_run8 : Option (Grid 11) := box36647_9_gram244_run8Rows.map Grid.ofRows
private theorem box36647_9_gram244_run8_eq : (box36647_9_gram244_run0.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a165216580658194)) = box36647_9_gram244_run8 := by decide +kernel

private def box36647_9_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram244_run8.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a6))).map Grid.toRows)
private def box36647_9_gram244_run16 : Option (Grid 11) := box36647_9_gram244_run16Rows.map Grid.ofRows
private theorem box36647_9_gram244_run16_eq : (box36647_9_gram244_run8.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a6)) = box36647_9_gram244_run16 := by decide +kernel

private def box36647_9_gram244_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram244_run16.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a1))).map Grid.toRows)
private def box36647_9_gram244_run24 : Option (Grid 11) := box36647_9_gram244_run24Rows.map Grid.ofRows
private theorem box36647_9_gram244_run24_eq : (box36647_9_gram244_run16.bind (run row36647Orientation.signs 8 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a1)) = box36647_9_gram244_run24 := by decide +kernel

private def box36647_9_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram244_run24.bind (run row36647Orientation.signs 6 0x821080a990a8a09882a6a986))).map Grid.toRows)
private def box36647_9_gram244_run32 : Option (Grid 11) := box36647_9_gram244_run32Rows.map Grid.ofRows
private theorem box36647_9_gram244_run32_eq : (box36647_9_gram244_run24.bind (run row36647Orientation.signs 6 0x821080a990a8a09882a6a986)) = box36647_9_gram244_run32 := by decide +kernel

private theorem box36647_9_gram244_run : box36647_9_gram242_right.bind (run row36647Orientation.signs 38 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a16521658065819498649564916486546154605250614051) = box36647_9_gram244_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a16521658065819498649564916486546154605250614051 box36647_9_gram244_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a165216580658194 box36647_9_gram244_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a6 box36647_9_gram244_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a1 box36647_9_gram244_run24_eq (box36647_9_gram244_run32_eq))))

def box36647_9_gram244 : Tree 11 := .close 38 0x821080a990a8a09882a6a98686a590858065a0849854854286a190a14081a0619041804150218610821085a682a681a6a4654265a16521658065819498649564916486546154605250614051
private theorem box36647_9_gram244_checked : box36647_9_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram242_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram244_run (by decide +kernel)

def box36647_9_gram242 : Tree 11 := .split 22 0x85a68654615461526052502185a686542154a052425185a6216586a461949154615221a6a465a26542659564 4 6 (-185942216481570) box36647_9_gram243 box36647_9_gram244
private theorem box36647_9_gram242_checked : box36647_9_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram241_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram242_run box36647_9_gram242_left_eq box36647_9_gram242_right_eq box36647_9_gram243_checked box36647_9_gram244_checked

private def box36647_9_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram241_right.bind (run row36647Orientation.signs 8 0x425121656152a05221a6619491549276a26542659564))).map Grid.toRows)
private def box36647_9_gram245_run0 : Option (Grid 11) := box36647_9_gram245_run0Rows.map Grid.ofRows
private theorem box36647_9_gram245_run0_eq : (box36647_9_gram241_right.bind (run row36647Orientation.signs 8 0x425121656152a05221a6619491549276a26542659564)) = box36647_9_gram245_run0 := by decide +kernel

private def box36647_9_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram245_run0.bind (run row36647Orientation.signs 3 0x425121656152))).map Grid.toRows)
private def box36647_9_gram245_run8 : Option (Grid 11) := box36647_9_gram245_run8Rows.map Grid.ofRows
private theorem box36647_9_gram245_run8_eq : (box36647_9_gram245_run0.bind (run row36647Orientation.signs 3 0x425121656152)) = box36647_9_gram245_run8 := by decide +kernel

private theorem box36647_9_gram245_run : box36647_9_gram241_right.bind (run row36647Orientation.signs 11 0x425121656152a05221a6619491549276a26542659564) = box36647_9_gram245_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121656152a05221a6619491549276a26542659564 box36647_9_gram245_run0_eq (box36647_9_gram245_run8_eq)

private def box36647_9_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram245_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram245_left : Option (Grid 11) := box36647_9_gram245_leftRows.map Grid.ofRows
private theorem box36647_9_gram245_left_eq : splitChild? row36647Orientation.signs box36647_9_gram245_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram245_left := by decide +kernel

private def box36647_9_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram245_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram245_right : Option (Grid 11) := box36647_9_gram245_rightRows.map Grid.ofRows
private theorem box36647_9_gram245_right_eq : splitChild? row36647Orientation.signs box36647_9_gram245_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram245_right := by decide +kernel

private def box36647_9_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram245_left.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964915421546152a4652165869461949564))).map Grid.toRows)
private def box36647_9_gram246_run0 : Option (Grid 11) := box36647_9_gram246_run0Rows.map Grid.ofRows
private theorem box36647_9_gram246_run0_eq : (box36647_9_gram245_left.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964915421546152a4652165869461949564)) = box36647_9_gram246_run0 := by decide +kernel

private def box36647_9_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram246_run0.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964))).map Grid.toRows)
private def box36647_9_gram246_run8 : Option (Grid 11) := box36647_9_gram246_run8Rows.map Grid.ofRows
private theorem box36647_9_gram246_run8_eq : (box36647_9_gram246_run0.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964)) = box36647_9_gram246_run8 := by decide +kernel

private def box36647_9_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram246_run8.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654))).map Grid.toRows)
private def box36647_9_gram246_run16 : Option (Grid 11) := box36647_9_gram246_run16Rows.map Grid.ofRows
private theorem box36647_9_gram246_run16_eq : (box36647_9_gram246_run8.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654)) = box36647_9_gram246_run16 := by decide +kernel

private def box36647_9_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram246_run16.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052))).map Grid.toRows)
private def box36647_9_gram246_run24 : Option (Grid 11) := box36647_9_gram246_run24Rows.map Grid.ofRows
private theorem box36647_9_gram246_run24_eq : (box36647_9_gram246_run16.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052)) = box36647_9_gram246_run24 := by decide +kernel

private def box36647_9_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram246_run24.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a6508498548654408150618041))).map Grid.toRows)
private def box36647_9_gram246_run32 : Option (Grid 11) := box36647_9_gram246_run32Rows.map Grid.ofRows
private theorem box36647_9_gram246_run32_eq : (box36647_9_gram246_run24.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a08450846052504240814051812082a985a6508498548654408150618041)) = box36647_9_gram246_run32 := by decide +kernel

private def box36647_9_gram246_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram246_run32.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a084508460525042408140518120))).map Grid.toRows)
private def box36647_9_gram246_run40 : Option (Grid 11) := box36647_9_gram246_run40Rows.map Grid.ofRows
private theorem box36647_9_gram246_run40_eq : (box36647_9_gram246_run32.bind (run row36647Orientation.signs 8 0x40a8a498a06580654065a084508460525042408140518120)) = box36647_9_gram246_run40 := by decide +kernel

private def box36647_9_gram246_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram246_run40.bind (run row36647Orientation.signs 4 0x40a8a498a0658065))).map Grid.toRows)
private def box36647_9_gram246_run48 : Option (Grid 11) := box36647_9_gram246_run48Rows.map Grid.ofRows
private theorem box36647_9_gram246_run48_eq : (box36647_9_gram246_run40.bind (run row36647Orientation.signs 4 0x40a8a498a0658065)) = box36647_9_gram246_run48 := by decide +kernel

private theorem box36647_9_gram246_run : box36647_9_gram245_left.bind (run row36647Orientation.signs 52 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964915421546152a4652165869461949564) = box36647_9_gram246_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964915421546152a4652165869461949564 box36647_9_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964 box36647_9_gram246_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654 box36647_9_gram246_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052 box36647_9_gram246_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a498a06580654065a08450846052504240814051812082a985a6508498548654408150618041 box36647_9_gram246_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a498a06580654065a084508460525042408140518120 box36647_9_gram246_run40_eq (box36647_9_gram246_run48_eq))))))

def box36647_9_gram246 : Tree 11 := .close 52 0x40a8a498a06580654065a08450846052504240814051812082a985a65084985486544081506180418120821082a985a68065985486546052a96150614051502185a681a6a1658654615461526052506185a686a46194a964915421546152a4652165869461949564
private theorem box36647_9_gram246_checked : box36647_9_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram245_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram246_run (by decide +kernel)

private def box36647_9_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram245_right.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a45261527495a465426521656194a9649564))).map Grid.toRows)
private def box36647_9_gram247_run0 : Option (Grid 11) := box36647_9_gram247_run0Rows.map Grid.ofRows
private theorem box36647_9_gram247_run0_eq : (box36647_9_gram245_right.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a45261527495a465426521656194a9649564)) = box36647_9_gram247_run0 := by decide +kernel

private def box36647_9_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram247_run0.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a452))).map Grid.toRows)
private def box36647_9_gram247_run8 : Option (Grid 11) := box36647_9_gram247_run8Rows.map Grid.ofRows
private theorem box36647_9_gram247_run8_eq : (box36647_9_gram247_run0.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a452)) = box36647_9_gram247_run8 := by decide +kernel

private def box36647_9_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram247_run8.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a6))).map Grid.toRows)
private def box36647_9_gram247_run16 : Option (Grid 11) := box36647_9_gram247_run16Rows.map Grid.ofRows
private theorem box36647_9_gram247_run16_eq : (box36647_9_gram247_run8.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a6)) = box36647_9_gram247_run16 := by decide +kernel

private def box36647_9_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram247_run16.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a680659854))).map Grid.toRows)
private def box36647_9_gram247_run24 : Option (Grid 11) := box36647_9_gram247_run24Rows.map Grid.ofRows
private theorem box36647_9_gram247_run24_eq : (box36647_9_gram247_run16.bind (run row36647Orientation.signs 8 0x40a84085a08450848542504240818120821082a985a681a680659854)) = box36647_9_gram247_run24 := by decide +kernel

private def box36647_9_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram247_run24.bind (run row36647Orientation.signs 6 0x40a84085a084508485425042))).map Grid.toRows)
private def box36647_9_gram247_run32 : Option (Grid 11) := box36647_9_gram247_run32Rows.map Grid.ofRows
private theorem box36647_9_gram247_run32_eq : (box36647_9_gram247_run24.bind (run row36647Orientation.signs 6 0x40a84085a084508485425042)) = box36647_9_gram247_run32 := by decide +kernel

private theorem box36647_9_gram247_run : box36647_9_gram245_right.bind (run row36647Orientation.signs 38 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a45261527495a465426521656194a9649564) = box36647_9_gram247_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a45261527495a465426521656194a9649564 box36647_9_gram247_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a452 box36647_9_gram247_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a6 box36647_9_gram247_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a08450848542504240818120821082a985a681a680659854 box36647_9_gram247_run24_eq (box36647_9_gram247_run32_eq))))

def box36647_9_gram247 : Tree 11 := .close 38 0x40a84085a08450848542504240818120821082a985a681a68065985486546052a96150614051a021502185a69276a16586a46194765491542154a45261527495a465426521656194a9649564
private theorem box36647_9_gram247_checked : box36647_9_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram245_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram247_run (by decide +kernel)

def box36647_9_gram245 : Tree 11 := .split 11 0x425121656152a05221a6619491549276a26542659564 4 6 (-185942216481570) box36647_9_gram246 box36647_9_gram247
private theorem box36647_9_gram245_checked : box36647_9_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram241_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram245_run box36647_9_gram245_left_eq box36647_9_gram245_right_eq box36647_9_gram246_checked box36647_9_gram247_checked

def box36647_9_gram241 : Tree 11 := .split 2 0x61949154 5 6 (135645544046627) box36647_9_gram242 box36647_9_gram245
private theorem box36647_9_gram241_checked : box36647_9_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram240_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram241_run box36647_9_gram241_left_eq box36647_9_gram241_right_eq box36647_9_gram242_checked box36647_9_gram245_checked

private def box36647_9_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram240_right.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_9_gram248_run0 : Option (Grid 11) := box36647_9_gram248_run0Rows.map Grid.ofRows
private theorem box36647_9_gram248_run0_eq : (box36647_9_gram240_right.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_9_gram248_run0 := by decide +kernel

private theorem box36647_9_gram248_run : box36647_9_gram240_right.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_9_gram248_run0 :=
  box36647_9_gram248_run0_eq

private def box36647_9_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram248_run0 0 0 5 6 (135645544046627) false).map Grid.toRows)
private def box36647_9_gram248_left : Option (Grid 11) := box36647_9_gram248_leftRows.map Grid.ofRows
private theorem box36647_9_gram248_left_eq : splitChild? row36647Orientation.signs box36647_9_gram248_run0 0 0 5 6 (135645544046627) false = box36647_9_gram248_left := by decide +kernel

private def box36647_9_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram248_run0 0 0 5 6 (135645544046627) true).map Grid.toRows)
private def box36647_9_gram248_right : Option (Grid 11) := box36647_9_gram248_rightRows.map Grid.ofRows
private theorem box36647_9_gram248_right_eq : splitChild? row36647Orientation.signs box36647_9_gram248_run0 0 0 5 6 (135645544046627) true = box36647_9_gram248_right := by decide +kernel

private def box36647_9_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram248_left.bind (run row36647Orientation.signs 8 0x5021312032102165615461526052502131202154a45242512165615221a6a465a2654265))).map Grid.toRows)
private def box36647_9_gram249_run0 : Option (Grid 11) := box36647_9_gram249_run0Rows.map Grid.ofRows
private theorem box36647_9_gram249_run0_eq : (box36647_9_gram248_left.bind (run row36647Orientation.signs 8 0x5021312032102165615461526052502131202154a45242512165615221a6a465a2654265)) = box36647_9_gram249_run0 := by decide +kernel

private def box36647_9_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram249_run0.bind (run row36647Orientation.signs 8 0x5021312032102165615461526052502131202154))).map Grid.toRows)
private def box36647_9_gram249_run8 : Option (Grid 11) := box36647_9_gram249_run8Rows.map Grid.ofRows
private theorem box36647_9_gram249_run8_eq : (box36647_9_gram249_run0.bind (run row36647Orientation.signs 8 0x5021312032102165615461526052502131202154)) = box36647_9_gram249_run8 := by decide +kernel

private def box36647_9_gram249_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram249_run8.bind (run row36647Orientation.signs 2 0x50213120))).map Grid.toRows)
private def box36647_9_gram249_run16 : Option (Grid 11) := box36647_9_gram249_run16Rows.map Grid.ofRows
private theorem box36647_9_gram249_run16_eq : (box36647_9_gram249_run8.bind (run row36647Orientation.signs 2 0x50213120)) = box36647_9_gram249_run16 := by decide +kernel

private theorem box36647_9_gram249_run : box36647_9_gram248_left.bind (run row36647Orientation.signs 18 0x5021312032102165615461526052502131202154a45242512165615221a6a465a2654265) = box36647_9_gram249_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x5021312032102165615461526052502131202154a45242512165615221a6a465a2654265 box36647_9_gram249_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5021312032102165615461526052502131202154 box36647_9_gram249_run8_eq (box36647_9_gram249_run16_eq))

private def box36647_9_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram249_run16 0 0 4 6 (-186049769393837) false).map Grid.toRows)
private def box36647_9_gram249_left : Option (Grid 11) := box36647_9_gram249_leftRows.map Grid.ofRows
private theorem box36647_9_gram249_left_eq : splitChild? row36647Orientation.signs box36647_9_gram249_run16 0 0 4 6 (-186049769393837) false = box36647_9_gram249_left := by decide +kernel

private def box36647_9_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram249_run16 0 0 4 6 (-186049769393837) true).map Grid.toRows)
private def box36647_9_gram249_right : Option (Grid 11) := box36647_9_gram249_rightRows.map Grid.ofRows
private theorem box36647_9_gram249_right_eq : splitChild? row36647Orientation.signs box36647_9_gram249_run16 0 0 4 6 (-186049769393837) true = box36647_9_gram249_right := by decide +kernel

private def box36647_9_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram249_left.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a16586a48694956463546154605250613210))).map Grid.toRows)
private def box36647_9_gram250_run0 : Option (Grid 11) := box36647_9_gram250_run0Rows.map Grid.ofRows
private theorem box36647_9_gram250_run0_eq : (box36647_9_gram249_left.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a16586a48694956463546154605250613210)) = box36647_9_gram250_run0 := by decide +kernel

private def box36647_9_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram250_run0.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a165))).map Grid.toRows)
private def box36647_9_gram250_run8 : Option (Grid 11) := box36647_9_gram250_run8Rows.map Grid.ofRows
private theorem box36647_9_gram250_run8_eq : (box36647_9_gram250_run0.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a165)) = box36647_9_gram250_run8 := by decide +kernel

private def box36647_9_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram250_run8.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a6865491547154))).map Grid.toRows)
private def box36647_9_gram250_run16 : Option (Grid 11) := box36647_9_gram250_run16Rows.map Grid.ofRows
private theorem box36647_9_gram250_run16_eq : (box36647_9_gram250_run8.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a6865491547154)) = box36647_9_gram250_run16 := by decide +kernel

private def box36647_9_gram250_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram250_run16.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a692768654))).map Grid.toRows)
private def box36647_9_gram250_run24 : Option (Grid 11) := box36647_9_gram250_run24Rows.map Grid.ofRows
private theorem box36647_9_gram250_run24_eq : (box36647_9_gram250_run16.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a692768654)) = box36647_9_gram250_run24 := by decide +kernel

private def box36647_9_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram250_run24.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a698548654815440518041))).map Grid.toRows)
private def box36647_9_gram250_run32 : Option (Grid 11) := box36647_9_gram250_run32Rows.map Grid.ofRows
private theorem box36647_9_gram250_run32_eq : (box36647_9_gram250_run24.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a698548654815440518041)) = box36647_9_gram250_run32 := by decide +kernel

private def box36647_9_gram250_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram250_run32.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120))).map Grid.toRows)
private def box36647_9_gram250_run40 : Option (Grid 11) := box36647_9_gram250_run40Rows.map Grid.ofRows
private theorem box36647_9_gram250_run40_eq : (box36647_9_gram250_run32.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120)) = box36647_9_gram250_run40 := by decide +kernel

private def box36647_9_gram250_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram250_run40.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120))).map Grid.toRows)
private def box36647_9_gram250_run48 : Option (Grid 11) := box36647_9_gram250_run48Rows.map Grid.ofRows
private theorem box36647_9_gram250_run48_eq : (box36647_9_gram250_run40.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935443828120)) = box36647_9_gram250_run48 := by decide +kernel

private def box36647_9_gram250_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram250_run48.bind (run row36647Orientation.signs 4 0xa482823032103254))).map Grid.toRows)
private def box36647_9_gram250_run56 : Option (Grid 11) := box36647_9_gram250_run56Rows.map Grid.ofRows
private theorem box36647_9_gram250_run56_eq : (box36647_9_gram250_run48.bind (run row36647Orientation.signs 4 0xa482823032103254)) = box36647_9_gram250_run56 := by decide +kernel

private theorem box36647_9_gram250_run : box36647_9_gram249_left.bind (run row36647Orientation.signs 60 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a16586a48694956463546154605250613210) = box36647_9_gram250_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a16586a48694956463546154605250613210 box36647_9_gram250_run0_eq (run_from_eq row36647Orientation.signs 8 44 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a165 box36647_9_gram250_run8_eq (run_from_eq row36647Orientation.signs 8 36 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a6865491547154 box36647_9_gram250_run16_eq (run_from_eq row36647Orientation.signs 8 28 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a692768654 box36647_9_gram250_run24_eq (run_from_eq row36647Orientation.signs 8 20 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a698548654815440518041 box36647_9_gram250_run32_eq (run_from_eq row36647Orientation.signs 8 12 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120 box36647_9_gram250_run40_eq (run_from_eq row36647Orientation.signs 8 4 0xa48282303210325443823160821053976384935443828120 box36647_9_gram250_run48_eq (box36647_9_gram250_run56_eq)))))))

def box36647_9_gram250 : Tree 11 := .close 60 0xa48282303210325443823160821053976384935443828120821082a9539798548154938280418120821082a985a69854865481544051804185a6865481545061405185a6927686546052a9615061765185a68654915471546052506143a885a681a67495a465a16586a48694956463546154605250613210
private theorem box36647_9_gram250_checked : box36647_9_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram249_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram250_run (by decide +kernel)

private def box36647_9_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram249_right.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_9_gram251_run0 : Option (Grid 11) := box36647_9_gram251_run0Rows.map Grid.ofRows
private theorem box36647_9_gram251_run0_eq : (box36647_9_gram249_right.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_9_gram251_run0 := by decide +kernel

private theorem box36647_9_gram251_run : box36647_9_gram249_right.bind (run row36647Orientation.signs 2 0x65416154) = box36647_9_gram251_run0 :=
  box36647_9_gram251_run0_eq

def box36647_9_gram251 : Tree 11 := .close 2 0x65416154
private theorem box36647_9_gram251_checked : box36647_9_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram249_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram251_run (by decide +kernel)

def box36647_9_gram249 : Tree 11 := .split 18 0x5021312032102165615461526052502131202154a45242512165615221a6a465a2654265 4 6 (-186049769393837) box36647_9_gram250 box36647_9_gram251
private theorem box36647_9_gram249_checked : box36647_9_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram248_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram249_run box36647_9_gram249_left_eq box36647_9_gram249_right_eq box36647_9_gram250_checked box36647_9_gram251_checked

private def box36647_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram248_right.bind (run row36647Orientation.signs 8 0x615221a642656194915442a69276a2659564a0626052))).map Grid.toRows)
private def box36647_9_gram252_run0 : Option (Grid 11) := box36647_9_gram252_run0Rows.map Grid.ofRows
private theorem box36647_9_gram252_run0_eq : (box36647_9_gram248_right.bind (run row36647Orientation.signs 8 0x615221a642656194915442a69276a2659564a0626052)) = box36647_9_gram252_run0 := by decide +kernel

private def box36647_9_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram252_run0.bind (run row36647Orientation.signs 3 0x615221a64265))).map Grid.toRows)
private def box36647_9_gram252_run8 : Option (Grid 11) := box36647_9_gram252_run8Rows.map Grid.ofRows
private theorem box36647_9_gram252_run8_eq : (box36647_9_gram252_run0.bind (run row36647Orientation.signs 3 0x615221a64265)) = box36647_9_gram252_run8 := by decide +kernel

private theorem box36647_9_gram252_run : box36647_9_gram248_right.bind (run row36647Orientation.signs 11 0x615221a642656194915442a69276a2659564a0626052) = box36647_9_gram252_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x615221a642656194915442a69276a2659564a0626052 box36647_9_gram252_run0_eq (box36647_9_gram252_run8_eq)

private def box36647_9_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram252_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram252_left : Option (Grid 11) := box36647_9_gram252_leftRows.map Grid.ofRows
private theorem box36647_9_gram252_left_eq : splitChild? row36647Orientation.signs box36647_9_gram252_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram252_left := by decide +kernel

private def box36647_9_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram252_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram252_right : Option (Grid 11) := box36647_9_gram252_rightRows.map Grid.ofRows
private theorem box36647_9_gram252_right_eq : splitChild? row36647Orientation.signs box36647_9_gram252_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram252_right := by decide +kernel

private def box36647_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram252_left.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a621656194a9649154a465869498649564))).map Grid.toRows)
private def box36647_9_gram253_run0 : Option (Grid 11) := box36647_9_gram253_run0Rows.map Grid.ofRows
private theorem box36647_9_gram253_run0_eq : (box36647_9_gram252_left.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a621656194a9649154a465869498649564)) = box36647_9_gram253_run0 := by decide +kernel

private def box36647_9_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram253_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a6))).map Grid.toRows)
private def box36647_9_gram253_run8 : Option (Grid 11) := box36647_9_gram253_run8Rows.map Grid.ofRows
private theorem box36647_9_gram253_run8_eq : (box36647_9_gram253_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a6)) = box36647_9_gram253_run8 := by decide +kernel

private def box36647_9_gram253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram253_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061))).map Grid.toRows)
private def box36647_9_gram253_run16 : Option (Grid 11) := box36647_9_gram253_run16Rows.map Grid.ofRows
private theorem box36647_9_gram253_run16_eq : (box36647_9_gram253_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061)) = box36647_9_gram253_run16 := by decide +kernel

private def box36647_9_gram253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram253_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041))).map Grid.toRows)
private def box36647_9_gram253_run24 : Option (Grid 11) := box36647_9_gram253_run24Rows.map Grid.ofRows
private theorem box36647_9_gram253_run24_eq : (box36647_9_gram253_run16.bind (run row36647Orientation.signs 8 0x5042504140a8a49840818041812082a980544081a06140518041)) = box36647_9_gram253_run24 := by decide +kernel

private def box36647_9_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram253_run24.bind (run row36647Orientation.signs 5 0x5042504140a8a4984081))).map Grid.toRows)
private def box36647_9_gram253_run32 : Option (Grid 11) := box36647_9_gram253_run32Rows.map Grid.ofRows
private theorem box36647_9_gram253_run32_eq : (box36647_9_gram253_run24.bind (run row36647Orientation.signs 5 0x5042504140a8a4984081)) = box36647_9_gram253_run32 := by decide +kernel

private theorem box36647_9_gram253_run : box36647_9_gram252_left.bind (run row36647Orientation.signs 37 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a621656194a9649154a465869498649564) = box36647_9_gram253_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a621656194a9649154a465869498649564 box36647_9_gram253_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a6 box36647_9_gram253_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061 box36647_9_gram253_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x5042504140a8a49840818041812082a980544081a06140518041 box36647_9_gram253_run24_eq (box36647_9_gram253_run32_eq))))

def box36647_9_gram253 : Tree 11 := .close 37 0x5042504140a8a49840818041812082a980544081a06140518041985481545061405185a96052a9615061a1656154615281a998542154425185a621656194a9649154a465869498649564
private theorem box36647_9_gram253_checked : box36647_9_gram253.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram252_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram253_run (by decide +kernel)

private def box36647_9_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram252_right.bind (run row36647Orientation.signs 8 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a45264526152425142652165619498649564))).map Grid.toRows)
private def box36647_9_gram254_run0 : Option (Grid 11) := box36647_9_gram254_run0Rows.map Grid.ofRows
private theorem box36647_9_gram254_run0_eq : (box36647_9_gram252_right.bind (run row36647Orientation.signs 8 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a45264526152425142652165619498649564)) = box36647_9_gram254_run0 := by decide +kernel

private def box36647_9_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram254_run0.bind (run row36647Orientation.signs 8 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a452))).map Grid.toRows)
private def box36647_9_gram254_run8 : Option (Grid 11) := box36647_9_gram254_run8Rows.map Grid.ofRows
private theorem box36647_9_gram254_run8_eq : (box36647_9_gram254_run0.bind (run row36647Orientation.signs 8 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a452)) = box36647_9_gram254_run8 := by decide +kernel

private def box36647_9_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram254_run8.bind (run row36647Orientation.signs 8 0x40a84081a061804181a9a16598549154615461526052a961506140515021))).map Grid.toRows)
private def box36647_9_gram254_run16 : Option (Grid 11) := box36647_9_gram254_run16Rows.map Grid.ofRows
private theorem box36647_9_gram254_run16_eq : (box36647_9_gram254_run8.bind (run row36647Orientation.signs 8 0x40a84081a061804181a9a16598549154615461526052a961506140515021)) = box36647_9_gram254_run16 := by decide +kernel

private def box36647_9_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram254_run16.bind (run row36647Orientation.signs 7 0x40a84081a061804181a9a1659854))).map Grid.toRows)
private def box36647_9_gram254_run24 : Option (Grid 11) := box36647_9_gram254_run24Rows.map Grid.ofRows
private theorem box36647_9_gram254_run24_eq : (box36647_9_gram254_run16.bind (run row36647Orientation.signs 7 0x40a84081a061804181a9a1659854)) = box36647_9_gram254_run24 := by decide +kernel

private theorem box36647_9_gram254_run : box36647_9_gram252_right.bind (run row36647Orientation.signs 31 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a45264526152425142652165619498649564) = box36647_9_gram254_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a45264526152425142652165619498649564 box36647_9_gram254_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a452 box36647_9_gram254_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a84081a061804181a9a16598549154615461526052a961506140515021 box36647_9_gram254_run16_eq (box36647_9_gram254_run24_eq)))

def box36647_9_gram254 : Tree 11 := .close 31 0x40a84081a061804181a9a16598549154615461526052a96150614051502185a6a16586a46194956491542154a45264526152425142652165619498649564
private theorem box36647_9_gram254_checked : box36647_9_gram254.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram252_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram254_run (by decide +kernel)

def box36647_9_gram252 : Tree 11 := .split 11 0x615221a642656194915442a69276a2659564a0626052 4 6 (-185942216481570) box36647_9_gram253 box36647_9_gram254
private theorem box36647_9_gram252_checked : box36647_9_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram248_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram252_run box36647_9_gram252_left_eq box36647_9_gram252_right_eq box36647_9_gram253_checked box36647_9_gram254_checked

def box36647_9_gram248 : Tree 11 := .split 3 0x619491549564 5 6 (135645544046627) box36647_9_gram249 box36647_9_gram252
private theorem box36647_9_gram248_checked : box36647_9_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram240_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram248_run box36647_9_gram248_left_eq box36647_9_gram248_right_eq box36647_9_gram249_checked box36647_9_gram252_checked

def box36647_9_gram240 : Tree 11 := .split 4 0x82a642a6a4968694 4 5 (35052199176743) box36647_9_gram241 box36647_9_gram248
private theorem box36647_9_gram240_checked : box36647_9_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram239_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram240_run box36647_9_gram240_left_eq box36647_9_gram240_right_eq box36647_9_gram241_checked box36647_9_gram248_checked

private def box36647_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram239_right.bind (run row36647Orientation.signs 8 0x216561949154615221a6619495646452425121a642656194915442a69564))).map Grid.toRows)
private def box36647_9_gram255_run0 : Option (Grid 11) := box36647_9_gram255_run0Rows.map Grid.ofRows
private theorem box36647_9_gram255_run0_eq : (box36647_9_gram239_right.bind (run row36647Orientation.signs 8 0x216561949154615221a6619495646452425121a642656194915442a69564)) = box36647_9_gram255_run0 := by decide +kernel

private def box36647_9_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram255_run0.bind (run row36647Orientation.signs 7 0x216561949154615221a661949564))).map Grid.toRows)
private def box36647_9_gram255_run8 : Option (Grid 11) := box36647_9_gram255_run8Rows.map Grid.ofRows
private theorem box36647_9_gram255_run8_eq : (box36647_9_gram255_run0.bind (run row36647Orientation.signs 7 0x216561949154615221a661949564)) = box36647_9_gram255_run8 := by decide +kernel

private theorem box36647_9_gram255_run : box36647_9_gram239_right.bind (run row36647Orientation.signs 15 0x216561949154615221a6619495646452425121a642656194915442a69564) = box36647_9_gram255_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x216561949154615221a6619495646452425121a642656194915442a69564 box36647_9_gram255_run0_eq (box36647_9_gram255_run8_eq)

private def box36647_9_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram255_run8 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram255_left : Option (Grid 11) := box36647_9_gram255_leftRows.map Grid.ofRows
private theorem box36647_9_gram255_left_eq : splitChild? row36647Orientation.signs box36647_9_gram255_run8 0 0 4 5 (35052199176743) false = box36647_9_gram255_left := by decide +kernel

private def box36647_9_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram255_run8 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram255_right : Option (Grid 11) := box36647_9_gram255_rightRows.map Grid.ofRows
private theorem box36647_9_gram255_right_eq : splitChild? row36647Orientation.signs box36647_9_gram255_run8 0 0 4 5 (35052199176743) true = box36647_9_gram255_right := by decide +kernel

private def box36647_9_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram255_left.bind (run row36647Orientation.signs 5 0x61545462615265424251))).map Grid.toRows)
private def box36647_9_gram256_run0 : Option (Grid 11) := box36647_9_gram256_run0Rows.map Grid.ofRows
private theorem box36647_9_gram256_run0_eq : (box36647_9_gram255_left.bind (run row36647Orientation.signs 5 0x61545462615265424251)) = box36647_9_gram256_run0 := by decide +kernel

private theorem box36647_9_gram256_run : box36647_9_gram255_left.bind (run row36647Orientation.signs 5 0x61545462615265424251) = box36647_9_gram256_run0 :=
  box36647_9_gram256_run0_eq

def box36647_9_gram256 : Tree 11 := .close 5 0x61545462615265424251
private theorem box36647_9_gram256_checked : box36647_9_gram256.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram255_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram256_run (by decide +kernel)

private def box36647_9_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram255_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_9_gram257_run0 : Option (Grid 11) := box36647_9_gram257_run0Rows.map Grid.ofRows
private theorem box36647_9_gram257_run0_eq : (box36647_9_gram255_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_9_gram257_run0 := by decide +kernel

private theorem box36647_9_gram257_run : box36647_9_gram255_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_9_gram257_run0 :=
  box36647_9_gram257_run0_eq

def box36647_9_gram257 : Tree 11 := .close 2 0x65424251
private theorem box36647_9_gram257_checked : box36647_9_gram257.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram255_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram257_run (by decide +kernel)

def box36647_9_gram255 : Tree 11 := .split 15 0x216561949154615221a6619495646452425121a642656194915442a69564 4 5 (35052199176743) box36647_9_gram256 box36647_9_gram257
private theorem box36647_9_gram255_checked : box36647_9_gram255.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram239_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram255_run box36647_9_gram255_left_eq box36647_9_gram255_right_eq box36647_9_gram256_checked box36647_9_gram257_checked

def box36647_9_gram239 : Tree 11 := .split 0 0x0 4 6 (-173368048372835) box36647_9_gram240 box36647_9_gram255
theorem box36647_9_gram239_checked : box36647_9_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram217_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram239_run box36647_9_gram239_left_eq box36647_9_gram239_right_eq box36647_9_gram240_checked box36647_9_gram255_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

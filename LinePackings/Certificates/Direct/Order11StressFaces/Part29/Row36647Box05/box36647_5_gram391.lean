module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram390_left.bind (run row36647Orientation.signs 2 0xa49686a4))).map Grid.toRows)
private def box36647_5_gram391_run0 : Option (Grid 11) := box36647_5_gram391_run0Rows.map Grid.ofRows
private theorem box36647_5_gram391_run0_eq : (box36647_5_gram390_left.bind (run row36647Orientation.signs 2 0xa49686a4)) = box36647_5_gram391_run0 := by decide +kernel

private theorem box36647_5_gram391_run : box36647_5_gram390_left.bind (run row36647Orientation.signs 2 0xa49686a4) = box36647_5_gram391_run0 :=
  box36647_5_gram391_run0_eq

private def box36647_5_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram391_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram391_left : Option (Grid 11) := box36647_5_gram391_leftRows.map Grid.ofRows
private theorem box36647_5_gram391_left_eq : splitChild? row36647Orientation.signs box36647_5_gram391_run0 0 0 5 6 (43582074770383) false = box36647_5_gram391_left := by decide +kernel

private def box36647_5_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram391_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram391_right : Option (Grid 11) := box36647_5_gram391_rightRows.map Grid.ofRows
private theorem box36647_5_gram391_right_eq : splitChild? row36647Orientation.signs box36647_5_gram391_run0 0 0 5 6 (43582074770383) true = box36647_5_gram391_right := by decide +kernel

private def box36647_5_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram391_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a062a26565a261a5a26576526052))).map Grid.toRows)
private def box36647_5_gram392_run0 : Option (Grid 11) := box36647_5_gram392_run0Rows.map Grid.ofRows
private theorem box36647_5_gram392_run0_eq : (box36647_5_gram391_left.bind (run row36647Orientation.signs 8 0x65a2a26565a2a062a26565a261a5a26576526052)) = box36647_5_gram392_run0 := by decide +kernel

private def box36647_5_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram392_run0.bind (run row36647Orientation.signs 2 0x65a2a265))).map Grid.toRows)
private def box36647_5_gram392_run8 : Option (Grid 11) := box36647_5_gram392_run8Rows.map Grid.ofRows
private theorem box36647_5_gram392_run8_eq : (box36647_5_gram392_run0.bind (run row36647Orientation.signs 2 0x65a2a265)) = box36647_5_gram392_run8 := by decide +kernel

private theorem box36647_5_gram392_run : box36647_5_gram391_left.bind (run row36647Orientation.signs 10 0x65a2a26565a2a062a26565a261a5a26576526052) = box36647_5_gram392_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65a2a26565a2a062a26565a261a5a26576526052 box36647_5_gram392_run0_eq (box36647_5_gram392_run8_eq)

private def box36647_5_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram392_run8 0 0 4 5 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram392_left : Option (Grid 11) := box36647_5_gram392_leftRows.map Grid.ofRows
private theorem box36647_5_gram392_left_eq : splitChild? row36647Orientation.signs box36647_5_gram392_run8 0 0 4 5 (171261116067000) false = box36647_5_gram392_left := by decide +kernel

private def box36647_5_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram392_run8 0 0 4 5 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram392_right : Option (Grid 11) := box36647_5_gram392_rightRows.map Grid.ofRows
private theorem box36647_5_gram392_right_eq : splitChild? row36647Orientation.signs box36647_5_gram392_run8 0 0 4 5 (171261116067000) true = box36647_5_gram392_right := by decide +kernel

private def box36647_5_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram392_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_5_gram393_run0 : Option (Grid 11) := box36647_5_gram393_run0Rows.map Grid.ofRows
private theorem box36647_5_gram393_run0_eq : (box36647_5_gram392_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_5_gram393_run0 := by decide +kernel

private theorem box36647_5_gram393_run : box36647_5_gram392_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_5_gram393_run0 :=
  box36647_5_gram393_run0_eq

private def box36647_5_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram393_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram393_left : Option (Grid 11) := box36647_5_gram393_leftRows.map Grid.ofRows
private theorem box36647_5_gram393_left_eq : splitChild? row36647Orientation.signs box36647_5_gram393_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram393_left := by decide +kernel

private def box36647_5_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram393_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram393_right : Option (Grid 11) := box36647_5_gram393_rightRows.map Grid.ofRows
private theorem box36647_5_gram393_right_eq : splitChild? row36647Orientation.signs box36647_5_gram393_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram393_right := by decide +kernel

private def box36647_5_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram393_left.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a181a942a6a496a46591a4a96498648654))).map Grid.toRows)
private def box36647_5_gram394_run0 : Option (Grid 11) := box36647_5_gram394_run0Rows.map Grid.ofRows
private theorem box36647_5_gram394_run0_eq : (box36647_5_gram393_left.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a181a942a6a496a46591a4a96498648654)) = box36647_5_gram394_run0 := by decide +kernel

private def box36647_5_gram394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram394_run0.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a1))).map Grid.toRows)
private def box36647_5_gram394_run8 : Option (Grid 11) := box36647_5_gram394_run8Rows.map Grid.ofRows
private theorem box36647_5_gram394_run8_eq : (box36647_5_gram394_run0.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a1)) = box36647_5_gram394_run8 := by decide +kernel

private def box36647_5_gram394_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram394_run8.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a9))).map Grid.toRows)
private def box36647_5_gram394_run16 : Option (Grid 11) := box36647_5_gram394_run16Rows.map Grid.ofRows
private theorem box36647_5_gram394_run16_eq : (box36647_5_gram394_run8.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a9)) = box36647_5_gram394_run16 := by decide +kernel

private def box36647_5_gram394_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram394_run16.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a16521656184))).map Grid.toRows)
private def box36647_5_gram394_run24 : Option (Grid 11) := box36647_5_gram394_run24Rows.map Grid.ofRows
private theorem box36647_5_gram394_run24_eq : (box36647_5_gram394_run16.bind (run row36647Orientation.signs 8 0x40a880738742a042704240a1425182a992a6a16521656184)) = box36647_5_gram394_run24 := by decide +kernel

private def box36647_5_gram394_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram394_run24.bind (run row36647Orientation.signs 4 0x40a880738742a042))).map Grid.toRows)
private def box36647_5_gram394_run32 : Option (Grid 11) := box36647_5_gram394_run32Rows.map Grid.ofRows
private theorem box36647_5_gram394_run32_eq : (box36647_5_gram394_run24.bind (run row36647Orientation.signs 4 0x40a880738742a042)) = box36647_5_gram394_run32 := by decide +kernel

private theorem box36647_5_gram394_run : box36647_5_gram393_left.bind (run row36647Orientation.signs 36 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a181a942a6a496a46591a4a96498648654) = box36647_5_gram394_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a181a942a6a496a46591a4a96498648654 box36647_5_gram394_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a1 box36647_5_gram394_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a9 box36647_5_gram394_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a880738742a042704240a1425182a992a6a16521656184 box36647_5_gram394_run24_eq (box36647_5_gram394_run32_eq))))

def box36647_5_gram394 : Tree 11 := .close 36 0x40a880738742a042704240a1425182a992a6a165216561847492a0626052a9614251504181a921a992a6749691a461a476946184a96440a181a942a6a496a46591a4a96498648654
private theorem box36647_5_gram394_checked : box36647_5_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram393_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram394_run (by decide +kernel)

private def box36647_5_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram393_right.bind (run row36647Orientation.signs 7 0x516461546451618481a9a9649864))).map Grid.toRows)
private def box36647_5_gram395_run0 : Option (Grid 11) := box36647_5_gram395_run0Rows.map Grid.ofRows
private theorem box36647_5_gram395_run0_eq : (box36647_5_gram393_right.bind (run row36647Orientation.signs 7 0x516461546451618481a9a9649864)) = box36647_5_gram395_run0 := by decide +kernel

private theorem box36647_5_gram395_run : box36647_5_gram393_right.bind (run row36647Orientation.signs 7 0x516461546451618481a9a9649864) = box36647_5_gram395_run0 :=
  box36647_5_gram395_run0_eq

def box36647_5_gram395 : Tree 11 := .close 7 0x516461546451618481a9a9649864
private theorem box36647_5_gram395_checked : box36647_5_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram393_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram395_run (by decide +kernel)

def box36647_5_gram393 : Tree 11 := .split 1 0x9154 4 6 (-171261116067001) box36647_5_gram394 box36647_5_gram395
private theorem box36647_5_gram393_checked : box36647_5_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram392_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram393_run box36647_5_gram393_left_eq box36647_5_gram393_right_eq box36647_5_gram394_checked box36647_5_gram395_checked

private def box36647_5_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram392_right.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964986486549154715440a1a45174519541))).map Grid.toRows)
private def box36647_5_gram396_run0 : Option (Grid 11) := box36647_5_gram396_run0Rows.map Grid.ofRows
private theorem box36647_5_gram396_run0_eq : (box36647_5_gram392_right.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964986486549154715440a1a45174519541)) = box36647_5_gram396_run0 := by decide +kernel

private def box36647_5_gram396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram396_run0.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964))).map Grid.toRows)
private def box36647_5_gram396_run8 : Option (Grid 11) := box36647_5_gram396_run8Rows.map Grid.ofRows
private theorem box36647_5_gram396_run8_eq : (box36647_5_gram396_run0.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964)) = box36647_5_gram396_run8 := by decide +kernel

private def box36647_5_gram396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram396_run8.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451))).map Grid.toRows)
private def box36647_5_gram396_run16 : Option (Grid 11) := box36647_5_gram396_run16Rows.map Grid.ofRows
private theorem box36647_5_gram396_run16_eq : (box36647_5_gram396_run8.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451)) = box36647_5_gram396_run16 := by decide +kernel

private def box36647_5_gram396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram396_run16.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a9))).map Grid.toRows)
private def box36647_5_gram396_run24 : Option (Grid 11) := box36647_5_gram396_run24Rows.map Grid.ofRows
private theorem box36647_5_gram396_run24_eq : (box36647_5_gram396_run16.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a9)) = box36647_5_gram396_run24 := by decide +kernel

private def box36647_5_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram396_run24.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6))).map Grid.toRows)
private def box36647_5_gram396_run32 : Option (Grid 11) := box36647_5_gram396_run32Rows.map Grid.ofRows
private theorem box36647_5_gram396_run32_eq : (box36647_5_gram396_run24.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6)) = box36647_5_gram396_run32 := by decide +kernel

private def box36647_5_gram396_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram396_run32.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691))).map Grid.toRows)
private def box36647_5_gram396_run40 : Option (Grid 11) := box36647_5_gram396_run40Rows.map Grid.ofRows
private theorem box36647_5_gram396_run40_eq : (box36647_5_gram396_run32.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691)) = box36647_5_gram396_run40 := by decide +kernel

private def box36647_5_gram396_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram396_run40.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197))).map Grid.toRows)
private def box36647_5_gram396_run48 : Option (Grid 11) := box36647_5_gram396_run48Rows.map Grid.ofRows
private theorem box36647_5_gram396_run48_eq : (box36647_5_gram396_run40.bind (run row36647Orientation.signs 8 0x9183917381738143439271923192438293728732927142519320312032103197)) = box36647_5_gram396_run48 := by decide +kernel

private def box36647_5_gram396_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram396_run48.bind (run row36647Orientation.signs 8 0x91839173817381434392719231924382))).map Grid.toRows)
private def box36647_5_gram396_run56 : Option (Grid 11) := box36647_5_gram396_run56Rows.map Grid.ofRows
private theorem box36647_5_gram396_run56_eq : (box36647_5_gram396_run48.bind (run row36647Orientation.signs 8 0x91839173817381434392719231924382)) = box36647_5_gram396_run56 := by decide +kernel

private theorem box36647_5_gram396_run : box36647_5_gram392_right.bind (run row36647Orientation.signs 64 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964986486549154715440a1a45174519541) = box36647_5_gram396_run56 :=
  run_from_eq row36647Orientation.signs 8 56 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964986486549154715440a1a45174519541 box36647_5_gram396_run0_eq (run_from_eq row36647Orientation.signs 8 48 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964 box36647_5_gram396_run8_eq (run_from_eq row36647Orientation.signs 8 40 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451 box36647_5_gram396_run16_eq (run_from_eq row36647Orientation.signs 8 32 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a9 box36647_5_gram396_run24_eq (run_from_eq row36647Orientation.signs 8 24 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6 box36647_5_gram396_run32_eq (run_from_eq row36647Orientation.signs 8 16 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691 box36647_5_gram396_run40_eq (run_from_eq row36647Orientation.signs 8 8 0x9183917381738143439271923192438293728732927142519320312032103197 box36647_5_gram396_run48_eq (box36647_5_gram396_run56_eq)))))))

def box36647_5_gram396 : Tree 11 := .close 64 0x9183917381738143439271923192438293728732927142519320312032103197219792a68765716591a4618490a17691a96185419320312081a921a9619792a6716591a490a4618440a17691a96181a991a4769461847154a0626052a9617451504181a982a686a491a461949084a964986486549154715440a1a45174519541
private theorem box36647_5_gram396_checked : box36647_5_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram392_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram396_run (by decide +kernel)

def box36647_5_gram392 : Tree 11 := .split 10 0x65a2a26565a2a062a26565a261a5a26576526052 4 5 (171261116067000) box36647_5_gram393 box36647_5_gram396
private theorem box36647_5_gram392_checked : box36647_5_gram392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram391_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram392_run box36647_5_gram392_left_eq box36647_5_gram392_right_eq box36647_5_gram393_checked box36647_5_gram396_checked

private def box36647_5_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram391_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_5_gram397_run0 : Option (Grid 11) := box36647_5_gram397_run0Rows.map Grid.ofRows
private theorem box36647_5_gram397_run0_eq : (box36647_5_gram391_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_5_gram397_run0 := by decide +kernel

private theorem box36647_5_gram397_run : box36647_5_gram391_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_5_gram397_run0 :=
  box36647_5_gram397_run0_eq

private def box36647_5_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram397_run0 0 0 4 5 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram397_left : Option (Grid 11) := box36647_5_gram397_leftRows.map Grid.ofRows
private theorem box36647_5_gram397_left_eq : splitChild? row36647Orientation.signs box36647_5_gram397_run0 0 0 4 5 (171261116067000) false = box36647_5_gram397_left := by decide +kernel

private def box36647_5_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram397_run0 0 0 4 5 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram397_right : Option (Grid 11) := box36647_5_gram397_rightRows.map Grid.ofRows
private theorem box36647_5_gram397_right_eq : splitChild? row36647Orientation.signs box36647_5_gram397_run0 0 0 4 5 (171261116067000) true = box36647_5_gram397_right := by decide +kernel

private def box36647_5_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram397_left.bind (run row36647Orientation.signs 3 0x915471546152))).map Grid.toRows)
private def box36647_5_gram398_run0 : Option (Grid 11) := box36647_5_gram398_run0Rows.map Grid.ofRows
private theorem box36647_5_gram398_run0_eq : (box36647_5_gram397_left.bind (run row36647Orientation.signs 3 0x915471546152)) = box36647_5_gram398_run0 := by decide +kernel

private theorem box36647_5_gram398_run : box36647_5_gram397_left.bind (run row36647Orientation.signs 3 0x915471546152) = box36647_5_gram398_run0 :=
  box36647_5_gram398_run0_eq

private def box36647_5_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram398_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram398_left : Option (Grid 11) := box36647_5_gram398_leftRows.map Grid.ofRows
private theorem box36647_5_gram398_left_eq : splitChild? row36647Orientation.signs box36647_5_gram398_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram398_left := by decide +kernel

private def box36647_5_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram398_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram398_right : Option (Grid 11) := box36647_5_gram398_rightRows.map Grid.ofRows
private theorem box36647_5_gram398_right_eq : splitChild? row36647Orientation.signs box36647_5_gram398_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram398_right := by decide +kernel

private def box36647_5_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram398_left.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184a96481a9a49691a47694a96498648654))).map Grid.toRows)
private def box36647_5_gram399_run0 : Option (Grid 11) := box36647_5_gram399_run0Rows.map Grid.ofRows
private theorem box36647_5_gram399_run0_eq : (box36647_5_gram398_left.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184a96481a9a49691a47694a96498648654)) = box36647_5_gram399_run0 := by decide +kernel

private def box36647_5_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_run0.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184))).map Grid.toRows)
private def box36647_5_gram399_run8 : Option (Grid 11) := box36647_5_gram399_run8Rows.map Grid.ofRows
private theorem box36647_5_gram399_run8_eq : (box36647_5_gram399_run0.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184)) = box36647_5_gram399_run8 := by decide +kernel

private def box36647_5_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_run8.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961))).map Grid.toRows)
private def box36647_5_gram399_run16 : Option (Grid 11) := box36647_5_gram399_run16Rows.map Grid.ofRows
private theorem box36647_5_gram399_run16_eq : (box36647_5_gram399_run8.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961)) = box36647_5_gram399_run16 := by decide +kernel

private def box36647_5_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_run16.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a475))).map Grid.toRows)
private def box36647_5_gram399_run24 : Option (Grid 11) := box36647_5_gram399_run24Rows.map Grid.ofRows
private theorem box36647_5_gram399_run24_eq : (box36647_5_gram399_run16.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a475)) = box36647_5_gram399_run24 := by decide +kernel

private def box36647_5_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_run24.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a475))).map Grid.toRows)
private def box36647_5_gram399_run32 : Option (Grid 11) := box36647_5_gram399_run32Rows.map Grid.ofRows
private theorem box36647_5_gram399_run32_eq : (box36647_5_gram399_run24.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a475)) = box36647_5_gram399_run32 := by decide +kernel

private def box36647_5_gram399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_run32.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a4757154))).map Grid.toRows)
private def box36647_5_gram399_run40 : Option (Grid 11) := box36647_5_gram399_run40Rows.map Grid.ofRows
private theorem box36647_5_gram399_run40_eq : (box36647_5_gram399_run32.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a4757154)) = box36647_5_gram399_run40 := by decide +kernel

private def box36647_5_gram399_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_run40.bind (run row36647Orientation.signs 7 0x7496a47591a47154769174517496))).map Grid.toRows)
private def box36647_5_gram399_run48 : Option (Grid 11) := box36647_5_gram399_run48Rows.map Grid.ofRows
private theorem box36647_5_gram399_run48_eq : (box36647_5_gram399_run40.bind (run row36647Orientation.signs 7 0x7496a47591a47154769174517496)) = box36647_5_gram399_run48 := by decide +kernel

private theorem box36647_5_gram399_run : box36647_5_gram398_left.bind (run row36647Orientation.signs 55 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184a96481a9a49691a47694a96498648654) = box36647_5_gram399_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184a96481a9a49691a47694a96498648654 box36647_5_gram399_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184 box36647_5_gram399_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961 box36647_5_gram399_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a475 box36647_5_gram399_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a475 box36647_5_gram399_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x7496a47591a47154769174517496a47591a47154769174517496a4757154 box36647_5_gram399_run40_eq (box36647_5_gram399_run48_eq))))))

private def box36647_5_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram399_run48 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram399_left : Option (Grid 11) := box36647_5_gram399_leftRows.map Grid.ofRows
private theorem box36647_5_gram399_left_eq : splitChild? row36647Orientation.signs box36647_5_gram399_run48 0 0 5 6 (69117883029706) false = box36647_5_gram399_left := by decide +kernel

private def box36647_5_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram399_run48 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram399_right : Option (Grid 11) := box36647_5_gram399_rightRows.map Grid.ofRows
private theorem box36647_5_gram399_right_eq : splitChild? row36647Orientation.signs box36647_5_gram399_run48 0 0 5 6 (69117883029706) true = box36647_5_gram399_right := by decide +kernel

private def box36647_5_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_left.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a17691745142513120321042a6a265716521656152))).map Grid.toRows)
private def box36647_5_gram400_run0 : Option (Grid 11) := box36647_5_gram400_run0Rows.map Grid.ofRows
private theorem box36647_5_gram400_run0_eq : (box36647_5_gram399_left.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a17691745142513120321042a6a265716521656152)) = box36647_5_gram400_run0 := by decide +kernel

private def box36647_5_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram400_run0.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a176917451))).map Grid.toRows)
private def box36647_5_gram400_run8 : Option (Grid 11) := box36647_5_gram400_run8Rows.map Grid.ofRows
private theorem box36647_5_gram400_run8_eq : (box36647_5_gram400_run0.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a176917451)) = box36647_5_gram400_run8 := by decide +kernel

private def box36647_5_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram400_run8.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a4))).map Grid.toRows)
private def box36647_5_gram400_run16 : Option (Grid 11) := box36647_5_gram400_run16Rows.map Grid.ofRows
private theorem box36647_5_gram400_run16_eq : (box36647_5_gram400_run8.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a4)) = box36647_5_gram400_run16 := by decide +kernel

private def box36647_5_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram400_run16.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765))).map Grid.toRows)
private def box36647_5_gram400_run24 : Option (Grid 11) := box36647_5_gram400_run24Rows.map Grid.ofRows
private theorem box36647_5_gram400_run24_eq : (box36647_5_gram400_run16.bind (run row36647Orientation.signs 8 0x81a9539795a692a642a67496a475a765)) = box36647_5_gram400_run24 := by decide +kernel

private theorem box36647_5_gram400_run : box36647_5_gram399_left.bind (run row36647Orientation.signs 32 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a17691745142513120321042a6a265716521656152) = box36647_5_gram400_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a17691745142513120321042a6a265716521656152 box36647_5_gram400_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a176917451 box36647_5_gram400_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a4 box36647_5_gram400_run16_eq (box36647_5_gram400_run24_eq)))

private def box36647_5_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram400_run24 0 0 4 5 (158493211937338) false).map Grid.toRows)
private def box36647_5_gram400_left : Option (Grid 11) := box36647_5_gram400_leftRows.map Grid.ofRows
private theorem box36647_5_gram400_left_eq : splitChild? row36647Orientation.signs box36647_5_gram400_run24 0 0 4 5 (158493211937338) false = box36647_5_gram400_left := by decide +kernel

private def box36647_5_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram400_run24 0 0 4 5 (158493211937338) true).map Grid.toRows)
private def box36647_5_gram400_right : Option (Grid 11) := box36647_5_gram400_rightRows.map Grid.ofRows
private theorem box36647_5_gram400_right_eq : splitChild? row36647Orientation.signs box36647_5_gram400_run24 0 0 4 5 (158493211937338) true = box36647_5_gram400_right := by decide +kernel

private def box36647_5_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram400_left.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a0626052504295a176917451425140515041))).map Grid.toRows)
private def box36647_5_gram401_run0 : Option (Grid 11) := box36647_5_gram401_run0Rows.map Grid.ofRows
private theorem box36647_5_gram401_run0_eq : (box36647_5_gram400_left.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a0626052504295a176917451425140515041)) = box36647_5_gram401_run0 := by decide +kernel

private def box36647_5_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram401_run0.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a062))).map Grid.toRows)
private def box36647_5_gram401_run8 : Option (Grid 11) := box36647_5_gram401_run8Rows.map Grid.ofRows
private theorem box36647_5_gram401_run8_eq : (box36647_5_gram401_run0.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a062)) = box36647_5_gram401_run8 := by decide +kernel

private def box36647_5_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram401_run8.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6))).map Grid.toRows)
private def box36647_5_gram401_run16 : Option (Grid 11) := box36647_5_gram401_run16Rows.map Grid.ofRows
private theorem box36647_5_gram401_run16_eq : (box36647_5_gram401_run8.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6)) = box36647_5_gram401_run16 := by decide +kernel

private def box36647_5_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram401_run16.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a042))).map Grid.toRows)
private def box36647_5_gram401_run24 : Option (Grid 11) := box36647_5_gram401_run24Rows.map Grid.ofRows
private theorem box36647_5_gram401_run24_eq : (box36647_5_gram401_run16.bind (run row36647Orientation.signs 8 0x87323240431040a842a6a475a7658765a08480738742a042)) = box36647_5_gram401_run24 := by decide +kernel

private def box36647_5_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram401_run24.bind (run row36647Orientation.signs 4 0x87323240431040a8))).map Grid.toRows)
private def box36647_5_gram401_run32 : Option (Grid 11) := box36647_5_gram401_run32Rows.map Grid.ofRows
private theorem box36647_5_gram401_run32_eq : (box36647_5_gram401_run24.bind (run row36647Orientation.signs 4 0x87323240431040a8)) = box36647_5_gram401_run32 := by decide +kernel

private theorem box36647_5_gram401_run : box36647_5_gram400_left.bind (run row36647Orientation.signs 36 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a0626052504295a176917451425140515041) = box36647_5_gram401_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a0626052504295a176917451425140515041 box36647_5_gram401_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a062 box36647_5_gram401_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6 box36647_5_gram401_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x87323240431040a842a6a475a7658765a08480738742a042 box36647_5_gram401_run24_eq (box36647_5_gram401_run32_eq))))

def box36647_5_gram401 : Tree 11 := .close 36 0x87323240431040a842a6a475a7658765a08480738742a04270427691745140518541504182a642a6a475a76586548254915471547492a0626052504295a176917451425140515041
private theorem box36647_5_gram401_checked : box36647_5_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram400_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram401_run (by decide +kernel)

private def box36647_5_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram400_right.bind (run row36647Orientation.signs 8 0x873232103176876563727691327063a882a6a38591a4865471547042a451745140518541))).map Grid.toRows)
private def box36647_5_gram402_run0 : Option (Grid 11) := box36647_5_gram402_run0Rows.map Grid.ofRows
private theorem box36647_5_gram402_run0_eq : (box36647_5_gram400_right.bind (run row36647Orientation.signs 8 0x873232103176876563727691327063a882a6a38591a4865471547042a451745140518541)) = box36647_5_gram402_run0 := by decide +kernel

private def box36647_5_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram402_run0.bind (run row36647Orientation.signs 8 0x873232103176876563727691327063a882a6a385))).map Grid.toRows)
private def box36647_5_gram402_run8 : Option (Grid 11) := box36647_5_gram402_run8Rows.map Grid.ofRows
private theorem box36647_5_gram402_run8_eq : (box36647_5_gram402_run0.bind (run row36647Orientation.signs 8 0x873232103176876563727691327063a882a6a385)) = box36647_5_gram402_run8 := by decide +kernel

private def box36647_5_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram402_run8.bind (run row36647Orientation.signs 2 0x87323210))).map Grid.toRows)
private def box36647_5_gram402_run16 : Option (Grid 11) := box36647_5_gram402_run16Rows.map Grid.ofRows
private theorem box36647_5_gram402_run16_eq : (box36647_5_gram402_run8.bind (run row36647Orientation.signs 2 0x87323210)) = box36647_5_gram402_run16 := by decide +kernel

private theorem box36647_5_gram402_run : box36647_5_gram400_right.bind (run row36647Orientation.signs 18 0x873232103176876563727691327063a882a6a38591a4865471547042a451745140518541) = box36647_5_gram402_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x873232103176876563727691327063a882a6a38591a4865471547042a451745140518541 box36647_5_gram402_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x873232103176876563727691327063a882a6a385 box36647_5_gram402_run8_eq (box36647_5_gram402_run16_eq))

def box36647_5_gram402 : Tree 11 := .close 18 0x873232103176876563727691327063a882a6a38591a4865471547042a451745140518541
private theorem box36647_5_gram402_checked : box36647_5_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram400_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram402_run (by decide +kernel)

def box36647_5_gram400 : Tree 11 := .split 32 0x81a9539795a692a642a67496a475a765716591a47691a961a475a765716591a476917451a4757165504293a17691745142513120321042a6a265716521656152 4 5 (158493211937338) box36647_5_gram401 box36647_5_gram402
private theorem box36647_5_gram400_checked : box36647_5_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram399_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram400_run box36647_5_gram400_left_eq box36647_5_gram400_right_eq box36647_5_gram401_checked box36647_5_gram402_checked

private def box36647_5_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram399_right.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265216591a48654715461527691a9617451))).map Grid.toRows)
private def box36647_5_gram403_run0 : Option (Grid 11) := box36647_5_gram403_run0Rows.map Grid.ofRows
private theorem box36647_5_gram403_run0_eq : (box36647_5_gram399_right.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265216591a48654715461527691a9617451)) = box36647_5_gram403_run0 := by decide +kernel

private def box36647_5_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run0.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265))).map Grid.toRows)
private def box36647_5_gram403_run8 : Option (Grid 11) := box36647_5_gram403_run8Rows.map Grid.ofRows
private theorem box36647_5_gram403_run8_eq : (box36647_5_gram403_run0.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265)) = box36647_5_gram403_run8 := by decide +kernel

private def box36647_5_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run8.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541))).map Grid.toRows)
private def box36647_5_gram403_run16 : Option (Grid 11) := box36647_5_gram403_run16Rows.map Grid.ofRows
private theorem box36647_5_gram403_run16_eq : (box36647_5_gram403_run8.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541)) = box36647_5_gram403_run16 := by decide +kernel

private def box36647_5_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run16.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496))).map Grid.toRows)
private def box36647_5_gram403_run24 : Option (Grid 11) := box36647_5_gram403_run24Rows.map Grid.ofRows
private theorem box36647_5_gram403_run24_eq : (box36647_5_gram403_run16.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496)) = box36647_5_gram403_run24 := by decide +kernel

private def box36647_5_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run24.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a974964285))).map Grid.toRows)
private def box36647_5_gram403_run32 : Option (Grid 11) := box36647_5_gram403_run32Rows.map Grid.ofRows
private theorem box36647_5_gram403_run32_eq : (box36647_5_gram403_run24.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a974964285)) = box36647_5_gram403_run32 := by decide +kernel

private def box36647_5_gram403_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run32.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a391405150413270749671549372704276914051504132707496927671547042504276914051504174964285))).map Grid.toRows)
private def box36647_5_gram403_run40 : Option (Grid 11) := box36647_5_gram403_run40Rows.map Grid.ofRows
private theorem box36647_5_gram403_run40_eq : (box36647_5_gram403_run32.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a391405150413270749671549372704276914051504132707496927671547042504276914051504174964285)) = box36647_5_gram403_run40 := by decide +kernel

private def box36647_5_gram403_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run40.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276))).map Grid.toRows)
private def box36647_5_gram403_run48 : Option (Grid 11) := box36647_5_gram403_run48Rows.map Grid.ofRows
private theorem box36647_5_gram403_run48_eq : (box36647_5_gram403_run40.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276)) = box36647_5_gram403_run48 := by decide +kernel

private def box36647_5_gram403_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run48.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a39140515041327074967154))).map Grid.toRows)
private def box36647_5_gram403_run56 : Option (Grid 11) := box36647_5_gram403_run56Rows.map Grid.ofRows
private theorem box36647_5_gram403_run56_eq : (box36647_5_gram403_run48.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a39140515041327074967154)) = box36647_5_gram403_run56 := by decide +kernel

private def box36647_5_gram403_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run56.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a8749671546372))).map Grid.toRows)
private def box36647_5_gram403_run64 : Option (Grid 11) := box36647_5_gram403_run64Rows.map Grid.ofRows
private theorem box36647_5_gram403_run64_eq : (box36647_5_gram403_run56.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a8749671546372)) = box36647_5_gram403_run64 := by decide +kernel

private def box36647_5_gram403_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run64.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a87496317671546372))).map Grid.toRows)
private def box36647_5_gram403_run72 : Option (Grid 11) := box36647_5_gram403_run72Rows.map Grid.ofRows
private theorem box36647_5_gram403_run72_eq : (box36647_5_gram403_run64.bind (run row36647Orientation.signs 8 0x2130328731767154827374826372874287327691321063a87496317671546372)) = box36647_5_gram403_run72 := by decide +kernel

private def box36647_5_gram403_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram403_run72.bind (run row36647Orientation.signs 8 0x21303287317671548273748263728742))).map Grid.toRows)
private def box36647_5_gram403_run80 : Option (Grid 11) := box36647_5_gram403_run80Rows.map Grid.ofRows
private theorem box36647_5_gram403_run80_eq : (box36647_5_gram403_run72.bind (run row36647Orientation.signs 8 0x21303287317671548273748263728742)) = box36647_5_gram403_run80 := by decide +kernel

private theorem box36647_5_gram403_run : box36647_5_gram399_right.bind (run row36647Orientation.signs 88 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265216591a48654715461527691a9617451) = box36647_5_gram403_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265216591a48654715461527691a9617451 box36647_5_gram403_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265 box36647_5_gram403_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541 box36647_5_gram403_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496 box36647_5_gram403_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a974964285 box36647_5_gram403_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a391405150413270749671549372704276914051504132707496927671547042504276914051504174964285 box36647_5_gram403_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276 box36647_5_gram403_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a39140515041327074967154 box36647_5_gram403_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a8749671546372 box36647_5_gram403_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x2130328731767154827374826372874287327691321063a87496317671546372 box36647_5_gram403_run72_eq (box36647_5_gram403_run80_eq))))))))))

def box36647_5_gram403 : Tree 11 := .close 88 0x2130328731767154827374826372874287327691321063a8749631767154637287427691a361327063a874967154637270427691a3914051504132707496715493727042769140515041327074969276715470425042769140515041749642857154504276914051854181a97496428598a4715450427691a961854181a97496428591a4825471547691a96142518541312081a982a6749672a5a4757465a265216591a48654715461527691a9617451
private theorem box36647_5_gram403_checked : box36647_5_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram399_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram403_run (by decide +kernel)

def box36647_5_gram399 : Tree 11 := .split 55 0x7496a47591a47154769174517496a47591a47154769174517496a475715476917451749691a4715476917496a47571547691745191a4715474517496a4757154a79176917451715474967691a961312021a66184615281a921a691a46184a96481a9a49691a47694a96498648654 5 6 (69117883029706) box36647_5_gram400 box36647_5_gram403
private theorem box36647_5_gram399_checked : box36647_5_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram398_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram399_run box36647_5_gram399_left_eq box36647_5_gram399_right_eq box36647_5_gram400_checked box36647_5_gram403_checked

private def box36647_5_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram398_right.bind (run row36647Orientation.signs 8 0x715481a97496769191646152a961312021a6618481a991a47694a9649864))).map Grid.toRows)
private def box36647_5_gram404_run0 : Option (Grid 11) := box36647_5_gram404_run0Rows.map Grid.ofRows
private theorem box36647_5_gram404_run0_eq : (box36647_5_gram398_right.bind (run row36647Orientation.signs 8 0x715481a97496769191646152a961312021a6618481a991a47694a9649864)) = box36647_5_gram404_run0 := by decide +kernel

private def box36647_5_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram404_run0.bind (run row36647Orientation.signs 7 0x715481a97496769191646152a961))).map Grid.toRows)
private def box36647_5_gram404_run8 : Option (Grid 11) := box36647_5_gram404_run8Rows.map Grid.ofRows
private theorem box36647_5_gram404_run8_eq : (box36647_5_gram404_run0.bind (run row36647Orientation.signs 7 0x715481a97496769191646152a961)) = box36647_5_gram404_run8 := by decide +kernel

private theorem box36647_5_gram404_run : box36647_5_gram398_right.bind (run row36647Orientation.signs 15 0x715481a97496769191646152a961312021a6618481a991a47694a9649864) = box36647_5_gram404_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x715481a97496769191646152a961312021a6618481a991a47694a9649864 box36647_5_gram404_run0_eq (box36647_5_gram404_run8_eq)

private def box36647_5_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram404_run8 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram404_left : Option (Grid 11) := box36647_5_gram404_leftRows.map Grid.ofRows
private theorem box36647_5_gram404_left_eq : splitChild? row36647Orientation.signs box36647_5_gram404_run8 0 0 5 6 (69117883029706) false = box36647_5_gram404_left := by decide +kernel

private def box36647_5_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram404_run8 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram404_right : Option (Grid 11) := box36647_5_gram404_rightRows.map Grid.ofRows
private theorem box36647_5_gram404_right_eq : splitChild? row36647Orientation.signs box36647_5_gram404_run8 0 0 5 6 (69117883029706) true = box36647_5_gram404_right := by decide +kernel

private def box36647_5_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram404_left.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a186917691a9618541312032107165216591646152))).map Grid.toRows)
private def box36647_5_gram405_run0 : Option (Grid 11) := box36647_5_gram405_run0Rows.map Grid.ofRows
private theorem box36647_5_gram405_run0_eq : (box36647_5_gram404_left.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a186917691a9618541312032107165216591646152)) = box36647_5_gram405_run0 := by decide +kernel

private def box36647_5_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram405_run0.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a186917691))).map Grid.toRows)
private def box36647_5_gram405_run8 : Option (Grid 11) := box36647_5_gram405_run8Rows.map Grid.ofRows
private theorem box36647_5_gram405_run8_eq : (box36647_5_gram405_run0.bind (run row36647Orientation.signs 8 0x873282303210319782a68765716593a186917691)) = box36647_5_gram405_run8 := by decide +kernel

private def box36647_5_gram405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram405_run8.bind (run row36647Orientation.signs 2 0x87328230))).map Grid.toRows)
private def box36647_5_gram405_run16 : Option (Grid 11) := box36647_5_gram405_run16Rows.map Grid.ofRows
private theorem box36647_5_gram405_run16_eq : (box36647_5_gram405_run8.bind (run row36647Orientation.signs 2 0x87328230)) = box36647_5_gram405_run16 := by decide +kernel

private theorem box36647_5_gram405_run : box36647_5_gram404_left.bind (run row36647Orientation.signs 18 0x873282303210319782a68765716593a186917691a9618541312032107165216591646152) = box36647_5_gram405_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x873282303210319782a68765716593a186917691a9618541312032107165216591646152 box36647_5_gram405_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x873282303210319782a68765716593a186917691 box36647_5_gram405_run8_eq (box36647_5_gram405_run16_eq))

def box36647_5_gram405 : Tree 11 := .close 18 0x873282303210319782a68765716593a186917691a9618541312032107165216591646152
private theorem box36647_5_gram405_checked : box36647_5_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram404_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram405_run (by decide +kernel)

private def box36647_5_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram404_right.bind (run row36647Orientation.signs 8 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165216531849164816486546152a7917691))).map Grid.toRows)
private def box36647_5_gram406_run0 : Option (Grid 11) := box36647_5_gram406_run0Rows.map Grid.ofRows
private theorem box36647_5_gram406_run0_eq : (box36647_5_gram404_right.bind (run row36647Orientation.signs 8 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165216531849164816486546152a7917691)) = box36647_5_gram406_run0 := by decide +kernel

private def box36647_5_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram406_run0.bind (run row36647Orientation.signs 8 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165))).map Grid.toRows)
private def box36647_5_gram406_run8 : Option (Grid 11) := box36647_5_gram406_run8Rows.map Grid.ofRows
private theorem box36647_5_gram406_run8_eq : (box36647_5_gram406_run0.bind (run row36647Orientation.signs 8 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165)) = box36647_5_gram406_run8 := by decide +kernel

private def box36647_5_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram406_run8.bind (run row36647Orientation.signs 8 0x87428732321031a982a67496429686a492a491a4825493727691a961))).map Grid.toRows)
private def box36647_5_gram406_run16 : Option (Grid 11) := box36647_5_gram406_run16Rows.map Grid.ofRows
private theorem box36647_5_gram406_run16_eq : (box36647_5_gram406_run8.bind (run row36647Orientation.signs 8 0x87428732321031a982a67496429686a492a491a4825493727691a961)) = box36647_5_gram406_run16 := by decide +kernel

private def box36647_5_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram406_run16.bind (run row36647Orientation.signs 6 0x87428732321031a982a67496))).map Grid.toRows)
private def box36647_5_gram406_run24 : Option (Grid 11) := box36647_5_gram406_run24Rows.map Grid.ofRows
private theorem box36647_5_gram406_run24_eq : (box36647_5_gram406_run16.bind (run row36647Orientation.signs 6 0x87428732321031a982a67496)) = box36647_5_gram406_run24 := by decide +kernel

private theorem box36647_5_gram406_run : box36647_5_gram404_right.bind (run row36647Orientation.signs 30 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165216531849164816486546152a7917691) = box36647_5_gram406_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165216531849164816486546152a7917691 box36647_5_gram406_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165 box36647_5_gram406_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x87428732321031a982a67496429686a492a491a4825493727691a961 box36647_5_gram406_run16_eq (box36647_5_gram406_run24_eq)))

def box36647_5_gram406 : Tree 11 := .close 30 0x87428732321031a982a67496429686a492a491a4825493727691a961a461425131203210927672a5a2657165216531849164816486546152a7917691
private theorem box36647_5_gram406_checked : box36647_5_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram404_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram406_run (by decide +kernel)

def box36647_5_gram404 : Tree 11 := .split 15 0x715481a97496769191646152a961312021a6618481a991a47694a9649864 5 6 (69117883029706) box36647_5_gram405 box36647_5_gram406
private theorem box36647_5_gram404_checked : box36647_5_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram398_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram404_run box36647_5_gram404_left_eq box36647_5_gram404_right_eq box36647_5_gram405_checked box36647_5_gram406_checked

def box36647_5_gram398 : Tree 11 := .split 3 0x915471546152 4 6 (-171261116067001) box36647_5_gram399 box36647_5_gram404
private theorem box36647_5_gram398_checked : box36647_5_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram397_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram398_run box36647_5_gram398_left_eq box36647_5_gram398_right_eq box36647_5_gram399_checked box36647_5_gram404_checked

private def box36647_5_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram397_right.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a961618481a982a691a47694a96498648654a451))).map Grid.toRows)
private def box36647_5_gram407_run0 : Option (Grid 11) := box36647_5_gram407_run0Rows.map Grid.ofRows
private theorem box36647_5_gram407_run0_eq : (box36647_5_gram397_right.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a961618481a982a691a47694a96498648654a451)) = box36647_5_gram407_run0 := by decide +kernel

private def box36647_5_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram407_run0.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a9616184))).map Grid.toRows)
private def box36647_5_gram407_run8 : Option (Grid 11) := box36647_5_gram407_run8Rows.map Grid.ofRows
private theorem box36647_5_gram407_run8_eq : (box36647_5_gram407_run0.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a9616184)) = box36647_5_gram407_run8 := by decide +kernel

private def box36647_5_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram407_run8.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691))).map Grid.toRows)
private def box36647_5_gram407_run16 : Option (Grid 11) := box36647_5_gram407_run16Rows.map Grid.ofRows
private theorem box36647_5_gram407_run16_eq : (box36647_5_gram407_run8.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691)) = box36647_5_gram407_run16 := by decide +kernel

private def box36647_5_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram407_run16.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961))).map Grid.toRows)
private def box36647_5_gram407_run24 : Option (Grid 11) := box36647_5_gram407_run24Rows.map Grid.ofRows
private theorem box36647_5_gram407_run24_eq : (box36647_5_gram407_run16.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961)) = box36647_5_gram407_run24 := by decide +kernel

private def box36647_5_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram407_run24.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a9))).map Grid.toRows)
private def box36647_5_gram407_run32 : Option (Grid 11) := box36647_5_gram407_run32Rows.map Grid.ofRows
private theorem box36647_5_gram407_run32_eq : (box36647_5_gram407_run24.bind (run row36647Orientation.signs 8 0x64a9749671547691a961749661847154745164a9)) = box36647_5_gram407_run32 := by decide +kernel

private def box36647_5_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram407_run32.bind (run row36647Orientation.signs 2 0x64a97496))).map Grid.toRows)
private def box36647_5_gram407_run40 : Option (Grid 11) := box36647_5_gram407_run40Rows.map Grid.ofRows
private theorem box36647_5_gram407_run40_eq : (box36647_5_gram407_run32.bind (run row36647Orientation.signs 2 0x64a97496)) = box36647_5_gram407_run40 := by decide +kernel

private theorem box36647_5_gram407_run : box36647_5_gram397_right.bind (run row36647Orientation.signs 42 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a961618481a982a691a47694a96498648654a451) = box36647_5_gram407_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a961618481a982a691a47694a96498648654a451 box36647_5_gram407_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a9616184 box36647_5_gram407_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691 box36647_5_gram407_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961 box36647_5_gram407_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x64a9749671547691a961749661847154745164a9 box36647_5_gram407_run32_eq (box36647_5_gram407_run40_eq)))))

private def box36647_5_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram407_run40 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram407_left : Option (Grid 11) := box36647_5_gram407_leftRows.map Grid.ofRows
private theorem box36647_5_gram407_left_eq : splitChild? row36647Orientation.signs box36647_5_gram407_run40 0 0 5 6 (69117883029706) false = box36647_5_gram407_left := by decide +kernel

private def box36647_5_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram407_run40 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram407_right : Option (Grid 11) := box36647_5_gram407_rightRows.map Grid.ofRows
private theorem box36647_5_gram407_right_eq : splitChild? row36647Orientation.signs box36647_5_gram407_run40 0 0 5 6 (69117883029706) true = box36647_5_gram407_right := by decide +kernel

private def box36647_5_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram407_left.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a9716561847691a961a26571656152a7917691))).map Grid.toRows)
private def box36647_5_gram408_run0 : Option (Grid 11) := box36647_5_gram408_run0Rows.map Grid.ofRows
private theorem box36647_5_gram408_run0_eq : (box36647_5_gram407_left.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a9716561847691a961a26571656152a7917691)) = box36647_5_gram408_run0 := by decide +kernel

private def box36647_5_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run0.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a97165))).map Grid.toRows)
private def box36647_5_gram408_run8 : Option (Grid 11) := box36647_5_gram408_run8Rows.map Grid.ofRows
private theorem box36647_5_gram408_run8_eq : (box36647_5_gram408_run0.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a97165)) = box36647_5_gram408_run8 := by decide +kernel

private def box36647_5_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run8.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a961))).map Grid.toRows)
private def box36647_5_gram408_run16 : Option (Grid 11) := box36647_5_gram408_run16Rows.map Grid.ofRows
private theorem box36647_5_gram408_run16_eq : (box36647_5_gram408_run8.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a961)) = box36647_5_gram408_run16 := by decide +kernel

private def box36647_5_gram408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run16.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a46184))).map Grid.toRows)
private def box36647_5_gram408_run24 : Option (Grid 11) := box36647_5_gram408_run24Rows.map Grid.ofRows
private theorem box36647_5_gram408_run24_eq : (box36647_5_gram408_run16.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a46184)) = box36647_5_gram408_run24 := by decide +kernel

private def box36647_5_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run24.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a961))).map Grid.toRows)
private def box36647_5_gram408_run32 : Option (Grid 11) := box36647_5_gram408_run32Rows.map Grid.ofRows
private theorem box36647_5_gram408_run32_eq : (box36647_5_gram408_run24.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a961)) = box36647_5_gram408_run32 := by decide +kernel

private def box36647_5_gram408_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run32.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961))).map Grid.toRows)
private def box36647_5_gram408_run40 : Option (Grid 11) := box36647_5_gram408_run40Rows.map Grid.ofRows
private theorem box36647_5_gram408_run40_eq : (box36647_5_gram408_run32.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961)) = box36647_5_gram408_run40 := by decide +kernel

private def box36647_5_gram408_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run40.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a9617451))).map Grid.toRows)
private def box36647_5_gram408_run48 : Option (Grid 11) := box36647_5_gram408_run48Rows.map Grid.ofRows
private theorem box36647_5_gram408_run48_eq : (box36647_5_gram408_run40.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a9617451)) = box36647_5_gram408_run48 := by decide +kernel

private def box36647_5_gram408_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run48.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a9617451))).map Grid.toRows)
private def box36647_5_gram408_run56 : Option (Grid 11) := box36647_5_gram408_run56Rows.map Grid.ofRows
private theorem box36647_5_gram408_run56_eq : (box36647_5_gram408_run48.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a9617451)) = box36647_5_gram408_run56 := by decide +kernel

private def box36647_5_gram408_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run56.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a9617451))).map Grid.toRows)
private def box36647_5_gram408_run64 : Option (Grid 11) := box36647_5_gram408_run64Rows.map Grid.ofRows
private theorem box36647_5_gram408_run64_eq : (box36647_5_gram408_run56.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a9617451)) = box36647_5_gram408_run64 := by decide +kernel

private def box36647_5_gram408_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run64.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9))).map Grid.toRows)
private def box36647_5_gram408_run72 : Option (Grid 11) := box36647_5_gram408_run72Rows.map Grid.ofRows
private theorem box36647_5_gram408_run72_eq : (box36647_5_gram408_run64.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9)) = box36647_5_gram408_run72 := by decide +kernel

private def box36647_5_gram408_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run72.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a4))).map Grid.toRows)
private def box36647_5_gram408_run80 : Option (Grid 11) := box36647_5_gram408_run80Rows.map Grid.ofRows
private theorem box36647_5_gram408_run80_eq : (box36647_5_gram408_run72.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a4)) = box36647_5_gram408_run80 := by decide +kernel

private def box36647_5_gram408_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_run80.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a961))).map Grid.toRows)
private def box36647_5_gram408_run88 : Option (Grid 11) := box36647_5_gram408_run88Rows.map Grid.ofRows
private theorem box36647_5_gram408_run88_eq : (box36647_5_gram408_run80.bind (run row36647Orientation.signs 8 0x81a963a85387876598647691a391a961)) = box36647_5_gram408_run88 := by decide +kernel

private theorem box36647_5_gram408_run : box36647_5_gram407_left.bind (run row36647Orientation.signs 96 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a9716561847691a961a26571656152a7917691) = box36647_5_gram408_run88 :=
  run_from_eq row36647Orientation.signs 8 88 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a9716561847691a961a26571656152a7917691 box36647_5_gram408_run0_eq (run_from_eq row36647Orientation.signs 8 80 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a97165 box36647_5_gram408_run8_eq (run_from_eq row36647Orientation.signs 8 72 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a961 box36647_5_gram408_run16_eq (run_from_eq row36647Orientation.signs 8 64 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a46184 box36647_5_gram408_run24_eq (run_from_eq row36647Orientation.signs 8 56 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a961 box36647_5_gram408_run32_eq (run_from_eq row36647Orientation.signs 8 48 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961 box36647_5_gram408_run40_eq (run_from_eq row36647Orientation.signs 8 40 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a9617451 box36647_5_gram408_run48_eq (run_from_eq row36647Orientation.signs 8 32 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a9617451 box36647_5_gram408_run56_eq (run_from_eq row36647Orientation.signs 8 24 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a9617451 box36647_5_gram408_run64_eq (run_from_eq row36647Orientation.signs 8 16 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9 box36647_5_gram408_run72_eq (run_from_eq row36647Orientation.signs 8 8 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a4 box36647_5_gram408_run80_eq (box36647_5_gram408_run88_eq)))))))))))

private def box36647_5_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram408_run88 0 0 4 6 (-169690177026990) false).map Grid.toRows)
private def box36647_5_gram408_left : Option (Grid 11) := box36647_5_gram408_leftRows.map Grid.ofRows
private theorem box36647_5_gram408_left_eq : splitChild? row36647Orientation.signs box36647_5_gram408_run88 0 0 4 6 (-169690177026990) false = box36647_5_gram408_left := by decide +kernel

private def box36647_5_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram408_run88 0 0 4 6 (-169690177026990) true).map Grid.toRows)
private def box36647_5_gram408_right : Option (Grid 11) := box36647_5_gram408_rightRows.map Grid.ofRows
private theorem box36647_5_gram408_right_eq : splitChild? row36647Orientation.signs box36647_5_gram408_run88 0 0 4 6 (-169690177026990) true = box36647_5_gram408_right := by decide +kernel

private def box36647_5_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_left.bind (run row36647Orientation.signs 8 0x8293928398738273938293728732321092a682a6317663857165216561849864865492718541))).map Grid.toRows)
private def box36647_5_gram409_run0 : Option (Grid 11) := box36647_5_gram409_run0Rows.map Grid.ofRows
private theorem box36647_5_gram409_run0_eq : (box36647_5_gram408_left.bind (run row36647Orientation.signs 8 0x8293928398738273938293728732321092a682a6317663857165216561849864865492718541)) = box36647_5_gram409_run0 := by decide +kernel

private def box36647_5_gram409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram409_run0.bind (run row36647Orientation.signs 8 0x8293928398738273938293728732321092a682a63176))).map Grid.toRows)
private def box36647_5_gram409_run8 : Option (Grid 11) := box36647_5_gram409_run8Rows.map Grid.ofRows
private theorem box36647_5_gram409_run8_eq : (box36647_5_gram409_run0.bind (run row36647Orientation.signs 8 0x8293928398738273938293728732321092a682a63176)) = box36647_5_gram409_run8 := by decide +kernel

private def box36647_5_gram409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram409_run8.bind (run row36647Orientation.signs 3 0x829392839873))).map Grid.toRows)
private def box36647_5_gram409_run16 : Option (Grid 11) := box36647_5_gram409_run16Rows.map Grid.ofRows
private theorem box36647_5_gram409_run16_eq : (box36647_5_gram409_run8.bind (run row36647Orientation.signs 3 0x829392839873)) = box36647_5_gram409_run16 := by decide +kernel

private theorem box36647_5_gram409_run : box36647_5_gram408_left.bind (run row36647Orientation.signs 19 0x8293928398738273938293728732321092a682a6317663857165216561849864865492718541) = box36647_5_gram409_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x8293928398738273938293728732321092a682a6317663857165216561849864865492718541 box36647_5_gram409_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x8293928398738273938293728732321092a682a63176 box36647_5_gram409_run8_eq (box36647_5_gram409_run16_eq))

def box36647_5_gram409 : Tree 11 := .close 19 0x8293928398738273938293728732321092a682a6317663857165216561849864865492718541
private theorem box36647_5_gram409_checked : box36647_5_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram408_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram409_run (by decide +kernel)

private def box36647_5_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram408_right.bind (run row36647Orientation.signs 8 0x32103197328787657165873293a176913120321031767165216561846372))).map Grid.toRows)
private def box36647_5_gram410_run0 : Option (Grid 11) := box36647_5_gram410_run0Rows.map Grid.ofRows
private theorem box36647_5_gram410_run0_eq : (box36647_5_gram408_right.bind (run row36647Orientation.signs 8 0x32103197328787657165873293a176913120321031767165216561846372)) = box36647_5_gram410_run0 := by decide +kernel

private def box36647_5_gram410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram410_run0.bind (run row36647Orientation.signs 7 0x32103197328787657165873293a1))).map Grid.toRows)
private def box36647_5_gram410_run8 : Option (Grid 11) := box36647_5_gram410_run8Rows.map Grid.ofRows
private theorem box36647_5_gram410_run8_eq : (box36647_5_gram410_run0.bind (run row36647Orientation.signs 7 0x32103197328787657165873293a1)) = box36647_5_gram410_run8 := by decide +kernel

private theorem box36647_5_gram410_run : box36647_5_gram408_right.bind (run row36647Orientation.signs 15 0x32103197328787657165873293a176913120321031767165216561846372) = box36647_5_gram410_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x32103197328787657165873293a176913120321031767165216561846372 box36647_5_gram410_run0_eq (box36647_5_gram410_run8_eq)

def box36647_5_gram410 : Tree 11 := .close 15 0x32103197328787657165873293a176913120321031767165216561846372
private theorem box36647_5_gram410_checked : box36647_5_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram408_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram410_run (by decide +kernel)

def box36647_5_gram408 : Tree 11 := .split 96 0x81a963a85387876598647691a391a9618541312064a981a9a4757165216591a46184986487427691a9617451425164a9a4757165216591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a461847691a961745164a9a475716591a4618482547691a961745164a9a475716591a461847691a9617451425164a9a4757165216591a461847691745164a9a475716591a47691a9617451a475716561847691745164a9716561847691a961a26571656152a7917691 4 6 (-169690177026990) box36647_5_gram409 box36647_5_gram410
private theorem box36647_5_gram408_checked : box36647_5_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram407_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram408_run box36647_5_gram408_left_eq box36647_5_gram408_right_eq box36647_5_gram409_checked box36647_5_gram410_checked

private def box36647_5_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram407_right.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465a26561849864865471546152a7917451))).map Grid.toRows)
private def box36647_5_gram411_run0 : Option (Grid 11) := box36647_5_gram411_run0Rows.map Grid.ofRows
private theorem box36647_5_gram411_run0_eq : (box36647_5_gram407_right.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465a26561849864865471546152a7917451)) = box36647_5_gram411_run0 := by decide +kernel

private def box36647_5_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram411_run0.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465))).map Grid.toRows)
private def box36647_5_gram411_run8 : Option (Grid 11) := box36647_5_gram411_run8Rows.map Grid.ofRows
private theorem box36647_5_gram411_run8_eq : (box36647_5_gram411_run0.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465)) = box36647_5_gram411_run8 := by decide +kernel

private def box36647_5_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram411_run8.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961))).map Grid.toRows)
private def box36647_5_gram411_run16 : Option (Grid 11) := box36647_5_gram411_run16Rows.map Grid.ofRows
private theorem box36647_5_gram411_run16_eq : (box36647_5_gram411_run8.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961)) = box36647_5_gram411_run16 := by decide +kernel

private def box36647_5_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram411_run16.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a97496))).map Grid.toRows)
private def box36647_5_gram411_run24 : Option (Grid 11) := box36647_5_gram411_run24Rows.map Grid.ofRows
private theorem box36647_5_gram411_run24_eq : (box36647_5_gram411_run16.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a97496)) = box36647_5_gram411_run24 := by decide +kernel

private def box36647_5_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram411_run24.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391))).map Grid.toRows)
private def box36647_5_gram411_run32 : Option (Grid 11) := box36647_5_gram411_run32Rows.map Grid.ofRows
private theorem box36647_5_gram411_run32_eq : (box36647_5_gram411_run24.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391)) = box36647_5_gram411_run32 := by decide +kernel

private def box36647_5_gram411_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram411_run32.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a9))).map Grid.toRows)
private def box36647_5_gram411_run40 : Option (Grid 11) := box36647_5_gram411_run40Rows.map Grid.ofRows
private theorem box36647_5_gram411_run40_eq : (box36647_5_gram411_run32.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a9)) = box36647_5_gram411_run40 := by decide +kernel

private def box36647_5_gram411_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram411_run40.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184))).map Grid.toRows)
private def box36647_5_gram411_run48 : Option (Grid 11) := box36647_5_gram411_run48Rows.map Grid.ofRows
private theorem box36647_5_gram411_run48_eq : (box36647_5_gram411_run40.bind (run row36647Orientation.signs 8 0x749676a5a785859498647482987287327691956142513210927631766184)) = box36647_5_gram411_run48 := by decide +kernel

private def box36647_5_gram411_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram411_run48.bind (run row36647Orientation.signs 7 0x749676a5a7858594986474829872))).map Grid.toRows)
private def box36647_5_gram411_run56 : Option (Grid 11) := box36647_5_gram411_run56Rows.map Grid.ofRows
private theorem box36647_5_gram411_run56_eq : (box36647_5_gram411_run48.bind (run row36647Orientation.signs 7 0x749676a5a7858594986474829872)) = box36647_5_gram411_run56 := by decide +kernel

private theorem box36647_5_gram411_run : box36647_5_gram407_right.bind (run row36647Orientation.signs 63 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465a26561849864865471546152a7917451) = box36647_5_gram411_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465a26561849864865471546152a7917451 box36647_5_gram411_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465 box36647_5_gram411_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961 box36647_5_gram411_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a97496 box36647_5_gram411_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391 box36647_5_gram411_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a9 box36647_5_gram411_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x749676a5a785859498647482987287327691956142513210927631766184 box36647_5_gram411_run48_eq (box36647_5_gram411_run56_eq)))))))

def box36647_5_gram411 : Tree 11 := .close 63 0x749676a5a785859498647482987287327691956142513210927631766184218482547154637276914251321064a963a8749642856184218471547691a391a96142518541312064a981a921a974969276428591a46184986471547691a961854164a981a982a6749672a5a4757465a26561849864865471546152a7917451
private theorem box36647_5_gram411_checked : box36647_5_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram407_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram411_run (by decide +kernel)

def box36647_5_gram407 : Tree 11 := .split 42 0x64a9749671547691a961749661847154745164a974967691a96191a4618471546152a961745181a921a9927691a4618471547691a961745181a991a471546152a961618481a982a691a47694a96498648654a451 5 6 (69117883029706) box36647_5_gram408 box36647_5_gram411
private theorem box36647_5_gram407_checked : box36647_5_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram397_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram407_run box36647_5_gram407_left_eq box36647_5_gram407_right_eq box36647_5_gram408_checked box36647_5_gram411_checked

def box36647_5_gram397 : Tree 11 := .split 1 0xa265 4 5 (171261116067000) box36647_5_gram398 box36647_5_gram407
private theorem box36647_5_gram397_checked : box36647_5_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram391_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram397_run box36647_5_gram397_left_eq box36647_5_gram397_right_eq box36647_5_gram398_checked box36647_5_gram407_checked

def box36647_5_gram391 : Tree 11 := .split 2 0xa49686a4 5 6 (43582074770383) box36647_5_gram392 box36647_5_gram397
theorem box36647_5_gram391_checked : box36647_5_gram391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram390_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram391_run box36647_5_gram391_left_eq box36647_5_gram391_right_eq box36647_5_gram392_checked box36647_5_gram397_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

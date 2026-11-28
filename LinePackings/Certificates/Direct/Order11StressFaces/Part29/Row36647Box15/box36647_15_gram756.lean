module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram756_run : box36647_15_gram734_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram734_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram734_right

private def box36647_15_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram734_right 0 0 5 6 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram756_left : Option (Grid 11) := box36647_15_gram756_leftRows.map Grid.ofRows
private theorem box36647_15_gram756_left_eq : splitChild? row36647Orientation.signs box36647_15_gram734_right 0 0 5 6 (176538294099918) false = box36647_15_gram756_left := by decide +kernel

private def box36647_15_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram734_right 0 0 5 6 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram756_right : Option (Grid 11) := box36647_15_gram756_rightRows.map Grid.ofRows
private theorem box36647_15_gram756_right_eq : splitChild? row36647Orientation.signs box36647_15_gram734_right 0 0 5 6 (176538294099918) true = box36647_15_gram756_right := by decide +kernel

private def box36647_15_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram756_left.bind (run row36647Orientation.signs 4 0xa062605282a6a265))).map Grid.toRows)
private def box36647_15_gram757_run0 : Option (Grid 11) := box36647_15_gram757_run0Rows.map Grid.ofRows
private theorem box36647_15_gram757_run0_eq : (box36647_15_gram756_left.bind (run row36647Orientation.signs 4 0xa062605282a6a265)) = box36647_15_gram757_run0 := by decide +kernel

private theorem box36647_15_gram757_run : box36647_15_gram756_left.bind (run row36647Orientation.signs 4 0xa062605282a6a265) = box36647_15_gram757_run0 :=
  box36647_15_gram757_run0_eq

private def box36647_15_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram757_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram757_left : Option (Grid 11) := box36647_15_gram757_leftRows.map Grid.ofRows
private theorem box36647_15_gram757_left_eq : splitChild? row36647Orientation.signs box36647_15_gram757_run0 0 0 4 5 (41473249224938) false = box36647_15_gram757_left := by decide +kernel

private def box36647_15_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram757_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram757_right : Option (Grid 11) := box36647_15_gram757_rightRows.map Grid.ofRows
private theorem box36647_15_gram757_right_eq : splitChild? row36647Orientation.signs box36647_15_gram757_run0 0 0 4 5 (41473249224938) true = box36647_15_gram757_right := by decide +kernel

private def box36647_15_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram757_left.bind (run row36647Orientation.signs 5 0x90419154956481544051))).map Grid.toRows)
private def box36647_15_gram758_run0 : Option (Grid 11) := box36647_15_gram758_run0Rows.map Grid.ofRows
private theorem box36647_15_gram758_run0_eq : (box36647_15_gram757_left.bind (run row36647Orientation.signs 5 0x90419154956481544051)) = box36647_15_gram758_run0 := by decide +kernel

private theorem box36647_15_gram758_run : box36647_15_gram757_left.bind (run row36647Orientation.signs 5 0x90419154956481544051) = box36647_15_gram758_run0 :=
  box36647_15_gram758_run0_eq

private def box36647_15_gram758_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram758_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram758_left : Option (Grid 11) := box36647_15_gram758_leftRows.map Grid.ofRows
private theorem box36647_15_gram758_left_eq : splitChild? row36647Orientation.signs box36647_15_gram758_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram758_left := by decide +kernel

private def box36647_15_gram758_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram758_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram758_right : Option (Grid 11) := box36647_15_gram758_rightRows.map Grid.ofRows
private theorem box36647_15_gram758_right_eq : splitChild? row36647Orientation.signs box36647_15_gram758_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram758_right := by decide +kernel

private def box36647_15_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram758_left.bind (run row36647Orientation.signs 8 0x42966194986492549154425142a621a6a496869461949564))).map Grid.toRows)
private def box36647_15_gram759_run0 : Option (Grid 11) := box36647_15_gram759_run0Rows.map Grid.ofRows
private theorem box36647_15_gram759_run0_eq : (box36647_15_gram758_left.bind (run row36647Orientation.signs 8 0x42966194986492549154425142a621a6a496869461949564)) = box36647_15_gram759_run0 := by decide +kernel

private def box36647_15_gram759_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram759_run0.bind (run row36647Orientation.signs 4 0x4296619498649254))).map Grid.toRows)
private def box36647_15_gram759_run8 : Option (Grid 11) := box36647_15_gram759_run8Rows.map Grid.ofRows
private theorem box36647_15_gram759_run8_eq : (box36647_15_gram759_run0.bind (run row36647Orientation.signs 4 0x4296619498649254)) = box36647_15_gram759_run8 := by decide +kernel

private theorem box36647_15_gram759_run : box36647_15_gram758_left.bind (run row36647Orientation.signs 12 0x42966194986492549154425142a621a6a496869461949564) = box36647_15_gram759_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x42966194986492549154425142a621a6a496869461949564 box36647_15_gram759_run0_eq (box36647_15_gram759_run8_eq)

private def box36647_15_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram759_run8 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram759_left : Option (Grid 11) := box36647_15_gram759_leftRows.map Grid.ofRows
private theorem box36647_15_gram759_left_eq : splitChild? row36647Orientation.signs box36647_15_gram759_run8 0 0 5 6 (164259653656738) false = box36647_15_gram759_left := by decide +kernel

private def box36647_15_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram759_run8 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram759_right : Option (Grid 11) := box36647_15_gram759_rightRows.map Grid.ofRows
private theorem box36647_15_gram759_right_eq : splitChild? row36647Orientation.signs box36647_15_gram759_run8 0 0 5 6 (164259653656738) true = box36647_15_gram759_right := by decide +kernel

private def box36647_15_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram759_left.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154a45261524251a465a265426521656154))).map Grid.toRows)
private def box36647_15_gram760_run0 : Option (Grid 11) := box36647_15_gram760_run0Rows.map Grid.ofRows
private theorem box36647_15_gram760_run0_eq : (box36647_15_gram759_left.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154a45261524251a465a265426521656154)) = box36647_15_gram760_run0 := by decide +kernel

private def box36647_15_gram760_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram760_run0.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154))).map Grid.toRows)
private def box36647_15_gram760_run8 : Option (Grid 11) := box36647_15_gram760_run8Rows.map Grid.ofRows
private theorem box36647_15_gram760_run8_eq : (box36647_15_gram760_run0.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154)) = box36647_15_gram760_run8 := by decide +kernel

private def box36647_15_gram760_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram760_run8.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a9615061))).map Grid.toRows)
private def box36647_15_gram760_run16 : Option (Grid 11) := box36647_15_gram760_run16Rows.map Grid.ofRows
private theorem box36647_15_gram760_run16_eq : (box36647_15_gram760_run8.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a9615061)) = box36647_15_gram760_run16 := by decide +kernel

private def box36647_15_gram760_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram760_run16.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654))).map Grid.toRows)
private def box36647_15_gram760_run24 : Option (Grid 11) := box36647_15_gram760_run24Rows.map Grid.ofRows
private theorem box36647_15_gram760_run24_eq : (box36647_15_gram760_run16.bind (run row36647Orientation.signs 8 0x10844081804181408120821082a940a8806598548654)) = box36647_15_gram760_run24 := by decide +kernel

private def box36647_15_gram760_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram760_run24.bind (run row36647Orientation.signs 3 0x108440818041))).map Grid.toRows)
private def box36647_15_gram760_run32 : Option (Grid 11) := box36647_15_gram760_run32Rows.map Grid.ofRows
private theorem box36647_15_gram760_run32_eq : (box36647_15_gram760_run24.bind (run row36647Orientation.signs 3 0x108440818041)) = box36647_15_gram760_run32 := by decide +kernel

private theorem box36647_15_gram760_run : box36647_15_gram759_left.bind (run row36647Orientation.signs 35 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154a45261524251a465a265426521656154) = box36647_15_gram760_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154a45261524251a465a265426521656154 box36647_15_gram760_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154 box36647_15_gram760_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a9615061 box36647_15_gram760_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x10844081804181408120821082a940a8806598548654 box36647_15_gram760_run24_eq (box36647_15_gram760_run32_eq))))

def box36647_15_gram760 : Tree 11 := .close 35 0x10844081804181408120821082a940a8806598548654a061506185a981a998546052a96150614051502185a985a6a16586a4a9642154a45261524251a465a265426521656154
private theorem box36647_15_gram760_checked : box36647_15_gram760.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram759_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram760_run (by decide +kernel)

private def box36647_15_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram759_right.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452425185a621a6a4657465a26542659564))).map Grid.toRows)
private def box36647_15_gram761_run0 : Option (Grid 11) := box36647_15_gram761_run0Rows.map Grid.ofRows
private theorem box36647_15_gram761_run0_eq : (box36647_15_gram759_right.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452425185a621a6a4657465a26542659564)) = box36647_15_gram761_run0 := by decide +kernel

private def box36647_15_gram761_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram761_run0.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452))).map Grid.toRows)
private def box36647_15_gram761_run8 : Option (Grid 11) := box36647_15_gram761_run8Rows.map Grid.ofRows
private theorem box36647_15_gram761_run8_eq : (box36647_15_gram761_run0.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452)) = box36647_15_gram761_run8 := by decide +kernel

private def box36647_15_gram761_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram761_run8.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a5))).map Grid.toRows)
private def box36647_15_gram761_run16 : Option (Grid 11) := box36647_15_gram761_run16Rows.map Grid.ofRows
private theorem box36647_15_gram761_run16_eq : (box36647_15_gram761_run8.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a5)) = box36647_15_gram761_run16 := by decide +kernel

private def box36647_15_gram761_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram761_run16.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9))).map Grid.toRows)
private def box36647_15_gram761_run24 : Option (Grid 11) := box36647_15_gram761_run24Rows.map Grid.ofRows
private theorem box36647_15_gram761_run24_eq : (box36647_15_gram761_run16.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9)) = box36647_15_gram761_run24 := by decide +kernel

private def box36647_15_gram761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram761_run24.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a9))).map Grid.toRows)
private def box36647_15_gram761_run32 : Option (Grid 11) := box36647_15_gram761_run32Rows.map Grid.ofRows
private theorem box36647_15_gram761_run32_eq : (box36647_15_gram761_run24.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a9)) = box36647_15_gram761_run32 := by decide +kernel

private def box36647_15_gram761_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram761_run32.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a9))).map Grid.toRows)
private def box36647_15_gram761_run40 : Option (Grid 11) := box36647_15_gram761_run40Rows.map Grid.ofRows
private theorem box36647_15_gram761_run40_eq : (box36647_15_gram761_run32.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a9)) = box36647_15_gram761_run40 := by decide +kernel

private def box36647_15_gram761_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram761_run40.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a9))).map Grid.toRows)
private def box36647_15_gram761_run48 : Option (Grid 11) := box36647_15_gram761_run48Rows.map Grid.ofRows
private theorem box36647_15_gram761_run48_eq : (box36647_15_gram761_run40.bind (run row36647Orientation.signs 8 0xa0655084a08360524052a34250424081854132808120821082a9)) = box36647_15_gram761_run48 := by decide +kernel

private def box36647_15_gram761_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram761_run48.bind (run row36647Orientation.signs 5 0xa0655084a08360524052))).map Grid.toRows)
private def box36647_15_gram761_run56 : Option (Grid 11) := box36647_15_gram761_run56Rows.map Grid.ofRows
private theorem box36647_15_gram761_run56_eq : (box36647_15_gram761_run48.bind (run row36647Orientation.signs 5 0xa0655084a08360524052)) = box36647_15_gram761_run56 := by decide +kernel

private theorem box36647_15_gram761_run : box36647_15_gram759_right.bind (run row36647Orientation.signs 61 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452425185a621a6a4657465a26542659564) = box36647_15_gram761_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452425185a621a6a4657465a26542659564 box36647_15_gram761_run0_eq (run_from_eq row36647Orientation.signs 8 45 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452 box36647_15_gram761_run8_eq (run_from_eq row36647Orientation.signs 8 37 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a5 box36647_15_gram761_run16_eq (run_from_eq row36647Orientation.signs 8 29 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9 box36647_15_gram761_run24_eq (run_from_eq row36647Orientation.signs 8 21 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a9 box36647_15_gram761_run32_eq (run_from_eq row36647Orientation.signs 8 13 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a9 box36647_15_gram761_run40_eq (run_from_eq row36647Orientation.signs 8 5 0xa0655084a08360524052a34250424081854132808120821082a9 box36647_15_gram761_run48_eq (box36647_15_gram761_run56_eq)))))))

def box36647_15_gram761 : Tree 11 := .close 61 0xa0655084a08360524052a34250424081854132808120821082a950849854408180418120821085a982a981a998548054a96140518041502185a981a9985421546152a9614051502185a9429692542154a45261524296927676a521656194a964925491544372a752a452425185a621a6a4657465a26542659564
private theorem box36647_15_gram761_checked : box36647_15_gram761.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram759_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram761_run (by decide +kernel)

def box36647_15_gram759 : Tree 11 := .split 12 0x42966194986492549154425142a621a6a496869461949564 5 6 (164259653656738) box36647_15_gram760 box36647_15_gram761
private theorem box36647_15_gram759_checked : box36647_15_gram759.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram758_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram759_run box36647_15_gram759_left_eq box36647_15_gram759_right_eq box36647_15_gram760_checked box36647_15_gram761_checked

private def box36647_15_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram758_right.bind (run row36647Orientation.signs 8 0x854282a96152a9615021a96492542154615242512165615221a642656194915442a6a46598649564))).map Grid.toRows)
private def box36647_15_gram762_run0 : Option (Grid 11) := box36647_15_gram762_run0Rows.map Grid.ofRows
private theorem box36647_15_gram762_run0_eq : (box36647_15_gram758_right.bind (run row36647Orientation.signs 8 0x854282a96152a9615021a96492542154615242512165615221a642656194915442a6a46598649564)) = box36647_15_gram762_run0 := by decide +kernel

private def box36647_15_gram762_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram762_run0.bind (run row36647Orientation.signs 8 0x854282a96152a9615021a964925421546152425121656152))).map Grid.toRows)
private def box36647_15_gram762_run8 : Option (Grid 11) := box36647_15_gram762_run8Rows.map Grid.ofRows
private theorem box36647_15_gram762_run8_eq : (box36647_15_gram762_run0.bind (run row36647Orientation.signs 8 0x854282a96152a9615021a964925421546152425121656152)) = box36647_15_gram762_run8 := by decide +kernel

private def box36647_15_gram762_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram762_run8.bind (run row36647Orientation.signs 4 0x854282a96152a961))).map Grid.toRows)
private def box36647_15_gram762_run16 : Option (Grid 11) := box36647_15_gram762_run16Rows.map Grid.ofRows
private theorem box36647_15_gram762_run16_eq : (box36647_15_gram762_run8.bind (run row36647Orientation.signs 4 0x854282a96152a961)) = box36647_15_gram762_run16 := by decide +kernel

private theorem box36647_15_gram762_run : box36647_15_gram758_right.bind (run row36647Orientation.signs 20 0x854282a96152a9615021a96492542154615242512165615221a642656194915442a6a46598649564) = box36647_15_gram762_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x854282a96152a9615021a96492542154615242512165615221a642656194915442a6a46598649564 box36647_15_gram762_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x854282a96152a9615021a964925421546152425121656152 box36647_15_gram762_run8_eq (box36647_15_gram762_run16_eq))

private def box36647_15_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram762_run16 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram762_left : Option (Grid 11) := box36647_15_gram762_leftRows.map Grid.ofRows
private theorem box36647_15_gram762_left_eq : splitChild? row36647Orientation.signs box36647_15_gram762_run16 0 0 5 6 (164259653656738) false = box36647_15_gram762_left := by decide +kernel

private def box36647_15_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram762_run16 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram762_right : Option (Grid 11) := box36647_15_gram762_rightRows.map Grid.ofRows
private theorem box36647_15_gram762_right_eq : splitChild? row36647Orientation.signs box36647_15_gram762_run16 0 0 5 6 (164259653656738) true = box36647_15_gram762_right := by decide +kernel

private def box36647_15_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram762_left.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_15_gram763_run0 : Option (Grid 11) := box36647_15_gram763_run0Rows.map Grid.ofRows
private theorem box36647_15_gram763_run0_eq : (box36647_15_gram762_left.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_15_gram763_run0 := by decide +kernel

private theorem box36647_15_gram763_run : box36647_15_gram762_left.bind (run row36647Orientation.signs 2 0x52646452) = box36647_15_gram763_run0 :=
  box36647_15_gram763_run0_eq

def box36647_15_gram763 : Tree 11 := .close 2 0x52646452
private theorem box36647_15_gram763_checked : box36647_15_gram763.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram762_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram763_run (by decide +kernel)

private def box36647_15_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram762_right.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052506185a9a465a2654265986495648654))).map Grid.toRows)
private def box36647_15_gram764_run0 : Option (Grid 11) := box36647_15_gram764_run0Rows.map Grid.ofRows
private theorem box36647_15_gram764_run0_eq : (box36647_15_gram762_right.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052506185a9a465a2654265986495648654)) = box36647_15_gram764_run0 := by decide +kernel

private def box36647_15_gram764_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram764_run0.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052))).map Grid.toRows)
private def box36647_15_gram764_run8 : Option (Grid 11) := box36647_15_gram764_run8Rows.map Grid.ofRows
private theorem box36647_15_gram764_run8_eq : (box36647_15_gram764_run0.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052)) = box36647_15_gram764_run8 := by decide +kernel

private def box36647_15_gram764_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram764_run8.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a964956492649854))).map Grid.toRows)
private def box36647_15_gram764_run16 : Option (Grid 11) := box36647_15_gram764_run16Rows.map Grid.ofRows
private theorem box36647_15_gram764_run16_eq : (box36647_15_gram764_run8.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a964956492649854)) = box36647_15_gram764_run16 := by decide +kernel

private def box36647_15_gram764_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram764_run16.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a8))).map Grid.toRows)
private def box36647_15_gram764_run24 : Option (Grid 11) := box36647_15_gram764_run24Rows.map Grid.ofRows
private theorem box36647_15_gram764_run24_eq : (box36647_15_gram764_run16.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a8)) = box36647_15_gram764_run24 := by decide +kernel

private def box36647_15_gram764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram764_run24.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562))).map Grid.toRows)
private def box36647_15_gram764_run32 : Option (Grid 11) := box36647_15_gram764_run32Rows.map Grid.ofRows
private theorem box36647_15_gram764_run32_eq : (box36647_15_gram764_run24.bind (run row36647Orientation.signs 8 0x941090a840a88095a465985491549054a0839562)) = box36647_15_gram764_run32 := by decide +kernel

private def box36647_15_gram764_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram764_run32.bind (run row36647Orientation.signs 2 0x941090a8))).map Grid.toRows)
private def box36647_15_gram764_run40 : Option (Grid 11) := box36647_15_gram764_run40Rows.map Grid.ofRows
private theorem box36647_15_gram764_run40_eq : (box36647_15_gram764_run32.bind (run row36647Orientation.signs 2 0x941090a8)) = box36647_15_gram764_run40 := by decide +kernel

private theorem box36647_15_gram764_run : box36647_15_gram762_right.bind (run row36647Orientation.signs 42 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052506185a9a465a2654265986495648654) = box36647_15_gram764_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052506185a9a465a2654265986495648654 box36647_15_gram764_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052 box36647_15_gram764_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a964956492649854 box36647_15_gram764_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a8 box36647_15_gram764_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x941090a840a88095a465985491549054a0839562 box36647_15_gram764_run32_eq (box36647_15_gram764_run40_eq)))))

def box36647_15_gram764 : Tree 11 := .close 42 0x941090a840a88095a465985491549054a0839562a462a342a961a0614051502185a943a84296a165806586a4a9649564926498549254915461542154a462a45264526052506185a9a465a2654265986495648654
private theorem box36647_15_gram764_checked : box36647_15_gram764.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram762_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram764_run (by decide +kernel)

def box36647_15_gram762 : Tree 11 := .split 20 0x854282a96152a9615021a96492542154615242512165615221a642656194915442a6a46598649564 5 6 (164259653656738) box36647_15_gram763 box36647_15_gram764
private theorem box36647_15_gram762_checked : box36647_15_gram762.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram758_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram762_run box36647_15_gram762_left_eq box36647_15_gram762_right_eq box36647_15_gram763_checked box36647_15_gram764_checked

def box36647_15_gram758 : Tree 11 := .split 5 0x90419154956481544051 4 6 (-164259653656738) box36647_15_gram759 box36647_15_gram762
private theorem box36647_15_gram758_checked : box36647_15_gram758.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram757_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram758_run box36647_15_gram758_left_eq box36647_15_gram758_right_eq box36647_15_gram759_checked box36647_15_gram762_checked

private def box36647_15_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram757_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_15_gram765_run0 : Option (Grid 11) := box36647_15_gram765_run0Rows.map Grid.ofRows
private theorem box36647_15_gram765_run0_eq : (box36647_15_gram757_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_15_gram765_run0 := by decide +kernel

private theorem box36647_15_gram765_run : box36647_15_gram757_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_15_gram765_run0 :=
  box36647_15_gram765_run0_eq

private def box36647_15_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram765_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram765_left : Option (Grid 11) := box36647_15_gram765_leftRows.map Grid.ofRows
private theorem box36647_15_gram765_left_eq : splitChild? row36647Orientation.signs box36647_15_gram765_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram765_left := by decide +kernel

private def box36647_15_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram765_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram765_right : Option (Grid 11) := box36647_15_gram765_rightRows.map Grid.ofRows
private theorem box36647_15_gram765_right_eq : splitChild? row36647Orientation.signs box36647_15_gram765_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram765_right := by decide +kernel

private def box36647_15_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram765_left.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a96121a66194a96491549864956486546154))).map Grid.toRows)
private def box36647_15_gram766_run0 : Option (Grid 11) := box36647_15_gram766_run0Rows.map Grid.ofRows
private theorem box36647_15_gram766_run0_eq : (box36647_15_gram765_left.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a96121a66194a96491549864956486546154)) = box36647_15_gram766_run0 := by decide +kernel

private def box36647_15_gram766_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_run0.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a961))).map Grid.toRows)
private def box36647_15_gram766_run8 : Option (Grid 11) := box36647_15_gram766_run8Rows.map Grid.ofRows
private theorem box36647_15_gram766_run8_eq : (box36647_15_gram766_run0.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a961)) = box36647_15_gram766_run8 := by decide +kernel

private def box36647_15_gram766_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_run8.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542))).map Grid.toRows)
private def box36647_15_gram766_run16 : Option (Grid 11) := box36647_15_gram766_run16Rows.map Grid.ofRows
private theorem box36647_15_gram766_run16_eq : (box36647_15_gram766_run8.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542)) = box36647_15_gram766_run16 := by decide +kernel

private def box36647_15_gram766_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_run16.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a942969254615242969254))).map Grid.toRows)
private def box36647_15_gram766_run24 : Option (Grid 11) := box36647_15_gram766_run24Rows.map Grid.ofRows
private theorem box36647_15_gram766_run24_eq : (box36647_15_gram766_run16.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a942969254615242969254)) = box36647_15_gram766_run24 := by decide +kernel

private def box36647_15_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_run24.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a9429698549254))).map Grid.toRows)
private def box36647_15_gram766_run32 : Option (Grid 11) := box36647_15_gram766_run32Rows.map Grid.ofRows
private theorem box36647_15_gram766_run32_eq : (box36647_15_gram766_run24.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a9429698549254)) = box36647_15_gram766_run32 := by decide +kernel

private def box36647_15_gram766_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_run32.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a94296))).map Grid.toRows)
private def box36647_15_gram766_run40 : Option (Grid 11) := box36647_15_gram766_run40Rows.map Grid.ofRows
private theorem box36647_15_gram766_run40_eq : (box36647_15_gram766_run32.bind (run row36647Orientation.signs 8 0x85a998548154a45261524051502185a998542154a96185a94296)) = box36647_15_gram766_run40 := by decide +kernel

private def box36647_15_gram766_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_run40.bind (run row36647Orientation.signs 5 0x85a998548154a4526152))).map Grid.toRows)
private def box36647_15_gram766_run48 : Option (Grid 11) := box36647_15_gram766_run48Rows.map Grid.ofRows
private theorem box36647_15_gram766_run48_eq : (box36647_15_gram766_run40.bind (run row36647Orientation.signs 5 0x85a998548154a4526152)) = box36647_15_gram766_run48 := by decide +kernel

private theorem box36647_15_gram766_run : box36647_15_gram765_left.bind (run row36647Orientation.signs 53 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a96121a66194a96491549864956486546154) = box36647_15_gram766_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a96121a66194a96491549864956486546154 box36647_15_gram766_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a961 box36647_15_gram766_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542 box36647_15_gram766_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a942969254615242969254 box36647_15_gram766_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a9429698549254 box36647_15_gram766_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x85a998548154a45261524051502185a998542154a96185a94296 box36647_15_gram766_run40_eq (box36647_15_gram766_run48_eq))))))

private def box36647_15_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram766_run48 0 0 5 6 (164259653656738) false).map Grid.toRows)
private def box36647_15_gram766_left : Option (Grid 11) := box36647_15_gram766_leftRows.map Grid.ofRows
private theorem box36647_15_gram766_left_eq : splitChild? row36647Orientation.signs box36647_15_gram766_run48 0 0 5 6 (164259653656738) false = box36647_15_gram766_left := by decide +kernel

private def box36647_15_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram766_run48 0 0 5 6 (164259653656738) true).map Grid.toRows)
private def box36647_15_gram766_right : Option (Grid 11) := box36647_15_gram766_rightRows.map Grid.ofRows
private theorem box36647_15_gram766_right_eq : splitChild? row36647Orientation.signs box36647_15_gram766_run48 0 0 5 6 (164259653656738) true = box36647_15_gram766_right := by decide +kernel

private def box36647_15_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_left.bind (run row36647Orientation.signs 8 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041812082a9a465a265a165615461528041))).map Grid.toRows)
private def box36647_15_gram767_run0 : Option (Grid 11) := box36647_15_gram767_run0Rows.map Grid.ofRows
private theorem box36647_15_gram767_run0_eq : (box36647_15_gram766_left.bind (run row36647Orientation.signs 8 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041812082a9a465a265a165615461528041)) = box36647_15_gram767_run0 := by decide +kernel

private def box36647_15_gram767_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram767_run0.bind (run row36647Orientation.signs 8 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041))).map Grid.toRows)
private def box36647_15_gram767_run8 : Option (Grid 11) := box36647_15_gram767_run8Rows.map Grid.ofRows
private theorem box36647_15_gram767_run8_eq : (box36647_15_gram767_run0.bind (run row36647Orientation.signs 8 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041)) = box36647_15_gram767_run8 := by decide +kernel

private def box36647_15_gram767_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram767_run8.bind (run row36647Orientation.signs 8 0x20414021428082402140821082a940a898544081a061))).map Grid.toRows)
private def box36647_15_gram767_run16 : Option (Grid 11) := box36647_15_gram767_run16Rows.map Grid.ofRows
private theorem box36647_15_gram767_run16_eq : (box36647_15_gram767_run8.bind (run row36647Orientation.signs 8 0x20414021428082402140821082a940a898544081a061)) = box36647_15_gram767_run16 := by decide +kernel

private def box36647_15_gram767_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram767_run16.bind (run row36647Orientation.signs 3 0x204140214280))).map Grid.toRows)
private def box36647_15_gram767_run24 : Option (Grid 11) := box36647_15_gram767_run24Rows.map Grid.ofRows
private theorem box36647_15_gram767_run24_eq : (box36647_15_gram767_run16.bind (run row36647Orientation.signs 3 0x204140214280)) = box36647_15_gram767_run24 := by decide +kernel

private theorem box36647_15_gram767_run : box36647_15_gram766_left.bind (run row36647Orientation.signs 27 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041812082a9a465a265a165615461528041) = box36647_15_gram767_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041812082a9a465a265a165615461528041 box36647_15_gram767_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041 box36647_15_gram767_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x20414021428082402140821082a940a898544081a061 box36647_15_gram767_run16_eq (box36647_15_gram767_run24_eq)))

def box36647_15_gram767 : Tree 11 := .close 27 0x20414021428082402140821082a940a898544081a0618041812085a982a96052a96150618041812082a9a465a265a165615461528041
private theorem box36647_15_gram767_checked : box36647_15_gram767.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram766_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram767_run (by decide +kernel)

private def box36647_15_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram766_right.bind (run row36647Orientation.signs 8 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564985492549154956276526152a9618041))).map Grid.toRows)
private def box36647_15_gram768_run0 : Option (Grid 11) := box36647_15_gram768_run0Rows.map Grid.ofRows
private theorem box36647_15_gram768_run0_eq : (box36647_15_gram766_right.bind (run row36647Orientation.signs 8 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564985492549154956276526152a9618041)) = box36647_15_gram768_run0 := by decide +kernel

private def box36647_15_gram768_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram768_run0.bind (run row36647Orientation.signs 8 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564))).map Grid.toRows)
private def box36647_15_gram768_run8 : Option (Grid 11) := box36647_15_gram768_run8Rows.map Grid.ofRows
private theorem box36647_15_gram768_run8_eq : (box36647_15_gram768_run0.bind (run row36647Orientation.signs 8 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564)) = box36647_15_gram768_run8 := by decide +kernel

private def box36647_15_gram768_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram768_run8.bind (run row36647Orientation.signs 8 0x42808240821082a94296927676a54085985492548054a75250424081a961))).map Grid.toRows)
private def box36647_15_gram768_run16 : Option (Grid 11) := box36647_15_gram768_run16Rows.map Grid.ofRows
private theorem box36647_15_gram768_run16_eq : (box36647_15_gram768_run8.bind (run row36647Orientation.signs 8 0x42808240821082a94296927676a54085985492548054a75250424081a961)) = box36647_15_gram768_run16 := by decide +kernel

private def box36647_15_gram768_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram768_run16.bind (run row36647Orientation.signs 7 0x42808240821082a94296927676a5))).map Grid.toRows)
private def box36647_15_gram768_run24 : Option (Grid 11) := box36647_15_gram768_run24Rows.map Grid.ofRows
private theorem box36647_15_gram768_run24_eq : (box36647_15_gram768_run16.bind (run row36647Orientation.signs 7 0x42808240821082a94296927676a5)) = box36647_15_gram768_run24 := by decide +kernel

private theorem box36647_15_gram768_run : box36647_15_gram766_right.bind (run row36647Orientation.signs 31 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564985492549154956276526152a9618041) = box36647_15_gram768_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564985492549154956276526152a9618041 box36647_15_gram768_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564 box36647_15_gram768_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x42808240821082a94296927676a54085985492548054a75250424081a961 box36647_15_gram768_run16_eq (box36647_15_gram768_run24_eq)))

def box36647_15_gram768 : Tree 11 := .close 31 0x42808240821082a94296927676a54085985492548054a75250424081a9618120821085a982a942969276a2659564985492549154956276526152a9618041
private theorem box36647_15_gram768_checked : box36647_15_gram768.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram766_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram768_run (by decide +kernel)

def box36647_15_gram766 : Tree 11 := .split 53 0x85a998548154a45261524051502185a998542154a96185a9429698549254615285a981a94296985492542154a96185a9429692546152429692542154a961425121a94296925461528542a961425182a921a94296615292a1a96121a66194a96491549864956486546154 5 6 (164259653656738) box36647_15_gram767 box36647_15_gram768
private theorem box36647_15_gram766_checked : box36647_15_gram766.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram765_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram766_run box36647_15_gram766_left_eq box36647_15_gram766_right_eq box36647_15_gram767_checked box36647_15_gram768_checked

private def box36647_15_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram765_right.bind (run row36647Orientation.signs 8 0x524142969264215442969254425142962165615292a1a96121a661949154615221a66194a9649564))).map Grid.toRows)
private def box36647_15_gram769_run0 : Option (Grid 11) := box36647_15_gram769_run0Rows.map Grid.ofRows
private theorem box36647_15_gram769_run0_eq : (box36647_15_gram765_right.bind (run row36647Orientation.signs 8 0x524142969264215442969254425142962165615292a1a96121a661949154615221a66194a9649564)) = box36647_15_gram769_run0 := by decide +kernel

private def box36647_15_gram769_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram769_run0.bind (run row36647Orientation.signs 8 0x524142969264215442969254425142962165615292a1a961))).map Grid.toRows)
private def box36647_15_gram769_run8 : Option (Grid 11) := box36647_15_gram769_run8Rows.map Grid.ofRows
private theorem box36647_15_gram769_run8_eq : (box36647_15_gram769_run0.bind (run row36647Orientation.signs 8 0x524142969264215442969254425142962165615292a1a961)) = box36647_15_gram769_run8 := by decide +kernel

private def box36647_15_gram769_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram769_run8.bind (run row36647Orientation.signs 4 0x5241429692642154))).map Grid.toRows)
private def box36647_15_gram769_run16 : Option (Grid 11) := box36647_15_gram769_run16Rows.map Grid.ofRows
private theorem box36647_15_gram769_run16_eq : (box36647_15_gram769_run8.bind (run row36647Orientation.signs 4 0x5241429692642154)) = box36647_15_gram769_run16 := by decide +kernel

private theorem box36647_15_gram769_run : box36647_15_gram765_right.bind (run row36647Orientation.signs 20 0x524142969264215442969254425142962165615292a1a96121a661949154615221a66194a9649564) = box36647_15_gram769_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x524142969264215442969254425142962165615292a1a96121a661949154615221a66194a9649564 box36647_15_gram769_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x524142969264215442969254425142962165615292a1a961 box36647_15_gram769_run8_eq (box36647_15_gram769_run16_eq))

def box36647_15_gram769 : Tree 11 := .close 20 0x524142969264215442969254425142962165615292a1a96121a661949154615221a66194a9649564
private theorem box36647_15_gram769_checked : box36647_15_gram769.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram765_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram769_run (by decide +kernel)

def box36647_15_gram765 : Tree 11 := .split 2 0x91549564 4 6 (-164259653656738) box36647_15_gram766 box36647_15_gram769
private theorem box36647_15_gram765_checked : box36647_15_gram765.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram757_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram765_run box36647_15_gram765_left_eq box36647_15_gram765_right_eq box36647_15_gram766_checked box36647_15_gram769_checked

def box36647_15_gram757 : Tree 11 := .split 4 0xa062605282a6a265 4 5 (41473249224938) box36647_15_gram758 box36647_15_gram765
private theorem box36647_15_gram757_checked : box36647_15_gram757.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram756_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram757_run box36647_15_gram757_left_eq box36647_15_gram757_right_eq box36647_15_gram758_checked box36647_15_gram765_checked

private def box36647_15_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram756_right.bind (run row36647Orientation.signs 8 0x429692547496427676a5a75242517496429621a57465a26595647652))).map Grid.toRows)
private def box36647_15_gram770_run0 : Option (Grid 11) := box36647_15_gram770_run0Rows.map Grid.ofRows
private theorem box36647_15_gram770_run0_eq : (box36647_15_gram756_right.bind (run row36647Orientation.signs 8 0x429692547496427676a5a75242517496429621a57465a26595647652)) = box36647_15_gram770_run0 := by decide +kernel

private def box36647_15_gram770_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram770_run0.bind (run row36647Orientation.signs 6 0x429692547496427676a5a752))).map Grid.toRows)
private def box36647_15_gram770_run8 : Option (Grid 11) := box36647_15_gram770_run8Rows.map Grid.ofRows
private theorem box36647_15_gram770_run8_eq : (box36647_15_gram770_run0.bind (run row36647Orientation.signs 6 0x429692547496427676a5a752)) = box36647_15_gram770_run8 := by decide +kernel

private theorem box36647_15_gram770_run : box36647_15_gram756_right.bind (run row36647Orientation.signs 14 0x429692547496427676a5a75242517496429621a57465a26595647652) = box36647_15_gram770_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x429692547496427676a5a75242517496429621a57465a26595647652 box36647_15_gram770_run0_eq (box36647_15_gram770_run8_eq)

private def box36647_15_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram770_run8 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram770_left : Option (Grid 11) := box36647_15_gram770_leftRows.map Grid.ofRows
private theorem box36647_15_gram770_left_eq : splitChild? row36647Orientation.signs box36647_15_gram770_run8 0 0 4 5 (41473249224938) false = box36647_15_gram770_left := by decide +kernel

private def box36647_15_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram770_run8 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram770_right : Option (Grid 11) := box36647_15_gram770_rightRows.map Grid.ofRows
private theorem box36647_15_gram770_right_eq : splitChild? row36647Orientation.signs box36647_15_gram770_run8 0 0 4 5 (41473249224938) true = box36647_15_gram770_right := by decide +kernel

private def box36647_15_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram770_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176a765a265659461949564925491547154))).map Grid.toRows)
private def box36647_15_gram771_run0 : Option (Grid 11) := box36647_15_gram771_run0Rows.map Grid.ofRows
private theorem box36647_15_gram771_run0_eq : (box36647_15_gram770_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176a765a265659461949564925491547154)) = box36647_15_gram771_run0 := by decide +kernel

private def box36647_15_gram771_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176))).map Grid.toRows)
private def box36647_15_gram771_run8 : Option (Grid 11) := box36647_15_gram771_run8Rows.map Grid.ofRows
private theorem box36647_15_gram771_run8_eq : (box36647_15_gram771_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176)) = box36647_15_gram771_run8 := by decide +kernel

private def box36647_15_gram771_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254))).map Grid.toRows)
private def box36647_15_gram771_run16 : Option (Grid 11) := box36647_15_gram771_run16Rows.map Grid.ofRows
private theorem box36647_15_gram771_run16_eq : (box36647_15_gram771_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254)) = box36647_15_gram771_run16 := by decide +kernel

private def box36647_15_gram771_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062))).map Grid.toRows)
private def box36647_15_gram771_run24 : Option (Grid 11) := box36647_15_gram771_run24Rows.map Grid.ofRows
private theorem box36647_15_gram771_run24_eq : (box36647_15_gram771_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062)) = box36647_15_gram771_run24 := by decide +kernel

private def box36647_15_gram771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154))).map Grid.toRows)
private def box36647_15_gram771_run32 : Option (Grid 11) := box36647_15_gram771_run32Rows.map Grid.ofRows
private theorem box36647_15_gram771_run32_eq : (box36647_15_gram771_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154)) = box36647_15_gram771_run32 := by decide +kernel

private def box36647_15_gram771_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152))).map Grid.toRows)
private def box36647_15_gram771_run40 : Option (Grid 11) := box36647_15_gram771_run40Rows.map Grid.ofRows
private theorem box36647_15_gram771_run40_eq : (box36647_15_gram771_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152)) = box36647_15_gram771_run40 := by decide +kernel

private def box36647_15_gram771_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152))).map Grid.toRows)
private def box36647_15_gram771_run48 : Option (Grid 11) := box36647_15_gram771_run48Rows.map Grid.ofRows
private theorem box36647_15_gram771_run48_eq : (box36647_15_gram771_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152)) = box36647_15_gram771_run48 := by decide +kernel

private def box36647_15_gram771_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a8))).map Grid.toRows)
private def box36647_15_gram771_run56 : Option (Grid 11) := box36647_15_gram771_run56Rows.map Grid.ofRows
private theorem box36647_15_gram771_run56_eq : (box36647_15_gram771_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a8)) = box36647_15_gram771_run56 := by decide +kernel

private def box36647_15_gram771_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run56.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a02150213210))).map Grid.toRows)
private def box36647_15_gram771_run64 : Option (Grid 11) := box36647_15_gram771_run64Rows.map Grid.ofRows
private theorem box36647_15_gram771_run64_eq : (box36647_15_gram771_run56.bind (run row36647Orientation.signs 8 0x21a0a120a210a0838043a3424051a02150213210)) = box36647_15_gram771_run64 := by decide +kernel

private def box36647_15_gram771_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram771_run64.bind (run row36647Orientation.signs 2 0x21a0a120))).map Grid.toRows)
private def box36647_15_gram771_run72 : Option (Grid 11) := box36647_15_gram771_run72Rows.map Grid.ofRows
private theorem box36647_15_gram771_run72_eq : (box36647_15_gram771_run64.bind (run row36647Orientation.signs 2 0x21a0a120)) = box36647_15_gram771_run72 := by decide +kernel

private theorem box36647_15_gram771_run : box36647_15_gram770_left.bind (run row36647Orientation.signs 74 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176a765a265659461949564925491547154) = box36647_15_gram771_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176a765a265659461949564925491547154 box36647_15_gram771_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176 box36647_15_gram771_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254 box36647_15_gram771_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062 box36647_15_gram771_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154 box36647_15_gram771_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152 box36647_15_gram771_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152 box36647_15_gram771_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a8 box36647_15_gram771_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x21a0a120a210a0838043a3424051a02150213210 box36647_15_gram771_run64_eq (box36647_15_gram771_run72_eq)))))))))

def box36647_15_gram771 : Tree 11 := .close 74 0x21a0a120a210a0838043a3424051a0215021321043a8a49521549562a342a961321043a831974296a49571659254915495626152a342a9619254915421549562a4526152a05243a8429621952194a96492549154956242514296a4752194925495625062a342425142969276217676a561949254915461544372a752a452425142962176a765a265659461949564925491547154
private theorem box36647_15_gram771_checked : box36647_15_gram771.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram770_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram771_run (by decide +kernel)

private def box36647_15_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram770_right.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465a2656594956492544372a45242514051))).map Grid.toRows)
private def box36647_15_gram772_run0 : Option (Grid 11) := box36647_15_gram772_run0Rows.map Grid.ofRows
private theorem box36647_15_gram772_run0_eq : (box36647_15_gram770_right.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465a2656594956492544372a45242514051)) = box36647_15_gram772_run0 := by decide +kernel

private def box36647_15_gram772_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram772_run0.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465))).map Grid.toRows)
private def box36647_15_gram772_run8 : Option (Grid 11) := box36647_15_gram772_run8Rows.map Grid.ofRows
private theorem box36647_15_gram772_run8_eq : (box36647_15_gram772_run0.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465)) = box36647_15_gram772_run8 := by decide +kernel

private def box36647_15_gram772_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram772_run8.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a472))).map Grid.toRows)
private def box36647_15_gram772_run16 : Option (Grid 11) := box36647_15_gram772_run16Rows.map Grid.ofRows
private theorem box36647_15_gram772_run16_eq : (box36647_15_gram772_run8.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a472)) = box36647_15_gram772_run16 := by decide +kernel

private def box36647_15_gram772_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram772_run16.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a842969276))).map Grid.toRows)
private def box36647_15_gram772_run24 : Option (Grid 11) := box36647_15_gram772_run24Rows.map Grid.ofRows
private theorem box36647_15_gram772_run24_eq : (box36647_15_gram772_run16.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a842969276)) = box36647_15_gram772_run24 := by decide +kernel

private def box36647_15_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram772_run24.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a342))).map Grid.toRows)
private def box36647_15_gram772_run32 : Option (Grid 11) := box36647_15_gram772_run32Rows.map Grid.ofRows
private theorem box36647_15_gram772_run32_eq : (box36647_15_gram772_run24.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a342)) = box36647_15_gram772_run32 := by decide +kernel

private def box36647_15_gram772_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram772_run32.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a495))).map Grid.toRows)
private def box36647_15_gram772_run40 : Option (Grid 11) := box36647_15_gram772_run40Rows.map Grid.ofRows
private theorem box36647_15_gram772_run40_eq : (box36647_15_gram772_run32.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a495)) = box36647_15_gram772_run40 := by decide +kernel

private def box36647_15_gram772_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram772_run40.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942))).map Grid.toRows)
private def box36647_15_gram772_run48 : Option (Grid 11) := box36647_15_gram772_run48Rows.map Grid.ofRows
private theorem box36647_15_gram772_run48_eq : (box36647_15_gram772_run40.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a08380439562a942)) = box36647_15_gram772_run48 := by decide +kernel

private def box36647_15_gram772_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram772_run48.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_15_gram772_run56 : Option (Grid 11) := box36647_15_gram772_run56Rows.map Grid.ofRows
private theorem box36647_15_gram772_run56_eq : (box36647_15_gram772_run48.bind (run row36647Orientation.signs 1 0xa120)) = box36647_15_gram772_run56 := by decide +kernel

private theorem box36647_15_gram772_run : box36647_15_gram770_right.bind (run row36647Orientation.signs 57 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465a2656594956492544372a45242514051) = box36647_15_gram772_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465a2656594956492544372a45242514051 box36647_15_gram772_run0_eq (run_from_eq row36647Orientation.signs 8 41 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465 box36647_15_gram772_run8_eq (run_from_eq row36647Orientation.signs 8 33 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a472 box36647_15_gram772_run16_eq (run_from_eq row36647Orientation.signs 8 25 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a842969276 box36647_15_gram772_run24_eq (run_from_eq row36647Orientation.signs 8 17 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a342 box36647_15_gram772_run32_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a495 box36647_15_gram772_run40_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a210a19591542154a08380439562a942 box36647_15_gram772_run48_eq (box36647_15_gram772_run56_eq)))))))

def box36647_15_gram772 : Tree 11 := .close 57 0xa120a210a19591542154a08380439562a942a3424051a0215021327043a84296a49532a4925421549562a452a052a942a3427042a96142514051327043a84296927676a561942194a964925491546154a4725062a752a452a34270424296a7657465a2656594956492544372a45242514051
private theorem box36647_15_gram772_checked : box36647_15_gram772.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram770_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram772_run (by decide +kernel)

def box36647_15_gram770 : Tree 11 := .split 14 0x429692547496427676a5a75242517496429621a57465a26595647652 4 5 (41473249224938) box36647_15_gram771 box36647_15_gram772
private theorem box36647_15_gram770_checked : box36647_15_gram770.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram756_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram770_run box36647_15_gram770_left_eq box36647_15_gram770_right_eq box36647_15_gram771_checked box36647_15_gram772_checked

def box36647_15_gram756 : Tree 11 := .split 0 0x0 5 6 (176538294099918) box36647_15_gram757 box36647_15_gram770
theorem box36647_15_gram756_checked : box36647_15_gram756.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram734_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram756_run box36647_15_gram756_left_eq box36647_15_gram756_right_eq box36647_15_gram757_checked box36647_15_gram770_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

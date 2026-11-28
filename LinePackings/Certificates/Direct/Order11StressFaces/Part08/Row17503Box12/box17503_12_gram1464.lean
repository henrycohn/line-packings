module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1442_right.bind (run row17503Orientation.signs 4 0x938191a451a4a031))).map Grid.toRows)
private def box17503_12_gram1464_run0 : Option (Grid 11) := box17503_12_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1464_run0_eq : (box17503_12_gram1442_right.bind (run row17503Orientation.signs 4 0x938191a451a4a031)) = box17503_12_gram1464_run0 := by decide +kernel

private theorem box17503_12_gram1464_run : box17503_12_gram1442_right.bind (run row17503Orientation.signs 4 0x938191a451a4a031) = box17503_12_gram1464_run0 :=
  box17503_12_gram1464_run0_eq

private def box17503_12_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1464_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
private def box17503_12_gram1464_left : Option (Grid 11) := box17503_12_gram1464_leftRows.map Grid.ofRows
private theorem box17503_12_gram1464_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1464_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1464_left := by decide +kernel

private def box17503_12_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1464_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
private def box17503_12_gram1464_right : Option (Grid 11) := box17503_12_gram1464_rightRows.map Grid.ofRows
private theorem box17503_12_gram1464_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1464_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1464_right := by decide +kernel

private def box17503_12_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1464_left.bind (run row17503Orientation.signs 8 0x54a19031503153a891a851a887a184a1a381))).map Grid.toRows)
private def box17503_12_gram1465_run0 : Option (Grid 11) := box17503_12_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1465_run0_eq : (box17503_12_gram1464_left.bind (run row17503Orientation.signs 8 0x54a19031503153a891a851a887a184a1a381)) = box17503_12_gram1465_run0 := by decide +kernel

private def box17503_12_gram1465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1465_run0.bind (run row17503Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box17503_12_gram1465_run8 : Option (Grid 11) := box17503_12_gram1465_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1465_run8_eq : (box17503_12_gram1465_run0.bind (run row17503Orientation.signs 1 0x54a1)) = box17503_12_gram1465_run8 := by decide +kernel

private theorem box17503_12_gram1465_run : box17503_12_gram1464_left.bind (run row17503Orientation.signs 9 0x54a19031503153a891a851a887a184a1a381) = box17503_12_gram1465_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x54a19031503153a891a851a887a184a1a381 box17503_12_gram1465_run0_eq (box17503_12_gram1465_run8_eq)

private def box17503_12_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1465_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1465_left : Option (Grid 11) := box17503_12_gram1465_leftRows.map Grid.ofRows
private theorem box17503_12_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1465_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1465_left := by decide +kernel

private def box17503_12_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1465_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1465_right : Option (Grid 11) := box17503_12_gram1465_rightRows.map Grid.ofRows
private theorem box17503_12_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1465_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1465_right := by decide +kernel

private def box17503_12_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1465_left.bind (run row17503Orientation.signs 4 0x9543938143818031))).map Grid.toRows)
private def box17503_12_gram1466_run0 : Option (Grid 11) := box17503_12_gram1466_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1466_run0_eq : (box17503_12_gram1465_left.bind (run row17503Orientation.signs 4 0x9543938143818031)) = box17503_12_gram1466_run0 := by decide +kernel

private theorem box17503_12_gram1466_run : box17503_12_gram1465_left.bind (run row17503Orientation.signs 4 0x9543938143818031) = box17503_12_gram1466_run0 :=
  box17503_12_gram1466_run0_eq

private def box17503_12_gram1466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1466_run0 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1466_left : Option (Grid 11) := box17503_12_gram1466_leftRows.map Grid.ofRows
private theorem box17503_12_gram1466_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1466_run0 0 0 1 10 (143883837093418) false = box17503_12_gram1466_left := by decide +kernel

private def box17503_12_gram1466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1466_run0 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1466_right : Option (Grid 11) := box17503_12_gram1466_rightRows.map Grid.ofRows
private theorem box17503_12_gram1466_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1466_run0 0 0 1 10 (143883837093418) true = box17503_12_gram1466_right := by decide +kernel

private def box17503_12_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1466_left.bind (run row17503Orientation.signs 8 0x905292a1908121a0a28582a095a8a94360524381a25151a850a884a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram1467_run0 : Option (Grid 11) := box17503_12_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1467_run0_eq : (box17503_12_gram1466_left.bind (run row17503Orientation.signs 8 0x905292a1908121a0a28582a095a8a94360524381a25151a850a884a1a381a081a941)) = box17503_12_gram1467_run0 := by decide +kernel

private def box17503_12_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1467_run0.bind (run row17503Orientation.signs 8 0x905292a1908121a0a28582a095a8a9436052))).map Grid.toRows)
private def box17503_12_gram1467_run8 : Option (Grid 11) := box17503_12_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1467_run8_eq : (box17503_12_gram1467_run0.bind (run row17503Orientation.signs 8 0x905292a1908121a0a28582a095a8a9436052)) = box17503_12_gram1467_run8 := by decide +kernel

private def box17503_12_gram1467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1467_run8.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_12_gram1467_run16 : Option (Grid 11) := box17503_12_gram1467_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1467_run16_eq : (box17503_12_gram1467_run8.bind (run row17503Orientation.signs 1 0x9052)) = box17503_12_gram1467_run16 := by decide +kernel

private theorem box17503_12_gram1467_run : box17503_12_gram1466_left.bind (run row17503Orientation.signs 17 0x905292a1908121a0a28582a095a8a94360524381a25151a850a884a1a381a081a941) = box17503_12_gram1467_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x905292a1908121a0a28582a095a8a94360524381a25151a850a884a1a381a081a941 box17503_12_gram1467_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1908121a0a28582a095a8a9436052 box17503_12_gram1467_run8_eq (box17503_12_gram1467_run16_eq))

private def box17503_12_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1467_run16 0 0 8 10 (-94175265809090) false).map Grid.toRows)
private def box17503_12_gram1467_left : Option (Grid 11) := box17503_12_gram1467_leftRows.map Grid.ofRows
private theorem box17503_12_gram1467_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1467_run16 0 0 8 10 (-94175265809090) false = box17503_12_gram1467_left := by decide +kernel

private def box17503_12_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1467_run16 0 0 8 10 (-94175265809090) true).map Grid.toRows)
private def box17503_12_gram1467_right : Option (Grid 11) := box17503_12_gram1467_rightRows.map Grid.ofRows
private theorem box17503_12_gram1467_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1467_run16 0 0 8 10 (-94175265809090) true = box17503_12_gram1467_right := by decide +kernel

private def box17503_12_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1467_left.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a2857183a94387a140a1a3819381a0819180))).map Grid.toRows)
private def box17503_12_gram1468_run0 : Option (Grid 11) := box17503_12_gram1468_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1468_run0_eq : (box17503_12_gram1467_left.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a2857183a94387a140a1a3819381a0819180)) = box17503_12_gram1468_run0 := by decide +kernel

private def box17503_12_gram1468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1468_run0.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a285))).map Grid.toRows)
private def box17503_12_gram1468_run8 : Option (Grid 11) := box17503_12_gram1468_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1468_run8_eq : (box17503_12_gram1468_run0.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a285)) = box17503_12_gram1468_run8 := by decide +kernel

private def box17503_12_gram1468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1468_run8.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0))).map Grid.toRows)
private def box17503_12_gram1468_run16 : Option (Grid 11) := box17503_12_gram1468_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1468_run16_eq : (box17503_12_gram1468_run8.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0)) = box17503_12_gram1468_run16 := by decide +kernel

private def box17503_12_gram1468_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1468_run16.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120))).map Grid.toRows)
private def box17503_12_gram1468_run24 : Option (Grid 11) := box17503_12_gram1468_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1468_run24_eq : (box17503_12_gram1468_run16.bind (run row17503Orientation.signs 8 0x907297627062605292a1908165717261725121306120)) = box17503_12_gram1468_run24 := by decide +kernel

private def box17503_12_gram1468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1468_run24.bind (run row17503Orientation.signs 3 0x907297627062))).map Grid.toRows)
private def box17503_12_gram1468_run32 : Option (Grid 11) := box17503_12_gram1468_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1468_run32_eq : (box17503_12_gram1468_run24.bind (run row17503Orientation.signs 3 0x907297627062)) = box17503_12_gram1468_run32 := by decide +kernel

private theorem box17503_12_gram1468_run : box17503_12_gram1467_left.bind (run row17503Orientation.signs 35 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a2857183a94387a140a1a3819381a0819180) = box17503_12_gram1468_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a2857183a94387a140a1a3819381a0819180 box17503_12_gram1468_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a285 box17503_12_gram1468_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0 box17503_12_gram1468_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x907297627062605292a1908165717261725121306120 box17503_12_gram1468_run24_eq (box17503_12_gram1468_run32_eq))))

def box17503_12_gram1468 : Tree 11 := .close 35 0x907297627062605292a1908165717261725121306120321032a882956194605297a175a121a0648064a995a891a851a850a886a7a2857183a94387a140a1a3819381a0819180
private theorem box17503_12_gram1468_checked : box17503_12_gram1468.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1467_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1468_run (by decide +kernel)

private def box17503_12_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1467_right.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a37183a94384a1a3819381a08182a09180))).map Grid.toRows)
private def box17503_12_gram1469_run0 : Option (Grid 11) := box17503_12_gram1469_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1469_run0_eq : (box17503_12_gram1467_right.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a37183a94384a1a3819381a08182a09180)) = box17503_12_gram1469_run0 := by decide +kernel

private def box17503_12_gram1469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1469_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a3))).map Grid.toRows)
private def box17503_12_gram1469_run8 : Option (Grid 11) := box17503_12_gram1469_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1469_run8_eq : (box17503_12_gram1469_run0.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a3)) = box17503_12_gram1469_run8 := by decide +kernel

private def box17503_12_gram1469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1469_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a14381))).map Grid.toRows)
private def box17503_12_gram1469_run16 : Option (Grid 11) := box17503_12_gram1469_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1469_run16_eq : (box17503_12_gram1469_run8.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a14381)) = box17503_12_gram1469_run16 := by decide +kernel

private def box17503_12_gram1469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1469_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a2856194))).map Grid.toRows)
private def box17503_12_gram1469_run24 : Option (Grid 11) := box17503_12_gram1469_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1469_run24_eq : (box17503_12_gram1469_run16.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a2856194)) = box17503_12_gram1469_run24 := by decide +kernel

private def box17503_12_gram1469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1469_run24.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a2809180))).map Grid.toRows)
private def box17503_12_gram1469_run32 : Option (Grid 11) := box17503_12_gram1469_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1469_run32_eq : (box17503_12_gram1469_run24.bind (run row17503Orientation.signs 8 0x7192976297a192a1a27172617251a941a2809180)) = box17503_12_gram1469_run32 := by decide +kernel

private def box17503_12_gram1469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1469_run32.bind (run row17503Orientation.signs 2 0x71929762))).map Grid.toRows)
private def box17503_12_gram1469_run40 : Option (Grid 11) := box17503_12_gram1469_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1469_run40_eq : (box17503_12_gram1469_run32.bind (run row17503Orientation.signs 2 0x71929762)) = box17503_12_gram1469_run40 := by decide +kernel

private theorem box17503_12_gram1469_run : box17503_12_gram1467_right.bind (run row17503Orientation.signs 42 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a37183a94384a1a3819381a08182a09180) = box17503_12_gram1469_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a37183a94384a1a3819381a08182a09180 box17503_12_gram1469_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a3 box17503_12_gram1469_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a14381 box17503_12_gram1469_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a2856194 box17503_12_gram1469_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x7192976297a192a1a27172617251a941a2809180 box17503_12_gram1469_run32_eq (box17503_12_gram1469_run40_eq)))))

def box17503_12_gram1469 : Tree 11 := .close 42 0x7192976297a192a1a27172617251a941a280918021306120321082a932a88295a28561947183a9439052605287a175a192a1438182a021a064a995a893a850a8a28587a37183a94384a1a3819381a08182a09180
private theorem box17503_12_gram1469_checked : box17503_12_gram1469.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1467_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1469_run (by decide +kernel)

def box17503_12_gram1467 : Tree 11 := .split 17 0x905292a1908121a0a28582a095a8a94360524381a25151a850a884a1a381a081a941 8 10 (-94175265809090) box17503_12_gram1468 box17503_12_gram1469
private theorem box17503_12_gram1467_checked : box17503_12_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1466_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1467_run box17503_12_gram1467_left_eq box17503_12_gram1467_right_eq box17503_12_gram1468_checked box17503_12_gram1469_checked

private def box17503_12_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1466_right.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7718387a184a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_12_gram1470_run0 : Option (Grid 11) := box17503_12_gram1470_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1470_run0_eq : (box17503_12_gram1466_right.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7718387a184a140a1a381a081a941a031)) = box17503_12_gram1470_run0 := by decide +kernel

private def box17503_12_gram1470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1470_run0.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7))).map Grid.toRows)
private def box17503_12_gram1470_run8 : Option (Grid 11) := box17503_12_gram1470_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1470_run8_eq : (box17503_12_gram1470_run0.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7)) = box17503_12_gram1470_run8 := by decide +kernel

private def box17503_12_gram1470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1470_run8.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4))).map Grid.toRows)
private def box17503_12_gram1470_run16 : Option (Grid 11) := box17503_12_gram1470_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1470_run16_eq : (box17503_12_gram1470_run8.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4)) = box17503_12_gram1470_run16 := by decide +kernel

private def box17503_12_gram1470_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1470_run16.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571))).map Grid.toRows)
private def box17503_12_gram1470_run24 : Option (Grid 11) := box17503_12_gram1470_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1470_run24_eq : (box17503_12_gram1470_run16.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571)) = box17503_12_gram1470_run24 := by decide +kernel

private def box17503_12_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1470_run24.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a16571))).map Grid.toRows)
private def box17503_12_gram1470_run32 : Option (Grid 11) := box17503_12_gram1470_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1470_run32_eq : (box17503_12_gram1470_run24.bind (run row17503Orientation.signs 8 0x209692856094906260526571648082406120429661946084605292a16571)) = box17503_12_gram1470_run32 := by decide +kernel

private def box17503_12_gram1470_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1470_run32.bind (run row17503Orientation.signs 7 0x2096928560949062605265716480))).map Grid.toRows)
private def box17503_12_gram1470_run40 : Option (Grid 11) := box17503_12_gram1470_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1470_run40_eq : (box17503_12_gram1470_run32.bind (run row17503Orientation.signs 7 0x2096928560949062605265716480)) = box17503_12_gram1470_run40 := by decide +kernel

private theorem box17503_12_gram1470_run : box17503_12_gram1466_right.bind (run row17503Orientation.signs 47 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7718387a184a140a1a381a081a941a031) = box17503_12_gram1470_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7718387a184a140a1a381a081a941a031 box17503_12_gram1470_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7 box17503_12_gram1470_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4 box17503_12_gram1470_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571 box17503_12_gram1470_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x209692856094906260526571648082406120429661946084605292a16571 box17503_12_gram1470_run32_eq (box17503_12_gram1470_run40_eq)))))

def box17503_12_gram1470 : Tree 11 := .close 47 0x209692856094906260526571648082406120429661946084605292a1657142516480612095a86052908186716571a2516120619475a164802150519891a4a9436052438195a891a851a850a886a7718387a184a140a1a381a081a941a031
private theorem box17503_12_gram1470_checked : box17503_12_gram1470.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1466_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1470_run (by decide +kernel)

def box17503_12_gram1466 : Tree 11 := .split 4 0x9543938143818031 1 10 (143883837093418) box17503_12_gram1467 box17503_12_gram1470
private theorem box17503_12_gram1466_checked : box17503_12_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1465_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1466_run box17503_12_gram1466_left_eq box17503_12_gram1466_right_eq box17503_12_gram1467_checked box17503_12_gram1470_checked

private def box17503_12_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1465_right.bind (run row17503Orientation.signs 8 0x86715198619464a995a860529381a94191a861a850a87183954387a193814381a0818031))).map Grid.toRows)
private def box17503_12_gram1471_run0 : Option (Grid 11) := box17503_12_gram1471_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1471_run0_eq : (box17503_12_gram1465_right.bind (run row17503Orientation.signs 8 0x86715198619464a995a860529381a94191a861a850a87183954387a193814381a0818031)) = box17503_12_gram1471_run0 := by decide +kernel

private def box17503_12_gram1471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1471_run0.bind (run row17503Orientation.signs 8 0x86715198619464a995a860529381a94191a861a8))).map Grid.toRows)
private def box17503_12_gram1471_run8 : Option (Grid 11) := box17503_12_gram1471_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1471_run8_eq : (box17503_12_gram1471_run0.bind (run row17503Orientation.signs 8 0x86715198619464a995a860529381a94191a861a8)) = box17503_12_gram1471_run8 := by decide +kernel

private def box17503_12_gram1471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1471_run8.bind (run row17503Orientation.signs 2 0x86715198))).map Grid.toRows)
private def box17503_12_gram1471_run16 : Option (Grid 11) := box17503_12_gram1471_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1471_run16_eq : (box17503_12_gram1471_run8.bind (run row17503Orientation.signs 2 0x86715198)) = box17503_12_gram1471_run16 := by decide +kernel

private theorem box17503_12_gram1471_run : box17503_12_gram1465_right.bind (run row17503Orientation.signs 18 0x86715198619464a995a860529381a94191a861a850a87183954387a193814381a0818031) = box17503_12_gram1471_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x86715198619464a995a860529381a94191a861a850a87183954387a193814381a0818031 box17503_12_gram1471_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x86715198619464a995a860529381a94191a861a8 box17503_12_gram1471_run8_eq (box17503_12_gram1471_run16_eq))

private def box17503_12_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1471_run16 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1471_left : Option (Grid 11) := box17503_12_gram1471_leftRows.map Grid.ofRows
private theorem box17503_12_gram1471_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1471_run16 0 0 1 10 (143883837093418) false = box17503_12_gram1471_left := by decide +kernel

private def box17503_12_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1471_run16 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1471_right : Option (Grid 11) := box17503_12_gram1471_rightRows.map Grid.ofRows
private theorem box17503_12_gram1471_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1471_run16 0 0 1 10 (143883837093418) true = box17503_12_gram1471_right := by decide +kernel

private def box17503_12_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1471_left.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a850a875a184a154a140a1a381a941a031))).map Grid.toRows)
private def box17503_12_gram1472_run0 : Option (Grid 11) := box17503_12_gram1472_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1472_run0_eq : (box17503_12_gram1471_left.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a850a875a184a154a140a1a381a941a031)) = box17503_12_gram1472_run0 := by decide +kernel

private def box17503_12_gram1472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1472_run0.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a8))).map Grid.toRows)
private def box17503_12_gram1472_run8 : Option (Grid 11) := box17503_12_gram1472_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1472_run8_eq : (box17503_12_gram1472_run0.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a8)) = box17503_12_gram1472_run8 := by decide +kernel

private def box17503_12_gram1472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1472_run8.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043))).map Grid.toRows)
private def box17503_12_gram1472_run16 : Option (Grid 11) := box17503_12_gram1472_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1472_run16_eq : (box17503_12_gram1472_run8.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043)) = box17503_12_gram1472_run16 := by decide +kernel

private def box17503_12_gram1472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1472_run16.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a25142516480))).map Grid.toRows)
private def box17503_12_gram1472_run24 : Option (Grid 11) := box17503_12_gram1472_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1472_run24_eq : (box17503_12_gram1472_run16.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a25142516480)) = box17503_12_gram1472_run24 := by decide +kernel

private def box17503_12_gram1472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1472_run24.bind (run row17503Orientation.signs 8 0x312021766194325461526571725164802130612042963295619492436052867165716480612032104296))).map Grid.toRows)
private def box17503_12_gram1472_run32 : Option (Grid 11) := box17503_12_gram1472_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1472_run32_eq : (box17503_12_gram1472_run24.bind (run row17503Orientation.signs 8 0x312021766194325461526571725164802130612042963295619492436052867165716480612032104296)) = box17503_12_gram1472_run32 := by decide +kernel

private def box17503_12_gram1472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1472_run32.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194))).map Grid.toRows)
private def box17503_12_gram1472_run40 : Option (Grid 11) := box17503_12_gram1472_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1472_run40_eq : (box17503_12_gram1472_run32.bind (run row17503Orientation.signs 8 0x3120217661943254615265717251648021306120429632956194)) = box17503_12_gram1472_run40 := by decide +kernel

private def box17503_12_gram1472_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1472_run40.bind (run row17503Orientation.signs 5 0x31202176619432546152))).map Grid.toRows)
private def box17503_12_gram1472_run48 : Option (Grid 11) := box17503_12_gram1472_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1472_run48_eq : (box17503_12_gram1472_run40.bind (run row17503Orientation.signs 5 0x31202176619432546152)) = box17503_12_gram1472_run48 := by decide +kernel

private theorem box17503_12_gram1472_run : box17503_12_gram1471_left.bind (run row17503Orientation.signs 53 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a850a875a184a154a140a1a381a941a031) = box17503_12_gram1472_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a850a875a184a154a140a1a381a941a031 box17503_12_gram1472_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a8 box17503_12_gram1472_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043 box17503_12_gram1472_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a25142516480 box17503_12_gram1472_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x312021766194325461526571725164802130612042963295619492436052867165716480612032104296 box17503_12_gram1472_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x3120217661943254615265717251648021306120429632956194 box17503_12_gram1472_run40_eq (box17503_12_gram1472_run48_eq))))))

def box17503_12_gram1472 : Tree 11 := .close 53 0x3120217661943254615265717251648021306120429632956194924360528671657164806120321042966194605292a186716571a2514251648021506194605286716571648061945043605254a16571435164a995a853a851a850a875a184a154a140a1a381a941a031
private theorem box17503_12_gram1472_checked : box17503_12_gram1472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1471_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1472_run (by decide +kernel)

private def box17503_12_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1471_right.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a175a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_12_gram1473_run0 : Option (Grid 11) := box17503_12_gram1473_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1473_run0_eq : (box17503_12_gram1471_right.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a175a184a154a140a1a381a081a941a031)) = box17503_12_gram1473_run0 := by decide +kernel

private def box17503_12_gram1473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1473_run0.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a1))).map Grid.toRows)
private def box17503_12_gram1473_run8 : Option (Grid 11) := box17503_12_gram1473_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1473_run8_eq : (box17503_12_gram1473_run0.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a1)) = box17503_12_gram1473_run8 := by decide +kernel

private def box17503_12_gram1473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1473_run8.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a8))).map Grid.toRows)
private def box17503_12_gram1473_run16 : Option (Grid 11) := box17503_12_gram1473_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1473_run16_eq : (box17503_12_gram1473_run8.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a8)) = box17503_12_gram1473_run16 := by decide +kernel

private def box17503_12_gram1473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1473_run16.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a38491))).map Grid.toRows)
private def box17503_12_gram1473_run24 : Option (Grid 11) := box17503_12_gram1473_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1473_run24_eq : (box17503_12_gram1473_run16.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a38491)) = box17503_12_gram1473_run24 := by decide +kernel

private def box17503_12_gram1473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1473_run24.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a251725165214280))).map Grid.toRows)
private def box17503_12_gram1473_run32 : Option (Grid 11) := box17503_12_gram1473_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1473_run32_eq : (box17503_12_gram1473_run24.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a251725165214280)) = box17503_12_gram1473_run32 := by decide +kernel

private def box17503_12_gram1473_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1473_run32.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a1))).map Grid.toRows)
private def box17503_12_gram1473_run40 : Option (Grid 11) := box17503_12_gram1473_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1473_run40_eq : (box17503_12_gram1473_run32.bind (run row17503Orientation.signs 8 0x93213280824021308420321032a921a9429682a58295645354a1)) = box17503_12_gram1473_run40 := by decide +kernel

private def box17503_12_gram1473_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1473_run40.bind (run row17503Orientation.signs 5 0x93213280824021308420))).map Grid.toRows)
private def box17503_12_gram1473_run48 : Option (Grid 11) := box17503_12_gram1473_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1473_run48_eq : (box17503_12_gram1473_run40.bind (run row17503Orientation.signs 5 0x93213280824021308420)) = box17503_12_gram1473_run48 := by decide +kernel

private theorem box17503_12_gram1473_run : box17503_12_gram1471_right.bind (run row17503Orientation.signs 53 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a175a184a154a140a1a381a081a941a031) = box17503_12_gram1473_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a175a184a154a140a1a381a081a941a031 box17503_12_gram1473_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a1 box17503_12_gram1473_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a8 box17503_12_gram1473_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a38491 box17503_12_gram1473_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a251725165214280 box17503_12_gram1473_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x93213280824021308420321032a921a9429682a58295645354a1 box17503_12_gram1473_run40_eq (box17503_12_gram1473_run48_eq))))))

def box17503_12_gram1473 : Tree 11 := .close 53 0x93213280824021308420321032a921a9429682a58295645354a192a1a27172614351a2517251652142802130321095a882953295619492a384919381a2514251a9416480215095a853a891a861a851a850a886a791a451a487a175a184a154a140a1a381a081a941a031
private theorem box17503_12_gram1473_checked : box17503_12_gram1473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1471_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1473_run (by decide +kernel)

def box17503_12_gram1471 : Tree 11 := .split 18 0x86715198619464a995a860529381a94191a861a850a87183954387a193814381a0818031 1 10 (143883837093418) box17503_12_gram1472 box17503_12_gram1473
private theorem box17503_12_gram1471_checked : box17503_12_gram1471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1465_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1471_run box17503_12_gram1471_left_eq box17503_12_gram1471_right_eq box17503_12_gram1472_checked box17503_12_gram1473_checked

def box17503_12_gram1465 : Tree 11 := .split 9 0x54a19031503153a891a851a887a184a1a381 1 8 (163608991697155) box17503_12_gram1466 box17503_12_gram1471
private theorem box17503_12_gram1465_checked : box17503_12_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1464_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1465_run box17503_12_gram1465_left_eq box17503_12_gram1465_right_eq box17503_12_gram1466_checked box17503_12_gram1471_checked

private def box17503_12_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1464_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_12_gram1474_run0 : Option (Grid 11) := box17503_12_gram1474_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1474_run0_eq : (box17503_12_gram1464_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_12_gram1474_run0 := by decide +kernel

private theorem box17503_12_gram1474_run : box17503_12_gram1464_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_12_gram1474_run0 :=
  box17503_12_gram1474_run0_eq

private def box17503_12_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1474_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1474_left : Option (Grid 11) := box17503_12_gram1474_leftRows.map Grid.ofRows
private theorem box17503_12_gram1474_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1474_run0 0 0 1 8 (163608991697155) false = box17503_12_gram1474_left := by decide +kernel

private def box17503_12_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1474_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1474_right : Option (Grid 11) := box17503_12_gram1474_rightRows.map Grid.ofRows
private theorem box17503_12_gram1474_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1474_run0 0 0 1 8 (163608991697155) true = box17503_12_gram1474_right := by decide +kernel

private def box17503_12_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1474_left.bind (run row17503Orientation.signs 8 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1475_run0 : Option (Grid 11) := box17503_12_gram1475_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1475_run0_eq : (box17503_12_gram1474_left.bind (run row17503Orientation.signs 8 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031)) = box17503_12_gram1475_run0 := by decide +kernel

private def box17503_12_gram1475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1475_run0.bind (run row17503Orientation.signs 8 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a251))).map Grid.toRows)
private def box17503_12_gram1475_run8 : Option (Grid 11) := box17503_12_gram1475_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1475_run8_eq : (box17503_12_gram1475_run0.bind (run row17503Orientation.signs 8 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a251)) = box17503_12_gram1475_run8 := by decide +kernel

private def box17503_12_gram1475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1475_run8.bind (run row17503Orientation.signs 7 0x95a893a8a2859285a94382a095a8))).map Grid.toRows)
private def box17503_12_gram1475_run16 : Option (Grid 11) := box17503_12_gram1475_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1475_run16_eq : (box17503_12_gram1475_run8.bind (run row17503Orientation.signs 7 0x95a893a8a2859285a94382a095a8)) = box17503_12_gram1475_run16 := by decide +kernel

private theorem box17503_12_gram1475_run : box17503_12_gram1474_left.bind (run row17503Orientation.signs 23 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031) = box17503_12_gram1475_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031 box17503_12_gram1475_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a251 box17503_12_gram1475_run8_eq (box17503_12_gram1475_run16_eq))

private def box17503_12_gram1475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1475_run16 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1475_left : Option (Grid 11) := box17503_12_gram1475_leftRows.map Grid.ofRows
private theorem box17503_12_gram1475_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1475_run16 0 0 1 10 (143883837093418) false = box17503_12_gram1475_left := by decide +kernel

private def box17503_12_gram1475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1475_run16 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1475_right : Option (Grid 11) := box17503_12_gram1475_rightRows.map Grid.ofRows
private theorem box17503_12_gram1475_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1475_run16 0 0 1 10 (143883837093418) true = box17503_12_gram1475_right := by decide +kernel

private def box17503_12_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1475_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1213032a993a8a285a943438182a084a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1476_run0 : Option (Grid 11) := box17503_12_gram1476_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1476_run0_eq : (box17503_12_gram1475_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1213032a993a8a285a943438182a084a140a1a381a081)) = box17503_12_gram1476_run0 := by decide +kernel

private def box17503_12_gram1476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1476_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1213032a993a8))).map Grid.toRows)
private def box17503_12_gram1476_run8 : Option (Grid 11) := box17503_12_gram1476_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1476_run8_eq : (box17503_12_gram1476_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a1213032a993a8)) = box17503_12_gram1476_run8 := by decide +kernel

private theorem box17503_12_gram1476_run : box17503_12_gram1475_left.bind (run row17503Orientation.signs 16 0x8094409390a2905292a1213032a993a8a285a943438182a084a140a1a381a081) = box17503_12_gram1476_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094409390a2905292a1213032a993a8a285a943438182a084a140a1a381a081 box17503_12_gram1476_run0_eq (box17503_12_gram1476_run8_eq)

def box17503_12_gram1476 : Tree 11 := .close 16 0x8094409390a2905292a1213032a993a8a285a943438182a084a140a1a381a081
private theorem box17503_12_gram1476_checked : box17503_12_gram1476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1475_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1476_run (by decide +kernel)

private def box17503_12_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1475_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a891a4a943905284a140a1a381a0819081))).map Grid.toRows)
private def box17503_12_gram1477_run0 : Option (Grid 11) := box17503_12_gram1477_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1477_run0_eq : (box17503_12_gram1475_right.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a891a4a943905284a140a1a381a0819081)) = box17503_12_gram1477_run0 := by decide +kernel

private def box17503_12_gram1477_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1477_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a8))).map Grid.toRows)
private def box17503_12_gram1477_run8 : Option (Grid 11) := box17503_12_gram1477_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1477_run8_eq : (box17503_12_gram1477_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a8)) = box17503_12_gram1477_run8 := by decide +kernel

private def box17503_12_gram1477_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1477_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a1))).map Grid.toRows)
private def box17503_12_gram1477_run16 : Option (Grid 11) := box17503_12_gram1477_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1477_run16_eq : (box17503_12_gram1477_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a1)) = box17503_12_gram1477_run16 := by decide +kernel

private def box17503_12_gram1477_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1477_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130))).map Grid.toRows)
private def box17503_12_gram1477_run24 : Option (Grid 11) := box17503_12_gram1477_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1477_run24_eq : (box17503_12_gram1477_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130)) = box17503_12_gram1477_run24 := by decide +kernel

private def box17503_12_gram1477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1477_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a8))).map Grid.toRows)
private def box17503_12_gram1477_run32 : Option (Grid 11) := box17503_12_gram1477_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1477_run32_eq : (box17503_12_gram1477_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a8)) = box17503_12_gram1477_run32 := by decide +kernel

private def box17503_12_gram1477_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1477_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1))).map Grid.toRows)
private def box17503_12_gram1477_run40 : Option (Grid 11) := box17503_12_gram1477_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1477_run40_eq : (box17503_12_gram1477_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a94098a28591a490a2a09292a1)) = box17503_12_gram1477_run40 := by decide +kernel

private def box17503_12_gram1477_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1477_run40.bind (run row17503Orientation.signs 3 0x842084104210))).map Grid.toRows)
private def box17503_12_gram1477_run48 : Option (Grid 11) := box17503_12_gram1477_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1477_run48_eq : (box17503_12_gram1477_run40.bind (run row17503Orientation.signs 3 0x842084104210)) = box17503_12_gram1477_run48 := by decide +kernel

private theorem box17503_12_gram1477_run : box17503_12_gram1475_right.bind (run row17503Orientation.signs 51 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a891a4a943905284a140a1a381a0819081) = box17503_12_gram1477_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a891a4a943905284a140a1a381a0819081 box17503_12_gram1477_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a8 box17503_12_gram1477_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a1 box17503_12_gram1477_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130 box17503_12_gram1477_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a8 box17503_12_gram1477_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x84208410421082a921a94098a28591a490a2a09292a1 box17503_12_gram1477_run40_eq (box17503_12_gram1477_run48_eq))))))

def box17503_12_gram1477 : Tree 11 := .close 51 0x84208410421082a921a94098a28591a490a2a09292a1a2514251a94191802130321032a993a85198829591a4905292a1a94191802130321032a995a893a8a285a943905292a14381908182a021a0918095a893a851a891a4a943905284a140a1a381a0819081
private theorem box17503_12_gram1477_checked : box17503_12_gram1477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1475_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1477_run (by decide +kernel)

def box17503_12_gram1475 : Tree 11 := .split 23 0x95a893a8a2859285a94382a095a893a8a285a94382a0954354a14381a25153a851a850a884a1a3819381a0818031 1 10 (143883837093418) box17503_12_gram1476 box17503_12_gram1477
private theorem box17503_12_gram1475_checked : box17503_12_gram1475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1474_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1475_run box17503_12_gram1475_left_eq box17503_12_gram1475_right_eq box17503_12_gram1476_checked box17503_12_gram1477_checked

private def box17503_12_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1474_right.bind (run row17503Orientation.signs 8 0x954354a153a851a850a1a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram1478_run0 : Option (Grid 11) := box17503_12_gram1478_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1478_run0_eq : (box17503_12_gram1474_right.bind (run row17503Orientation.signs 8 0x954354a153a851a850a1a3814381a08184318031)) = box17503_12_gram1478_run0 := by decide +kernel

private def box17503_12_gram1478_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1478_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_12_gram1478_run8 : Option (Grid 11) := box17503_12_gram1478_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1478_run8_eq : (box17503_12_gram1478_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_12_gram1478_run8 := by decide +kernel

private theorem box17503_12_gram1478_run : box17503_12_gram1474_right.bind (run row17503Orientation.signs 10 0x954354a153a851a850a1a3814381a08184318031) = box17503_12_gram1478_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a153a851a850a1a3814381a08184318031 box17503_12_gram1478_run0_eq (box17503_12_gram1478_run8_eq)

private def box17503_12_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1478_run8 0 0 1 10 (143883837093418) false).map Grid.toRows)
private def box17503_12_gram1478_left : Option (Grid 11) := box17503_12_gram1478_leftRows.map Grid.ofRows
private theorem box17503_12_gram1478_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1478_run8 0 0 1 10 (143883837093418) false = box17503_12_gram1478_left := by decide +kernel

private def box17503_12_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1478_run8 0 0 1 10 (143883837093418) true).map Grid.toRows)
private def box17503_12_gram1478_right : Option (Grid 11) := box17503_12_gram1478_rightRows.map Grid.ofRows
private theorem box17503_12_gram1478_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1478_run8 0 0 1 10 (143883837093418) true = box17503_12_gram1478_right := by decide +kernel

private def box17503_12_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1478_left.bind (run row17503Orientation.signs 8 0x829592a1a25121a095a893a8a94393a8a9434381a25151a884a1a381a081))).map Grid.toRows)
private def box17503_12_gram1479_run0 : Option (Grid 11) := box17503_12_gram1479_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1479_run0_eq : (box17503_12_gram1478_left.bind (run row17503Orientation.signs 8 0x829592a1a25121a095a893a8a94393a8a9434381a25151a884a1a381a081)) = box17503_12_gram1479_run0 := by decide +kernel

private def box17503_12_gram1479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1479_run0.bind (run row17503Orientation.signs 7 0x829592a1a25121a095a893a8a943))).map Grid.toRows)
private def box17503_12_gram1479_run8 : Option (Grid 11) := box17503_12_gram1479_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1479_run8_eq : (box17503_12_gram1479_run0.bind (run row17503Orientation.signs 7 0x829592a1a25121a095a893a8a943)) = box17503_12_gram1479_run8 := by decide +kernel

private theorem box17503_12_gram1479_run : box17503_12_gram1478_left.bind (run row17503Orientation.signs 15 0x829592a1a25121a095a893a8a94393a8a9434381a25151a884a1a381a081) = box17503_12_gram1479_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x829592a1a25121a095a893a8a94393a8a9434381a25151a884a1a381a081 box17503_12_gram1479_run0_eq (box17503_12_gram1479_run8_eq)

private def box17503_12_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1479_run8 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1479_left : Option (Grid 11) := box17503_12_gram1479_leftRows.map Grid.ofRows
private theorem box17503_12_gram1479_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1479_run8 0 0 8 10 (-81748122988008) false = box17503_12_gram1479_left := by decide +kernel

private def box17503_12_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1479_run8 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1479_right : Option (Grid 11) := box17503_12_gram1479_rightRows.map Grid.ofRows
private theorem box17503_12_gram1479_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1479_run8 0 0 8 10 (-81748122988008) true = box17503_12_gram1479_right := by decide +kernel

private def box17503_12_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1479_left.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8a285a94384a192a1a381a081a25121a0))).map Grid.toRows)
private def box17503_12_gram1480_run0 : Option (Grid 11) := box17503_12_gram1480_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1480_run0_eq : (box17503_12_gram1479_left.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8a285a94384a192a1a381a081a25121a0)) = box17503_12_gram1480_run0 := by decide +kernel

private def box17503_12_gram1480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1480_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8))).map Grid.toRows)
private def box17503_12_gram1480_run8 : Option (Grid 11) := box17503_12_gram1480_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1480_run8_eq : (box17503_12_gram1480_run0.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8)) = box17503_12_gram1480_run8 := by decide +kernel

private def box17503_12_gram1480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1480_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a943))).map Grid.toRows)
private def box17503_12_gram1480_run16 : Option (Grid 11) := box17503_12_gram1480_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1480_run16_eq : (box17503_12_gram1480_run8.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a943)) = box17503_12_gram1480_run16 := by decide +kernel

private def box17503_12_gram1480_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1480_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a251))).map Grid.toRows)
private def box17503_12_gram1480_run24 : Option (Grid 11) := box17503_12_gram1480_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1480_run24_eq : (box17503_12_gram1480_run16.bind (run row17503Orientation.signs 8 0xa921a28091802130321082a932a882a58295a285a943905292a1a251)) = box17503_12_gram1480_run24 := by decide +kernel

private def box17503_12_gram1480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1480_run24.bind (run row17503Orientation.signs 6 0xa921a28091802130321082a9))).map Grid.toRows)
private def box17503_12_gram1480_run32 : Option (Grid 11) := box17503_12_gram1480_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1480_run32_eq : (box17503_12_gram1480_run24.bind (run row17503Orientation.signs 6 0xa921a28091802130321082a9)) = box17503_12_gram1480_run32 := by decide +kernel

private theorem box17503_12_gram1480_run : box17503_12_gram1479_left.bind (run row17503Orientation.signs 38 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8a285a94384a192a1a381a081a25121a0) = box17503_12_gram1480_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8a285a94384a192a1a381a081a25121a0 box17503_12_gram1480_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8 box17503_12_gram1480_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a943 box17503_12_gram1480_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a28091802130321082a932a882a58295a285a943905292a1a251 box17503_12_gram1480_run24_eq (box17503_12_gram1480_run32_eq))))

def box17503_12_gram1480 : Tree 11 := .close 38 0xa921a28091802130321082a932a882a58295a285a943905292a1a2512130321095a893a832a882a58295a9434381a25121a095a893a891a851a850a8a285a94384a192a1a381a081a25121a0
private theorem box17503_12_gram1480_checked : box17503_12_gram1480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1479_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1480_run (by decide +kernel)

private def box17503_12_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1479_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1481_run0 : Option (Grid 11) := box17503_12_gram1481_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1481_run0_eq : (box17503_12_gram1479_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a851a850a8a285a94384a140a1a381a081)) = box17503_12_gram1481_run0 := by decide +kernel

private def box17503_12_gram1481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1481_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a8))).map Grid.toRows)
private def box17503_12_gram1481_run8 : Option (Grid 11) := box17503_12_gram1481_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1481_run8_eq : (box17503_12_gram1481_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a8)) = box17503_12_gram1481_run8 := by decide +kernel

private def box17503_12_gram1481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1481_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a88295))).map Grid.toRows)
private def box17503_12_gram1481_run16 : Option (Grid 11) := box17503_12_gram1481_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1481_run16_eq : (box17503_12_gram1481_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a88295)) = box17503_12_gram1481_run16 := by decide +kernel

private def box17503_12_gram1481_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1481_run16.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_12_gram1481_run24 : Option (Grid 11) := box17503_12_gram1481_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1481_run24_eq : (box17503_12_gram1481_run16.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_12_gram1481_run24 := by decide +kernel

private theorem box17503_12_gram1481_run : box17503_12_gram1479_right.bind (run row17503Orientation.signs 26 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a851a850a8a285a94384a140a1a381a081) = box17503_12_gram1481_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a851a850a8a285a94384a140a1a381a081 box17503_12_gram1481_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a8 box17503_12_gram1481_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a1a25150212130321032a88295 box17503_12_gram1481_run16_eq (box17503_12_gram1481_run24_eq)))

def box17503_12_gram1481 : Tree 11 := .close 26 0x80944093905292a1a25150212130321032a88295a2859285a94382a021a095a893a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_12_gram1481_checked : box17503_12_gram1481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1479_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1481_run (by decide +kernel)

def box17503_12_gram1479 : Tree 11 := .split 15 0x829592a1a25121a095a893a8a94393a8a9434381a25151a884a1a381a081 8 10 (-81748122988008) box17503_12_gram1480 box17503_12_gram1481
private theorem box17503_12_gram1479_checked : box17503_12_gram1479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1478_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1479_run box17503_12_gram1479_left_eq box17503_12_gram1479_right_eq box17503_12_gram1480_checked box17503_12_gram1481_checked

private def box17503_12_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1478_right.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a891a451a4718387a184a1a381a081a031))).map Grid.toRows)
private def box17503_12_gram1482_run0 : Option (Grid 11) := box17503_12_gram1482_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1482_run0_eq : (box17503_12_gram1478_right.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a891a451a4718387a184a1a381a081a031)) = box17503_12_gram1482_run0 := by decide +kernel

private def box17503_12_gram1482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1482_run0.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a8))).map Grid.toRows)
private def box17503_12_gram1482_run8 : Option (Grid 11) := box17503_12_gram1482_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1482_run8_eq : (box17503_12_gram1482_run0.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a8)) = box17503_12_gram1482_run8 := by decide +kernel

private def box17503_12_gram1482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1482_run8.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a8))).map Grid.toRows)
private def box17503_12_gram1482_run16 : Option (Grid 11) := box17503_12_gram1482_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1482_run16_eq : (box17503_12_gram1482_run8.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a8)) = box17503_12_gram1482_run16 := by decide +kernel

private def box17503_12_gram1482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1482_run16.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8))).map Grid.toRows)
private def box17503_12_gram1482_run24 : Option (Grid 11) := box17503_12_gram1482_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1482_run24_eq : (box17503_12_gram1482_run16.bind (run row17503Orientation.signs 8 0x829592a1a2853210829592a1a251215095a8)) = box17503_12_gram1482_run24 := by decide +kernel

private def box17503_12_gram1482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1482_run24.bind (run row17503Orientation.signs 1 0x8295))).map Grid.toRows)
private def box17503_12_gram1482_run32 : Option (Grid 11) := box17503_12_gram1482_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1482_run32_eq : (box17503_12_gram1482_run24.bind (run row17503Orientation.signs 1 0x8295)) = box17503_12_gram1482_run32 := by decide +kernel

private theorem box17503_12_gram1482_run : box17503_12_gram1478_right.bind (run row17503Orientation.signs 33 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a891a451a4718387a184a1a381a081a031) = box17503_12_gram1482_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a891a451a4718387a184a1a381a081a031 box17503_12_gram1482_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a8 box17503_12_gram1482_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a8 box17503_12_gram1482_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x829592a1a2853210829592a1a251215095a8 box17503_12_gram1482_run24_eq (box17503_12_gram1482_run32_eq))))

private def box17503_12_gram1482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1482_run32 0 0 8 10 (-81748122988008) false).map Grid.toRows)
private def box17503_12_gram1482_left : Option (Grid 11) := box17503_12_gram1482_leftRows.map Grid.ofRows
private theorem box17503_12_gram1482_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1482_run32 0 0 8 10 (-81748122988008) false = box17503_12_gram1482_left := by decide +kernel

private def box17503_12_gram1482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1482_run32 0 0 8 10 (-81748122988008) true).map Grid.toRows)
private def box17503_12_gram1482_right : Option (Grid 11) := box17503_12_gram1482_rightRows.map Grid.ofRows
private theorem box17503_12_gram1482_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1482_run32 0 0 8 10 (-81748122988008) true = box17503_12_gram1482_right := by decide +kernel

private def box17503_12_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1482_left.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a782a5a28591a4a94387a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1483_run0 : Option (Grid 11) := box17503_12_gram1483_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1483_run0_eq : (box17503_12_gram1482_left.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a782a5a28591a4a94387a140a1a381a081)) = box17503_12_gram1483_run0 := by decide +kernel

private def box17503_12_gram1483_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1483_run0.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a7))).map Grid.toRows)
private def box17503_12_gram1483_run8 : Option (Grid 11) := box17503_12_gram1483_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1483_run8_eq : (box17503_12_gram1483_run0.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a7)) = box17503_12_gram1483_run8 := by decide +kernel

private def box17503_12_gram1483_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1483_run8.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a9))).map Grid.toRows)
private def box17503_12_gram1483_run16 : Option (Grid 11) := box17503_12_gram1483_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1483_run16_eq : (box17503_12_gram1483_run8.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a9)) = box17503_12_gram1483_run16 := by decide +kernel

private def box17503_12_gram1483_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1483_run16.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194))).map Grid.toRows)
private def box17503_12_gram1483_run24 : Option (Grid 11) := box17503_12_gram1483_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1483_run24_eq : (box17503_12_gram1483_run16.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194)) = box17503_12_gram1483_run24 := by decide +kernel

private def box17503_12_gram1483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1483_run24.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130))).map Grid.toRows)
private def box17503_12_gram1483_run32 : Option (Grid 11) := box17503_12_gram1483_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1483_run32_eq : (box17503_12_gram1483_run24.bind (run row17503Orientation.signs 8 0x609460544093645360929052605254a192a1a251652150212130)) = box17503_12_gram1483_run32 := by decide +kernel

private def box17503_12_gram1483_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1483_run32.bind (run row17503Orientation.signs 5 0x60946054409364536092))).map Grid.toRows)
private def box17503_12_gram1483_run40 : Option (Grid 11) := box17503_12_gram1483_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1483_run40_eq : (box17503_12_gram1483_run32.bind (run row17503Orientation.signs 5 0x60946054409364536092)) = box17503_12_gram1483_run40 := by decide +kernel

private theorem box17503_12_gram1483_run : box17503_12_gram1482_left.bind (run row17503Orientation.signs 45 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a782a5a28591a4a94387a140a1a381a081) = box17503_12_gram1483_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a782a5a28591a4a94387a140a1a381a081 box17503_12_gram1483_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a7 box17503_12_gram1483_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a9 box17503_12_gram1483_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194 box17503_12_gram1483_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x609460544093645360929052605254a192a1a251652150212130 box17503_12_gram1483_run32_eq (box17503_12_gram1483_run40_eq)))))

def box17503_12_gram1483 : Tree 11 := .close 45 0x609460544093645360929052605254a192a1a251652150212130321095a893a832a8659882a582956194a94392a1938190814351a251213064a995a853a832a891a861a851a850a886a782a5a28591a4a94387a140a1a381a081
private theorem box17503_12_gram1483_checked : box17503_12_gram1483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1482_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1483_run (by decide +kernel)

private def box17503_12_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1482_right.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1484_run0 : Option (Grid 11) := box17503_12_gram1484_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1484_run0_eq : (box17503_12_gram1482_right.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a851a850a8a285a94384a140a1a381a081)) = box17503_12_gram1484_run0 := by decide +kernel

private def box17503_12_gram1484_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1484_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a8))).map Grid.toRows)
private def box17503_12_gram1484_run8 : Option (Grid 11) := box17503_12_gram1484_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1484_run8_eq : (box17503_12_gram1484_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a8)) = box17503_12_gram1484_run8 := by decide +kernel

private def box17503_12_gram1484_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1484_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a1))).map Grid.toRows)
private def box17503_12_gram1484_run16 : Option (Grid 11) := box17503_12_gram1484_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1484_run16_eq : (box17503_12_gram1484_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a1)) = box17503_12_gram1484_run16 := by decide +kernel

private def box17503_12_gram1484_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1484_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8))).map Grid.toRows)
private def box17503_12_gram1484_run24 : Option (Grid 11) := box17503_12_gram1484_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1484_run24_eq : (box17503_12_gram1484_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251648091802130321095a832a8)) = box17503_12_gram1484_run24 := by decide +kernel

private def box17503_12_gram1484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1484_run24.bind (run row17503Orientation.signs 7 0x312032a8217682a5829561946152))).map Grid.toRows)
private def box17503_12_gram1484_run32 : Option (Grid 11) := box17503_12_gram1484_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1484_run32_eq : (box17503_12_gram1484_run24.bind (run row17503Orientation.signs 7 0x312032a8217682a5829561946152)) = box17503_12_gram1484_run32 := by decide +kernel

private theorem box17503_12_gram1484_run : box17503_12_gram1482_right.bind (run row17503Orientation.signs 39 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a851a850a8a285a94384a140a1a381a081) = box17503_12_gram1484_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a851a850a8a285a94384a140a1a381a081 box17503_12_gram1484_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a8 box17503_12_gram1484_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a1 box17503_12_gram1484_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a8217682a5829561946152a2517251648091802130321095a832a8 box17503_12_gram1484_run24_eq (box17503_12_gram1484_run32_eq))))

def box17503_12_gram1484 : Tree 11 := .close 39 0x312032a8217682a5829561946152a2517251648091802130321095a832a8659886a7a6978295a9439052605275a192a143819081a25121a097a895a893a851a850a8a285a94384a140a1a381a081
private theorem box17503_12_gram1484_checked : box17503_12_gram1484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1482_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1484_run (by decide +kernel)

def box17503_12_gram1482 : Tree 11 := .split 33 0x829592a1a2853210829592a1a251215095a8a28551a4a9439381829554a192a195a891a4a94393814381a25191a851a850a891a451a4718387a184a1a381a081a031 8 10 (-81748122988008) box17503_12_gram1483 box17503_12_gram1484
private theorem box17503_12_gram1482_checked : box17503_12_gram1482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1478_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1482_run box17503_12_gram1482_left_eq box17503_12_gram1482_right_eq box17503_12_gram1483_checked box17503_12_gram1484_checked

def box17503_12_gram1478 : Tree 11 := .split 10 0x954354a153a851a850a1a3814381a08184318031 1 10 (143883837093418) box17503_12_gram1479 box17503_12_gram1482
private theorem box17503_12_gram1478_checked : box17503_12_gram1478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1474_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1478_run box17503_12_gram1478_left_eq box17503_12_gram1478_right_eq box17503_12_gram1479_checked box17503_12_gram1482_checked

def box17503_12_gram1474 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (163608991697155) box17503_12_gram1475 box17503_12_gram1478
private theorem box17503_12_gram1474_checked : box17503_12_gram1474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1464_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1474_run box17503_12_gram1474_left_eq box17503_12_gram1474_right_eq box17503_12_gram1475_checked box17503_12_gram1478_checked

def box17503_12_gram1464 : Tree 11 := .split 4 0x938191a451a4a031 8 10 (-87961694398549) box17503_12_gram1465 box17503_12_gram1474
theorem box17503_12_gram1464_checked : box17503_12_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1442_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1464_run box17503_12_gram1464_left_eq box17503_12_gram1464_right_eq box17503_12_gram1465_checked box17503_12_gram1474_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

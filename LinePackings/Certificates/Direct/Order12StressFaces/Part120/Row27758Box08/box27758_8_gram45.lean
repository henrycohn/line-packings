module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box08.Bounds

/-! # Gram checks for row 27758 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_8_gram45_run : box27758_8_gram29_right.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram29_right :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram29_right

private def box27758_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram29_right 0 0 1 9 (90492627072818) false).map Grid.toRows)
private def box27758_8_gram45_left : Option (Grid 12) := box27758_8_gram45_leftRows.map Grid.ofRows
private theorem box27758_8_gram45_left_eq : splitChild? row27758Orientation.signs box27758_8_gram29_right 0 0 1 9 (90492627072818) false = box27758_8_gram45_left := by decide +kernel

private def box27758_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram29_right 0 0 1 9 (90492627072818) true).map Grid.toRows)
private def box27758_8_gram45_right : Option (Grid 12) := box27758_8_gram45_rightRows.map Grid.ofRows
private theorem box27758_8_gram45_right_eq : splitChild? row27758Orientation.signs box27758_8_gram29_right 0 0 1 9 (90492627072818) true = box27758_8_gram45_right := by decide +kernel

private def box27758_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram45_left.bind (run row27758Orientation.signs 32 0xa495859381938093a062954073205210705460939153905375918491978197415341403195402130439180915091327073947054819391535341759143915091))).map Grid.toRows)
private def box27758_8_gram46_run0 : Option (Grid 12) := box27758_8_gram46_run0Rows.map Grid.ofRows
private theorem box27758_8_gram46_run0_eq : (box27758_8_gram45_left.bind (run row27758Orientation.signs 32 0xa495859381938093a062954073205210705460939153905375918491978197415341403195402130439180915091327073947054819391535341759143915091)) = box27758_8_gram46_run0 := by decide +kernel

private theorem box27758_8_gram46_run : box27758_8_gram45_left.bind (run row27758Orientation.signs 32 0xa495859381938093a062954073205210705460939153905375918491978197415341403195402130439180915091327073947054819391535341759143915091) = box27758_8_gram46_run0 :=
  box27758_8_gram46_run0_eq

private def box27758_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram46_run0 0 0 4 6 (-49124060435796) false).map Grid.toRows)
private def box27758_8_gram46_left : Option (Grid 12) := box27758_8_gram46_leftRows.map Grid.ofRows
private theorem box27758_8_gram46_left_eq : splitChild? row27758Orientation.signs box27758_8_gram46_run0 0 0 4 6 (-49124060435796) false = box27758_8_gram46_left := by decide +kernel

private def box27758_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram46_run0 0 0 4 6 (-49124060435796) true).map Grid.toRows)
private def box27758_8_gram46_right : Option (Grid 12) := box27758_8_gram46_rightRows.map Grid.ofRows
private theorem box27758_8_gram46_right_eq : splitChild? row27758Orientation.signs box27758_8_gram46_run0 0 0 4 6 (-49124060435796) true = box27758_8_gram46_right := by decide +kernel

private def box27758_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram46_left.bind (run row27758Orientation.signs 30 0x85baa896b590a950b9a8a896a051a950a084a064a154b072a450a896a051a950a154a450a051a154a450a495a062a051a95086946094a064a154a051))).map Grid.toRows)
private def box27758_8_gram47_run0 : Option (Grid 12) := box27758_8_gram47_run0Rows.map Grid.ofRows
private theorem box27758_8_gram47_run0_eq : (box27758_8_gram46_left.bind (run row27758Orientation.signs 30 0x85baa896b590a950b9a8a896a051a950a084a064a154b072a450a896a051a950a154a450a051a154a450a495a062a051a95086946094a064a154a051)) = box27758_8_gram47_run0 := by decide +kernel

private theorem box27758_8_gram47_run : box27758_8_gram46_left.bind (run row27758Orientation.signs 30 0x85baa896b590a950b9a8a896a051a950a084a064a154b072a450a896a051a950a154a450a051a154a450a495a062a051a95086946094a064a154a051) = box27758_8_gram47_run0 :=
  box27758_8_gram47_run0_eq

def box27758_8_gram47 : Tree 12 := .close 30 0x85baa896b590a950b9a8a896a051a950a084a064a154b072a450a896a051a950a154a450a051a154a450a495a062a051a95086946094a064a154a051
private theorem box27758_8_gram47_checked : box27758_8_gram47.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram47_run (by decide +kernel)

private def box27758_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram46_right.bind (run row27758Orientation.signs 32 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a15452732173763232505210a495736452737632a950325021305210736452737632a051325021307364a1545273763232505210a495a950213073647632a051325052a6869476946594))).map Grid.toRows)
private def box27758_8_gram48_run0 : Option (Grid 12) := box27758_8_gram48_run0Rows.map Grid.ofRows
private theorem box27758_8_gram48_run0_eq : (box27758_8_gram46_right.bind (run row27758Orientation.signs 32 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a15452732173763232505210a495736452737632a950325021305210736452737632a051325021307364a1545273763232505210a495a950213073647632a051325052a6869476946594)) = box27758_8_gram48_run0 := by decide +kernel

private def box27758_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram48_run0.bind (run row27758Orientation.signs 32 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a1545273217376323250))).map Grid.toRows)
private def box27758_8_gram48_run32 : Option (Grid 12) := box27758_8_gram48_run32Rows.map Grid.ofRows
private theorem box27758_8_gram48_run32_eq : (box27758_8_gram48_run0.bind (run row27758Orientation.signs 32 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a1545273217376323250)) = box27758_8_gram48_run32 := by decide +kernel

private def box27758_8_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram48_run32.bind (run row27758Orientation.signs 9 0x829673645273925376325231925032502130))).map Grid.toRows)
private def box27758_8_gram48_run64 : Option (Grid 12) := box27758_8_gram48_run64Rows.map Grid.ofRows
private theorem box27758_8_gram48_run64_eq : (box27758_8_gram48_run32.bind (run row27758Orientation.signs 9 0x829673645273925376325231925032502130)) = box27758_8_gram48_run64 := by decide +kernel

private theorem box27758_8_gram48_run : box27758_8_gram46_right.bind (run row27758Orientation.signs 73 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a15452732173763232505210a495736452737632a950325021305210736452737632a051325021307364a1545273763232505210a495a950213073647632a051325052a6869476946594) = box27758_8_gram48_run64 :=
  run_from_eq row27758Orientation.signs 32 41 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a15452732173763232505210a495736452737632a950325021305210736452737632a051325021307364a1545273763232505210a495a950213073647632a051325052a6869476946594 box27758_8_gram48_run0_eq (run_from_eq row27758Orientation.signs 32 9 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a1545273217376323250 box27758_8_gram48_run32_eq (box27758_8_gram48_run64_eq))

private def box27758_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram48_run64 0 0 1 9 (72990561830809) false).map Grid.toRows)
private def box27758_8_gram48_left : Option (Grid 12) := box27758_8_gram48_leftRows.map Grid.ofRows
private theorem box27758_8_gram48_left_eq : splitChild? row27758Orientation.signs box27758_8_gram48_run64 0 0 1 9 (72990561830809) false = box27758_8_gram48_left := by decide +kernel

private def box27758_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram48_run64 0 0 1 9 (72990561830809) true).map Grid.toRows)
private def box27758_8_gram48_right : Option (Grid 12) := box27758_8_gram48_rightRows.map Grid.ofRows
private theorem box27758_8_gram48_right_eq : splitChild? row27758Orientation.signs box27758_8_gram48_run64 0 0 1 9 (72990561830809) true = box27758_8_gram48_right := by decide +kernel

private def box27758_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram48_left.bind (run row27758Orientation.signs 14 0x85baa896b5848593849343915341a950954091535391439150914091))).map Grid.toRows)
private def box27758_8_gram49_run0 : Option (Grid 12) := box27758_8_gram49_run0Rows.map Grid.ofRows
private theorem box27758_8_gram49_run0_eq : (box27758_8_gram48_left.bind (run row27758Orientation.signs 14 0x85baa896b5848593849343915341a950954091535391439150914091)) = box27758_8_gram49_run0 := by decide +kernel

private theorem box27758_8_gram49_run : box27758_8_gram48_left.bind (run row27758Orientation.signs 14 0x85baa896b5848593849343915341a950954091535391439150914091) = box27758_8_gram49_run0 :=
  box27758_8_gram49_run0_eq

def box27758_8_gram49 : Tree 12 := .close 14 0x85baa896b5848593849343915341a950954091535391439150914091
private theorem box27758_8_gram49_checked : box27758_8_gram49.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram49_run (by decide +kernel)

private def box27758_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram48_right.bind (run row27758Orientation.signs 32 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632759184919781b971a05153414031a950925032508230213073205210a296b1847364705481935273b18276327591849143918091509197819741925032502130))).map Grid.toRows)
private def box27758_8_gram50_run0 : Option (Grid 12) := box27758_8_gram50_run0Rows.map Grid.ofRows
private theorem box27758_8_gram50_run0_eq : (box27758_8_gram48_right.bind (run row27758Orientation.signs 32 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632759184919781b971a05153414031a950925032508230213073205210a296b1847364705481935273b18276327591849143918091509197819741925032502130)) = box27758_8_gram50_run0 := by decide +kernel

private def box27758_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram50_run0.bind (run row27758Orientation.signs 32 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632))).map Grid.toRows)
private def box27758_8_gram50_run32 : Option (Grid 12) := box27758_8_gram50_run32Rows.map Grid.ofRows
private theorem box27758_8_gram50_run32_eq : (box27758_8_gram50_run0.bind (run row27758Orientation.signs 32 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632)) = box27758_8_gram50_run32 := by decide +kernel

private def box27758_8_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram50_run32.bind (run row27758Orientation.signs 32 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210))).map Grid.toRows)
private def box27758_8_gram50_run64 : Option (Grid 12) := box27758_8_gram50_run64Rows.map Grid.ofRows
private theorem box27758_8_gram50_run64_eq : (box27758_8_gram50_run32.bind (run row27758Orientation.signs 32 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210)) = box27758_8_gram50_run64 := by decide +kernel

private def box27758_8_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram50_run64.bind (run row27758Orientation.signs 16 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085ba))).map Grid.toRows)
private def box27758_8_gram50_run96 : Option (Grid 12) := box27758_8_gram50_run96Rows.map Grid.ofRows
private theorem box27758_8_gram50_run96_eq : (box27758_8_gram50_run64.bind (run row27758Orientation.signs 16 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085ba)) = box27758_8_gram50_run96 := by decide +kernel

private theorem box27758_8_gram50_run : box27758_8_gram48_right.bind (run row27758Orientation.signs 112 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632759184919781b971a05153414031a950925032508230213073205210a296b1847364705481935273b18276327591849143918091509197819741925032502130) = box27758_8_gram50_run96 :=
  run_from_eq row27758Orientation.signs 32 80 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632759184919781b971a05153414031a950925032508230213073205210a296b1847364705481935273b18276327591849143918091509197819741925032502130 box27758_8_gram50_run0_eq (run_from_eq row27758Orientation.signs 32 48 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632 box27758_8_gram50_run32_eq (run_from_eq row27758Orientation.signs 32 16 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210 box27758_8_gram50_run64_eq (box27758_8_gram50_run96_eq)))

def box27758_8_gram50 : Tree 12 := .close 112 0x65a3a38282a552a3a263a382a852a3525231a321a390a95032502130521085baa398a896a2968296a15452739253a182a052b5325231a950a4509250325021305210b398b287a296829673645273a0527632b9715231a9509250325021305210a296a986a49565947364b18352739253b182a0527632874185415231a950925032509540213073205210b398a8968296869473647054527321739053a0527632759184919781b971a05153414031a950925032508230213073205210a296b1847364705481935273b18276327591849143918091509197819741925032502130
private theorem box27758_8_gram50_checked : box27758_8_gram50.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram50_run (by decide +kernel)

def box27758_8_gram48 : Tree 12 := .split 73 0x8296736452739253763252319250325021307364527376325231325021307364a15452737632523132502130a4957364527376325231a950325021305273a0515231325021307364a15452732173763232505210a495736452737632a950325021305210736452737632a051325021307364a1545273763232505210a495a950213073647632a051325052a6869476946594 1 9 (72990561830809) box27758_8_gram49 box27758_8_gram50
private theorem box27758_8_gram48_checked : box27758_8_gram48.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram48_run box27758_8_gram48_left_eq box27758_8_gram48_right_eq box27758_8_gram49_checked box27758_8_gram50_checked

def box27758_8_gram46 : Tree 12 := .split 32 0xa495859381938093a062954073205210705460939153905375918491978197415341403195402130439180915091327073947054819391535341759143915091 4 6 (-49124060435796) box27758_8_gram47 box27758_8_gram48
private theorem box27758_8_gram46_checked : box27758_8_gram46.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram46_run box27758_8_gram46_left_eq box27758_8_gram46_right_eq box27758_8_gram47_checked box27758_8_gram48_checked

private def box27758_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram45_right.bind (run row27758Orientation.signs 3 0x619343915091))).map Grid.toRows)
private def box27758_8_gram51_run0 : Option (Grid 12) := box27758_8_gram51_run0Rows.map Grid.ofRows
private theorem box27758_8_gram51_run0_eq : (box27758_8_gram45_right.bind (run row27758Orientation.signs 3 0x619343915091)) = box27758_8_gram51_run0 := by decide +kernel

private theorem box27758_8_gram51_run : box27758_8_gram45_right.bind (run row27758Orientation.signs 3 0x619343915091) = box27758_8_gram51_run0 :=
  box27758_8_gram51_run0_eq

private def box27758_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram51_run0 0 0 4 6 (-49124060435796) false).map Grid.toRows)
private def box27758_8_gram51_left : Option (Grid 12) := box27758_8_gram51_leftRows.map Grid.ofRows
private theorem box27758_8_gram51_left_eq : splitChild? row27758Orientation.signs box27758_8_gram51_run0 0 0 4 6 (-49124060435796) false = box27758_8_gram51_left := by decide +kernel

private def box27758_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram51_run0 0 0 4 6 (-49124060435796) true).map Grid.toRows)
private def box27758_8_gram51_right : Option (Grid 12) := box27758_8_gram51_rightRows.map Grid.ofRows
private theorem box27758_8_gram51_right_eq : splitChild? row27758Orientation.signs box27758_8_gram51_run0 0 0 4 6 (-49124060435796) true = box27758_8_gram51_right := by decide +kernel

private theorem box27758_8_gram52_run : box27758_8_gram51_left.bind (run row27758Orientation.signs 0 0x0) = box27758_8_gram51_left :=
  run_from_zero row27758Orientation.signs 0 box27758_8_gram51_left

private def box27758_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram51_left 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27758_8_gram52_left : Option (Grid 12) := box27758_8_gram52_leftRows.map Grid.ofRows
private theorem box27758_8_gram52_left_eq : splitChild? row27758Orientation.signs box27758_8_gram51_left 0 0 1 9 (109929323610833) false = box27758_8_gram52_left := by decide +kernel

private def box27758_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram51_left 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27758_8_gram52_right : Option (Grid 12) := box27758_8_gram52_rightRows.map Grid.ofRows
private theorem box27758_8_gram52_right_eq : splitChild? row27758Orientation.signs box27758_8_gram51_left 0 0 1 9 (109929323610833) true = box27758_8_gram52_right := by decide +kernel

private def box27758_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram52_left.bind (run row27758Orientation.signs 30 0xa49570947054859390537591809185418490954097649053809132709540762070946094705490537591978153414031736481934391509197419541))).map Grid.toRows)
private def box27758_8_gram53_run0 : Option (Grid 12) := box27758_8_gram53_run0Rows.map Grid.ofRows
private theorem box27758_8_gram53_run0_eq : (box27758_8_gram52_left.bind (run row27758Orientation.signs 30 0xa49570947054859390537591809185418490954097649053809132709540762070946094705490537591978153414031736481934391509197419541)) = box27758_8_gram53_run0 := by decide +kernel

private theorem box27758_8_gram53_run : box27758_8_gram52_left.bind (run row27758Orientation.signs 30 0xa49570947054859390537591809185418490954097649053809132709540762070946094705490537591978153414031736481934391509197419541) = box27758_8_gram53_run0 :=
  box27758_8_gram53_run0_eq

private def box27758_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram53_run0 0 0 4 6 (-60408970854733) false).map Grid.toRows)
private def box27758_8_gram53_left : Option (Grid 12) := box27758_8_gram53_leftRows.map Grid.ofRows
private theorem box27758_8_gram53_left_eq : splitChild? row27758Orientation.signs box27758_8_gram53_run0 0 0 4 6 (-60408970854733) false = box27758_8_gram53_left := by decide +kernel

private def box27758_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram53_run0 0 0 4 6 (-60408970854733) true).map Grid.toRows)
private def box27758_8_gram53_right : Option (Grid 12) := box27758_8_gram53_rightRows.map Grid.ofRows
private theorem box27758_8_gram53_right_eq : splitChild? row27758Orientation.signs box27758_8_gram53_run0 0 0 4 6 (-60408970854733) true = box27758_8_gram53_right := by decide +kernel

private def box27758_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram53_left.bind (run row27758Orientation.signs 32 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364527352637632a0513250a165657473645273526376323250657473645273526375913250762052a671947094657497647364a062526121606540762061946094))).map Grid.toRows)
private def box27758_8_gram54_run0 : Option (Grid 12) := box27758_8_gram54_run0Rows.map Grid.ofRows
private theorem box27758_8_gram54_run0_eq : (box27758_8_gram53_left.bind (run row27758Orientation.signs 32 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364527352637632a0513250a165657473645273526376323250657473645273526375913250762052a671947094657497647364a062526121606540762061946094)) = box27758_8_gram54_run0 := by decide +kernel

private def box27758_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram54_run0.bind (run row27758Orientation.signs 32 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364))).map Grid.toRows)
private def box27758_8_gram54_run32 : Option (Grid 12) := box27758_8_gram54_run32Rows.map Grid.ofRows
private theorem box27758_8_gram54_run32_eq : (box27758_8_gram54_run0.bind (run row27758Orientation.signs 32 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364)) = box27758_8_gram54_run32 := by decide +kernel

private def box27758_8_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram54_run32.bind (run row27758Orientation.signs 5 0x208686a582a580a560a5))).map Grid.toRows)
private def box27758_8_gram54_run64 : Option (Grid 12) := box27758_8_gram54_run64Rows.map Grid.ofRows
private theorem box27758_8_gram54_run64_eq : (box27758_8_gram54_run32.bind (run row27758Orientation.signs 5 0x208686a582a580a560a5)) = box27758_8_gram54_run64 := by decide +kernel

private theorem box27758_8_gram54_run : box27758_8_gram53_left.bind (run row27758Orientation.signs 69 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364527352637632a0513250a165657473645273526376323250657473645273526375913250762052a671947094657497647364a062526121606540762061946094) = box27758_8_gram54_run64 :=
  run_from_eq row27758Orientation.signs 32 37 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364527352637632a0513250a165657473645273526376323250657473645273526375913250762052a671947094657497647364a062526121606540762061946094 box27758_8_gram54_run0_eq (run_from_eq row27758Orientation.signs 32 5 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364 box27758_8_gram54_run32_eq (box27758_8_gram54_run64_eq))

def box27758_8_gram54 : Tree 12 := .close 69 0x208686a582a580a560a5a085a065a084657465a352a35273a382a3527632a841a4503250a398a29682968695a165a08465747364527392537632a051a841a950a4503250a16565747364527352637632a0513250a165657473645273526376323250657473645273526375913250762052a671947094657497647364a062526121606540762061946094
private theorem box27758_8_gram54_checked : box27758_8_gram54.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram54_run (by decide +kernel)

private def box27758_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram53_right.bind (run row27758Orientation.signs 32 0x85a2a852a296829686a56574a8645273526392537632a841a950a4503250a16565745273526376327591a061a16565749764736476327591325071949764736452735263763232507364527352637632325052a673645263a062325065407620521052a686946194609465402130))).map Grid.toRows)
private def box27758_8_gram55_run0 : Option (Grid 12) := box27758_8_gram55_run0Rows.map Grid.ofRows
private theorem box27758_8_gram55_run0_eq : (box27758_8_gram53_right.bind (run row27758Orientation.signs 32 0x85a2a852a296829686a56574a8645273526392537632a841a950a4503250a16565745273526376327591a061a16565749764736476327591325071949764736452735263763232507364527352637632325052a673645263a062325065407620521052a686946194609465402130)) = box27758_8_gram55_run0 := by decide +kernel

private def box27758_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram55_run0.bind (run row27758Orientation.signs 23 0x85a2a852a296829686a56574a8645273526392537632a841a950a4503250a16565745273526376327591a061a165))).map Grid.toRows)
private def box27758_8_gram55_run32 : Option (Grid 12) := box27758_8_gram55_run32Rows.map Grid.ofRows
private theorem box27758_8_gram55_run32_eq : (box27758_8_gram55_run0.bind (run row27758Orientation.signs 23 0x85a2a852a296829686a56574a8645273526392537632a841a950a4503250a16565745273526376327591a061a165)) = box27758_8_gram55_run32 := by decide +kernel

private theorem box27758_8_gram55_run : box27758_8_gram53_right.bind (run row27758Orientation.signs 55 0x85a2a852a296829686a56574a8645273526392537632a841a950a4503250a16565745273526376327591a061a16565749764736476327591325071949764736452735263763232507364527352637632325052a673645263a062325065407620521052a686946194609465402130) = box27758_8_gram55_run32 :=
  run_from_eq row27758Orientation.signs 32 23 0x85a2a852a296829686a56574a8645273526392537632a841a950a4503250a16565745273526376327591a061a16565749764736476327591325071949764736452735263763232507364527352637632325052a673645263a062325065407620521052a686946194609465402130 box27758_8_gram55_run0_eq (box27758_8_gram55_run32_eq)

def box27758_8_gram55 : Tree 12 := .close 55 0x85a2a852a296829686a56574a8645273526392537632a841a950a4503250a16565745273526376327591a061a16565749764736476327591325071949764736452735263763232507364527352637632325052a673645263a062325065407620521052a686946194609465402130
private theorem box27758_8_gram55_checked : box27758_8_gram55.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram55_run (by decide +kernel)

def box27758_8_gram53 : Tree 12 := .split 30 0xa49570947054859390537591809185418490954097649053809132709540762070946094705490537591978153414031736481934391509197419541 4 6 (-60408970854733) box27758_8_gram54 box27758_8_gram55
private theorem box27758_8_gram53_checked : box27758_8_gram53.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram53_run box27758_8_gram53_left_eq box27758_8_gram53_right_eq box27758_8_gram54_checked box27758_8_gram55_checked

private def box27758_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram52_right.bind (run row27758Orientation.signs 6 0x874140318193439150919541))).map Grid.toRows)
private def box27758_8_gram56_run0 : Option (Grid 12) := box27758_8_gram56_run0Rows.map Grid.ofRows
private theorem box27758_8_gram56_run0_eq : (box27758_8_gram52_right.bind (run row27758Orientation.signs 6 0x874140318193439150919541)) = box27758_8_gram56_run0 := by decide +kernel

private theorem box27758_8_gram56_run : box27758_8_gram52_right.bind (run row27758Orientation.signs 6 0x874140318193439150919541) = box27758_8_gram56_run0 :=
  box27758_8_gram56_run0_eq

private def box27758_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram56_run0 0 0 4 6 (-60408970854733) false).map Grid.toRows)
private def box27758_8_gram56_left : Option (Grid 12) := box27758_8_gram56_leftRows.map Grid.ofRows
private theorem box27758_8_gram56_left_eq : splitChild? row27758Orientation.signs box27758_8_gram56_run0 0 0 4 6 (-60408970854733) false = box27758_8_gram56_left := by decide +kernel

private def box27758_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram56_run0 0 0 4 6 (-60408970854733) true).map Grid.toRows)
private def box27758_8_gram56_right : Option (Grid 12) := box27758_8_gram56_rightRows.map Grid.ofRows
private theorem box27758_8_gram56_right_eq : splitChild? row27758Orientation.signs box27758_8_gram56_run0 0 0 4 6 (-60408970854733) true = box27758_8_gram56_right := by decide +kernel

private def box27758_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram56_left.bind (run row27758Orientation.signs 2 0x65406094))).map Grid.toRows)
private def box27758_8_gram57_run0 : Option (Grid 12) := box27758_8_gram57_run0Rows.map Grid.ofRows
private theorem box27758_8_gram57_run0_eq : (box27758_8_gram56_left.bind (run row27758Orientation.signs 2 0x65406094)) = box27758_8_gram57_run0 := by decide +kernel

private theorem box27758_8_gram57_run : box27758_8_gram56_left.bind (run row27758Orientation.signs 2 0x65406094) = box27758_8_gram57_run0 :=
  box27758_8_gram57_run0_eq

private def box27758_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram57_run0 0 0 1 9 (119647671879840) false).map Grid.toRows)
private def box27758_8_gram57_left : Option (Grid 12) := box27758_8_gram57_leftRows.map Grid.ofRows
private theorem box27758_8_gram57_left_eq : splitChild? row27758Orientation.signs box27758_8_gram57_run0 0 0 1 9 (119647671879840) false = box27758_8_gram57_left := by decide +kernel

private def box27758_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram57_run0 0 0 1 9 (119647671879840) true).map Grid.toRows)
private def box27758_8_gram57_right : Option (Grid 12) := box27758_8_gram57_rightRows.map Grid.ofRows
private theorem box27758_8_gram57_right_eq : splitChild? row27758Orientation.signs box27758_8_gram57_run0 0 0 1 9 (119647671879840) true = box27758_8_gram57_right := by decide +kernel

private def box27758_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram57_left.bind (run row27758Orientation.signs 26 0x60a5a085a084a061a841a4506540a1656094a0628091a061854140316540a495a165659461946094819384914391509195419031))).map Grid.toRows)
private def box27758_8_gram58_run0 : Option (Grid 12) := box27758_8_gram58_run0Rows.map Grid.ofRows
private theorem box27758_8_gram58_run0_eq : (box27758_8_gram57_left.bind (run row27758Orientation.signs 26 0x60a5a085a084a061a841a4506540a1656094a0628091a061854140316540a495a165659461946094819384914391509195419031)) = box27758_8_gram58_run0 := by decide +kernel

private theorem box27758_8_gram58_run : box27758_8_gram57_left.bind (run row27758Orientation.signs 26 0x60a5a085a084a061a841a4506540a1656094a0628091a061854140316540a495a165659461946094819384914391509195419031) = box27758_8_gram58_run0 :=
  box27758_8_gram58_run0_eq

def box27758_8_gram58 : Tree 12 := .close 26 0x60a5a085a084a061a841a4506540a1656094a0628091a061854140316540a495a165659461946094819384914391509195419031
private theorem box27758_8_gram58_checked : box27758_8_gram58.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram58_run (by decide +kernel)

private def box27758_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram57_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a061a841a4506540a1656094859365936543a0628091a06153414031a495a16565946194609484934391509195419031))).map Grid.toRows)
private def box27758_8_gram59_run0 : Option (Grid 12) := box27758_8_gram59_run0Rows.map Grid.ofRows
private theorem box27758_8_gram59_run0_eq : (box27758_8_gram57_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a061a841a4506540a1656094859365936543a0628091a06153414031a495a16565946194609484934391509195419031)) = box27758_8_gram59_run0 := by decide +kernel

private theorem box27758_8_gram59_run : box27758_8_gram57_right.bind (run row27758Orientation.signs 27 0x60a5a085a084a061a841a4506540a1656094859365936543a0628091a06153414031a495a16565946194609484934391509195419031) = box27758_8_gram59_run0 :=
  box27758_8_gram59_run0_eq

def box27758_8_gram59 : Tree 12 := .close 27 0x60a5a085a084a061a841a4506540a1656094859365936543a0628091a06153414031a495a16565946194609484934391509195419031
private theorem box27758_8_gram59_checked : box27758_8_gram59.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram59_run (by decide +kernel)

def box27758_8_gram57 : Tree 12 := .split 2 0x65406094 1 9 (119647671879840) box27758_8_gram58 box27758_8_gram59
private theorem box27758_8_gram57_checked : box27758_8_gram57.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram57_run box27758_8_gram57_left_eq box27758_8_gram57_right_eq box27758_8_gram58_checked box27758_8_gram59_checked

private def box27758_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram56_right.bind (run row27758Orientation.signs 30 0x85a686a5a861a841a45085a6a495a165a062a871a0616540a895a1658694609461848593659384939053534150414031654043968694639461946094))).map Grid.toRows)
private def box27758_8_gram60_run0 : Option (Grid 12) := box27758_8_gram60_run0Rows.map Grid.ofRows
private theorem box27758_8_gram60_run0_eq : (box27758_8_gram56_right.bind (run row27758Orientation.signs 30 0x85a686a5a861a841a45085a6a495a165a062a871a0616540a895a1658694609461848593659384939053534150414031654043968694639461946094)) = box27758_8_gram60_run0 := by decide +kernel

private theorem box27758_8_gram60_run : box27758_8_gram56_right.bind (run row27758Orientation.signs 30 0x85a686a5a861a841a45085a6a495a165a062a871a0616540a895a1658694609461848593659384939053534150414031654043968694639461946094) = box27758_8_gram60_run0 :=
  box27758_8_gram60_run0_eq

def box27758_8_gram60 : Tree 12 := .close 30 0x85a686a5a861a841a45085a6a495a165a062a871a0616540a895a1658694609461848593659384939053534150414031654043968694639461946094
private theorem box27758_8_gram60_checked : box27758_8_gram60.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram60_run (by decide +kernel)

def box27758_8_gram56 : Tree 12 := .split 6 0x874140318193439150919541 4 6 (-60408970854733) box27758_8_gram57 box27758_8_gram60
private theorem box27758_8_gram56_checked : box27758_8_gram56.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram56_run box27758_8_gram56_left_eq box27758_8_gram56_right_eq box27758_8_gram57_checked box27758_8_gram60_checked

def box27758_8_gram52 : Tree 12 := .split 0 0x0 1 9 (109929323610833) box27758_8_gram53 box27758_8_gram56
private theorem box27758_8_gram52_checked : box27758_8_gram52.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box27758_8_gram52_run box27758_8_gram52_left_eq box27758_8_gram52_right_eq box27758_8_gram53_checked box27758_8_gram56_checked

private def box27758_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram51_right.bind (run row27758Orientation.signs 6 0x524060945341504140314396))).map Grid.toRows)
private def box27758_8_gram61_run0 : Option (Grid 12) := box27758_8_gram61_run0Rows.map Grid.ofRows
private theorem box27758_8_gram61_run0_eq : (box27758_8_gram51_right.bind (run row27758Orientation.signs 6 0x524060945341504140314396)) = box27758_8_gram61_run0 := by decide +kernel

private theorem box27758_8_gram61_run : box27758_8_gram51_right.bind (run row27758Orientation.signs 6 0x524060945341504140314396) = box27758_8_gram61_run0 :=
  box27758_8_gram61_run0_eq

private def box27758_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram61_run0 0 0 1 9 (109929323610833) false).map Grid.toRows)
private def box27758_8_gram61_left : Option (Grid 12) := box27758_8_gram61_leftRows.map Grid.ofRows
private theorem box27758_8_gram61_left_eq : splitChild? row27758Orientation.signs box27758_8_gram61_run0 0 0 1 9 (109929323610833) false = box27758_8_gram61_left := by decide +kernel

private def box27758_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_8_gram61_run0 0 0 1 9 (109929323610833) true).map Grid.toRows)
private def box27758_8_gram61_right : Option (Grid 12) := box27758_8_gram61_rightRows.map Grid.ofRows
private theorem box27758_8_gram61_right_eq : splitChild? row27758Orientation.signs box27758_8_gram61_run0 0 0 1 9 (109929323610833) true = box27758_8_gram61_right := by decide +kernel

private def box27758_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram61_left.bind (run row27758Orientation.signs 32 0x605465a3a382a852a35285413250a398a896a2968296a98652639253a9503250a840954052a652639053a0628091a0613250654052a6a495a165618452636053325095406540619852a68694609465935341403165406394819360939053439150919541))).map Grid.toRows)
private def box27758_8_gram62_run0 : Option (Grid 12) := box27758_8_gram62_run0Rows.map Grid.ofRows
private theorem box27758_8_gram62_run0_eq : (box27758_8_gram61_left.bind (run row27758Orientation.signs 32 0x605465a3a382a852a35285413250a398a896a2968296a98652639253a9503250a840954052a652639053a0628091a0613250654052a6a495a165618452636053325095406540619852a68694609465935341403165406394819360939053439150919541)) = box27758_8_gram62_run0 := by decide +kernel

private def box27758_8_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram62_run0.bind (run row27758Orientation.signs 18 0x605465a3a382a852a35285413250a398a896a2968296a98652639253a9503250a8409540))).map Grid.toRows)
private def box27758_8_gram62_run32 : Option (Grid 12) := box27758_8_gram62_run32Rows.map Grid.ofRows
private theorem box27758_8_gram62_run32_eq : (box27758_8_gram62_run0.bind (run row27758Orientation.signs 18 0x605465a3a382a852a35285413250a398a896a2968296a98652639253a9503250a8409540)) = box27758_8_gram62_run32 := by decide +kernel

private theorem box27758_8_gram62_run : box27758_8_gram61_left.bind (run row27758Orientation.signs 50 0x605465a3a382a852a35285413250a398a896a2968296a98652639253a9503250a840954052a652639053a0628091a0613250654052a6a495a165618452636053325095406540619852a68694609465935341403165406394819360939053439150919541) = box27758_8_gram62_run32 :=
  run_from_eq row27758Orientation.signs 32 18 0x605465a3a382a852a35285413250a398a896a2968296a98652639253a9503250a840954052a652639053a0628091a0613250654052a6a495a165618452636053325095406540619852a68694609465935341403165406394819360939053439150919541 box27758_8_gram62_run0_eq (box27758_8_gram62_run32_eq)

def box27758_8_gram62 : Tree 12 := .close 50 0x605465a3a382a852a35285413250a398a896a2968296a98652639253a9503250a840954052a652639053a0628091a0613250654052a6a495a165618452636053325095406540619852a68694609465935341403165406394819360939053439150919541
private theorem box27758_8_gram62_checked : box27758_8_gram62.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box27758_8_gram62_run (by decide +kernel)

private def box27758_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_8_gram61_right.bind (run row27758Orientation.signs 11 0x85a6a896869465936543854153416394849381934391))).map Grid.toRows)
private def box27758_8_gram63_run0 : Option (Grid 12) := box27758_8_gram63_run0Rows.map Grid.ofRows
private theorem box27758_8_gram63_run0_eq : (box27758_8_gram61_right.bind (run row27758Orientation.signs 11 0x85a6a896869465936543854153416394849381934391)) = box27758_8_gram63_run0 := by decide +kernel

private theorem box27758_8_gram63_run : box27758_8_gram61_right.bind (run row27758Orientation.signs 11 0x85a6a896869465936543854153416394849381934391) = box27758_8_gram63_run0 :=
  box27758_8_gram63_run0_eq

def box27758_8_gram63 : Tree 12 := .close 11 0x85a6a896869465936543854153416394849381934391
private theorem box27758_8_gram63_checked : box27758_8_gram63.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box27758_8_gram63_run (by decide +kernel)

def box27758_8_gram61 : Tree 12 := .split 6 0x524060945341504140314396 1 9 (109929323610833) box27758_8_gram62 box27758_8_gram63
private theorem box27758_8_gram61_checked : box27758_8_gram61.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram61_run box27758_8_gram61_left_eq box27758_8_gram61_right_eq box27758_8_gram62_checked box27758_8_gram63_checked

def box27758_8_gram51 : Tree 12 := .split 3 0x619343915091 4 6 (-49124060435796) box27758_8_gram52 box27758_8_gram61
private theorem box27758_8_gram51_checked : box27758_8_gram51.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram51_run box27758_8_gram51_left_eq box27758_8_gram51_right_eq box27758_8_gram52_checked box27758_8_gram61_checked

def box27758_8_gram45 : Tree 12 := .split 0 0x0 1 9 (90492627072818) box27758_8_gram46 box27758_8_gram51
theorem box27758_8_gram45_checked : box27758_8_gram45.checkToFrom row27758Orientation.signs (fun _ => false) box27758_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box27758_8_gram45_run box27758_8_gram45_left_eq box27758_8_gram45_right_eq box27758_8_gram46_checked box27758_8_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

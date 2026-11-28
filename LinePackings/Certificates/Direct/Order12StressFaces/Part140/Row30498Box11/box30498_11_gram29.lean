module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box11.Bounds

/-! # Gram checks for row 30498 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram28_left.bind (run row30498Orientation.signs 7 0xa382a07232a070a2a382a082a072))).map Grid.toRows)
private def box30498_11_gram29_run0 : Option (Grid 12) := box30498_11_gram29_run0Rows.map Grid.ofRows
private theorem box30498_11_gram29_run0_eq : (box30498_11_gram28_left.bind (run row30498Orientation.signs 7 0xa382a07232a070a2a382a082a072)) = box30498_11_gram29_run0 := by decide +kernel

private theorem box30498_11_gram29_run : box30498_11_gram28_left.bind (run row30498Orientation.signs 7 0xa382a07232a070a2a382a082a072) = box30498_11_gram29_run0 :=
  box30498_11_gram29_run0_eq

private def box30498_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram29_run0 0 0 5 10 (79974951329476) false).map Grid.toRows)
private def box30498_11_gram29_left : Option (Grid 12) := box30498_11_gram29_leftRows.map Grid.ofRows
private theorem box30498_11_gram29_left_eq : splitChild? row30498Orientation.signs box30498_11_gram29_run0 0 0 5 10 (79974951329476) false = box30498_11_gram29_left := by decide +kernel

private def box30498_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram29_run0 0 0 5 10 (79974951329476) true).map Grid.toRows)
private def box30498_11_gram29_right : Option (Grid 12) := box30498_11_gram29_rightRows.map Grid.ofRows
private theorem box30498_11_gram29_right_eq : splitChild? row30498Orientation.signs box30498_11_gram29_run0 0 0 5 10 (79974951329476) true = box30498_11_gram29_right := by decide +kernel

private def box30498_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram29_left.bind (run row30498Orientation.signs 3 0x65a0608250a8))).map Grid.toRows)
private def box30498_11_gram30_run0 : Option (Grid 12) := box30498_11_gram30_run0Rows.map Grid.ofRows
private theorem box30498_11_gram30_run0_eq : (box30498_11_gram29_left.bind (run row30498Orientation.signs 3 0x65a0608250a8)) = box30498_11_gram30_run0 := by decide +kernel

private theorem box30498_11_gram30_run : box30498_11_gram29_left.bind (run row30498Orientation.signs 3 0x65a0608250a8) = box30498_11_gram30_run0 :=
  box30498_11_gram30_run0_eq

private def box30498_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram30_run0 0 0 2 10 (-103857954392577) false).map Grid.toRows)
private def box30498_11_gram30_left : Option (Grid 12) := box30498_11_gram30_leftRows.map Grid.ofRows
private theorem box30498_11_gram30_left_eq : splitChild? row30498Orientation.signs box30498_11_gram30_run0 0 0 2 10 (-103857954392577) false = box30498_11_gram30_left := by decide +kernel

private def box30498_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram30_run0 0 0 2 10 (-103857954392577) true).map Grid.toRows)
private def box30498_11_gram30_right : Option (Grid 12) := box30498_11_gram30_rightRows.map Grid.ofRows
private theorem box30498_11_gram30_right_eq : splitChild? row30498Orientation.signs box30498_11_gram30_run0 0 0 2 10 (-103857954392577) true = box30498_11_gram30_right := by decide +kernel

private def box30498_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram30_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0))).map Grid.toRows)
private def box30498_11_gram31_run0 : Option (Grid 12) := box30498_11_gram31_run0Rows.map Grid.ofRows
private theorem box30498_11_gram31_run0_eq : (box30498_11_gram30_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0)) = box30498_11_gram31_run0 := by decide +kernel

private theorem box30498_11_gram31_run : box30498_11_gram30_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0) = box30498_11_gram31_run0 :=
  box30498_11_gram31_run0_eq

def box30498_11_gram31 : Tree 12 := .close 10 0x703232a032a7a38232a0a382a082a07282a032a0
private theorem box30498_11_gram31_checked : box30498_11_gram31.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram31_run (by decide +kernel)

private def box30498_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram30_right.bind (run row30498Orientation.signs 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072))).map Grid.toRows)
private def box30498_11_gram32_run0 : Option (Grid 12) := box30498_11_gram32_run0Rows.map Grid.ofRows
private theorem box30498_11_gram32_run0_eq : (box30498_11_gram30_right.bind (run row30498Orientation.signs 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072)) = box30498_11_gram32_run0 := by decide +kernel

private theorem box30498_11_gram32_run : box30498_11_gram30_right.bind (run row30498Orientation.signs 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072) = box30498_11_gram32_run0 :=
  box30498_11_gram32_run0_eq

private def box30498_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram32_run0 0 0 5 10 (70895121175413) false).map Grid.toRows)
private def box30498_11_gram32_left : Option (Grid 12) := box30498_11_gram32_leftRows.map Grid.ofRows
private theorem box30498_11_gram32_left_eq : splitChild? row30498Orientation.signs box30498_11_gram32_run0 0 0 5 10 (70895121175413) false = box30498_11_gram32_left := by decide +kernel

private def box30498_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram32_run0 0 0 5 10 (70895121175413) true).map Grid.toRows)
private def box30498_11_gram32_right : Option (Grid 12) := box30498_11_gram32_rightRows.map Grid.ofRows
private theorem box30498_11_gram32_right_eq : splitChild? row30498Orientation.signs box30498_11_gram32_run0 0 0 5 10 (70895121175413) true = box30498_11_gram32_right := by decide +kernel

private def box30498_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram32_left.bind (run row30498Orientation.signs 32 0xb2a6b27676b5ba95b795a97595a4a9545471712095b774a521a5a975a175a15470a2a082b76275625471215095b754b7b497b7a574a5b2a582a5b765b26565a250a2))).map Grid.toRows)
private def box30498_11_gram33_run0 : Option (Grid 12) := box30498_11_gram33_run0Rows.map Grid.ofRows
private theorem box30498_11_gram33_run0_eq : (box30498_11_gram32_left.bind (run row30498Orientation.signs 32 0xb2a6b27676b5ba95b795a97595a4a9545471712095b774a521a5a975a175a15470a2a082b76275625471215095b754b7b497b7a574a5b2a582a5b765b26565a250a2)) = box30498_11_gram33_run0 := by decide +kernel

private def box30498_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram33_run0.bind (run row30498Orientation.signs 1 0xb2a6))).map Grid.toRows)
private def box30498_11_gram33_run32 : Option (Grid 12) := box30498_11_gram33_run32Rows.map Grid.ofRows
private theorem box30498_11_gram33_run32_eq : (box30498_11_gram33_run0.bind (run row30498Orientation.signs 1 0xb2a6)) = box30498_11_gram33_run32 := by decide +kernel

private theorem box30498_11_gram33_run : box30498_11_gram32_left.bind (run row30498Orientation.signs 33 0xb2a6b27676b5ba95b795a97595a4a9545471712095b774a521a5a975a175a15470a2a082b76275625471215095b754b7b497b7a574a5b2a582a5b765b26565a250a2) = box30498_11_gram33_run32 :=
  run_from_eq row30498Orientation.signs 32 1 0xb2a6b27676b5ba95b795a97595a4a9545471712095b774a521a5a975a175a15470a2a082b76275625471215095b754b7b497b7a574a5b2a582a5b765b26565a250a2 box30498_11_gram33_run0_eq (box30498_11_gram33_run32_eq)

def box30498_11_gram33 : Tree 12 := .close 33 0xb2a6b27676b5ba95b795a97595a4a9545471712095b774a521a5a975a175a15470a2a082b76275625471215095b754b7b497b7a574a5b2a582a5b765b26565a250a2
private theorem box30498_11_gram33_checked : box30498_11_gram33.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram33_run (by decide +kernel)

private def box30498_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram32_right.bind (run row30498Orientation.signs 32 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175a1947194b0525471549774a5a975b475a175917554714051712095b7549774a570a2a0826082ba62b7627562215050a895b7b7a5b2a582a5b765b26565a250a2))).map Grid.toRows)
private def box30498_11_gram34_run0 : Option (Grid 12) := box30498_11_gram34_run0Rows.map Grid.ofRows
private theorem box30498_11_gram34_run0_eq : (box30498_11_gram32_right.bind (run row30498Orientation.signs 32 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175a1947194b0525471549774a5a975b475a175917554714051712095b7549774a570a2a0826082ba62b7627562215050a895b7b7a5b2a582a5b765b26565a250a2)) = box30498_11_gram34_run0 := by decide +kernel

private def box30498_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram34_run0.bind (run row30498Orientation.signs 32 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175))).map Grid.toRows)
private def box30498_11_gram34_run32 : Option (Grid 12) := box30498_11_gram34_run32Rows.map Grid.ofRows
private theorem box30498_11_gram34_run32_eq : (box30498_11_gram34_run0.bind (run row30498Orientation.signs 32 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175)) = box30498_11_gram34_run32 := by decide +kernel

private def box30498_11_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram34_run32.bind (run row30498Orientation.signs 20 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a5))).map Grid.toRows)
private def box30498_11_gram34_run64 : Option (Grid 12) := box30498_11_gram34_run64Rows.map Grid.ofRows
private theorem box30498_11_gram34_run64_eq : (box30498_11_gram34_run32.bind (run row30498Orientation.signs 20 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a5)) = box30498_11_gram34_run64 := by decide +kernel

private theorem box30498_11_gram34_run : box30498_11_gram32_right.bind (run row30498Orientation.signs 84 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175a1947194b0525471549774a5a975b475a175917554714051712095b7549774a570a2a0826082ba62b7627562215050a895b7b7a5b2a582a5b765b26565a250a2) = box30498_11_gram34_run64 :=
  run_from_eq row30498Orientation.signs 32 52 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175a1947194b0525471549774a5a975b475a175917554714051712095b7549774a570a2a0826082ba62b7627562215050a895b7b7a5b2a582a5b765b26565a250a2 box30498_11_gram34_run0_eq (run_from_eq row30498Orientation.signs 32 20 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175 box30498_11_gram34_run32_eq (box30498_11_gram34_run64_eq))

def box30498_11_gram34 : Tree 12 := .close 84 0x50a44051504154b7b49774a540a5b7959574b7625471405150417120b2a995b792a7549797a574a592a571a540a5a1b4b7949574a95470a25471a0515041ba607120b0a992a7b497549740a674a571a521a590a5b4756475a1b4a9545471b497549774a571a5b175a1947194b0525471549774a5a975b475a175917554714051712095b7549774a570a2a0826082ba62b7627562215050a895b7b7a5b2a582a5b765b26565a250a2
private theorem box30498_11_gram34_checked : box30498_11_gram34.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram34_run (by decide +kernel)

def box30498_11_gram32 : Tree 12 := .split 15 0x5471712070a2a0826072b7627562215050a882a5b26576a265a250a2a072 5 10 (70895121175413) box30498_11_gram33 box30498_11_gram34
private theorem box30498_11_gram32_checked : box30498_11_gram32.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram32_run box30498_11_gram32_left_eq box30498_11_gram32_right_eq box30498_11_gram33_checked box30498_11_gram34_checked

def box30498_11_gram30 : Tree 12 := .split 3 0x65a0608250a8 2 10 (-103857954392577) box30498_11_gram31 box30498_11_gram32
private theorem box30498_11_gram30_checked : box30498_11_gram30.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram30_run box30498_11_gram30_left_eq box30498_11_gram30_right_eq box30498_11_gram31_checked box30498_11_gram32_checked

private def box30498_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram29_right.bind (run row30498Orientation.signs 1 0xb2a5))).map Grid.toRows)
private def box30498_11_gram35_run0 : Option (Grid 12) := box30498_11_gram35_run0Rows.map Grid.ofRows
private theorem box30498_11_gram35_run0_eq : (box30498_11_gram29_right.bind (run row30498Orientation.signs 1 0xb2a5)) = box30498_11_gram35_run0 := by decide +kernel

private theorem box30498_11_gram35_run : box30498_11_gram29_right.bind (run row30498Orientation.signs 1 0xb2a5) = box30498_11_gram35_run0 :=
  box30498_11_gram35_run0_eq

private def box30498_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram35_run0 0 0 2 10 (-103857954392577) false).map Grid.toRows)
private def box30498_11_gram35_left : Option (Grid 12) := box30498_11_gram35_leftRows.map Grid.ofRows
private theorem box30498_11_gram35_left_eq : splitChild? row30498Orientation.signs box30498_11_gram35_run0 0 0 2 10 (-103857954392577) false = box30498_11_gram35_left := by decide +kernel

private def box30498_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram35_run0 0 0 2 10 (-103857954392577) true).map Grid.toRows)
private def box30498_11_gram35_right : Option (Grid 12) := box30498_11_gram35_rightRows.map Grid.ofRows
private theorem box30498_11_gram35_right_eq : splitChild? row30498Orientation.signs box30498_11_gram35_run0 0 0 2 10 (-103857954392577) true = box30498_11_gram35_right := by decide +kernel

private def box30498_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram35_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0))).map Grid.toRows)
private def box30498_11_gram36_run0 : Option (Grid 12) := box30498_11_gram36_run0Rows.map Grid.ofRows
private theorem box30498_11_gram36_run0_eq : (box30498_11_gram35_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0)) = box30498_11_gram36_run0 := by decide +kernel

private theorem box30498_11_gram36_run : box30498_11_gram35_left.bind (run row30498Orientation.signs 10 0x703232a032a7a38232a0a382a082a07282a032a0) = box30498_11_gram36_run0 :=
  box30498_11_gram36_run0_eq

def box30498_11_gram36 : Tree 12 := .close 10 0x703232a032a7a38232a0a382a082a07282a032a0
private theorem box30498_11_gram36_checked : box30498_11_gram36.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram36_run (by decide +kernel)

private def box30498_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram35_right.bind (run row30498Orientation.signs 11 0x6072b862b05286a082a050a876a280a270a250a2a072))).map Grid.toRows)
private def box30498_11_gram37_run0 : Option (Grid 12) := box30498_11_gram37_run0Rows.map Grid.ofRows
private theorem box30498_11_gram37_run0_eq : (box30498_11_gram35_right.bind (run row30498Orientation.signs 11 0x6072b862b05286a082a050a876a280a270a250a2a072)) = box30498_11_gram37_run0 := by decide +kernel

private theorem box30498_11_gram37_run : box30498_11_gram35_right.bind (run row30498Orientation.signs 11 0x6072b862b05286a082a050a876a280a270a250a2a072) = box30498_11_gram37_run0 :=
  box30498_11_gram37_run0_eq

private def box30498_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram37_run0 0 0 5 10 (89054781483539) false).map Grid.toRows)
private def box30498_11_gram37_left : Option (Grid 12) := box30498_11_gram37_leftRows.map Grid.ofRows
private theorem box30498_11_gram37_left_eq : splitChild? row30498Orientation.signs box30498_11_gram37_run0 0 0 5 10 (89054781483539) false = box30498_11_gram37_left := by decide +kernel

private def box30498_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram37_run0 0 0 5 10 (89054781483539) true).map Grid.toRows)
private def box30498_11_gram37_right : Option (Grid 12) := box30498_11_gram37_rightRows.map Grid.ofRows
private theorem box30498_11_gram37_right_eq : splitChild? row30498Orientation.signs box30498_11_gram37_run0 0 0 5 10 (89054781483539) true = box30498_11_gram37_right := by decide +kernel

private def box30498_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram37_left.bind (run row30498Orientation.signs 15 0x42a66475a382547132a07120b762215050a8b7a575a265a2a38265a032a0))).map Grid.toRows)
private def box30498_11_gram38_run0 : Option (Grid 12) := box30498_11_gram38_run0Rows.map Grid.ofRows
private theorem box30498_11_gram38_run0_eq : (box30498_11_gram37_left.bind (run row30498Orientation.signs 15 0x42a66475a382547132a07120b762215050a8b7a575a265a2a38265a032a0)) = box30498_11_gram38_run0 := by decide +kernel

private theorem box30498_11_gram38_run : box30498_11_gram37_left.bind (run row30498Orientation.signs 15 0x42a66475a382547132a07120b762215050a8b7a575a265a2a38265a032a0) = box30498_11_gram38_run0 :=
  box30498_11_gram38_run0_eq

private def box30498_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram38_run0 0 0 2 10 (-98260669822043) false).map Grid.toRows)
private def box30498_11_gram38_left : Option (Grid 12) := box30498_11_gram38_leftRows.map Grid.ofRows
private theorem box30498_11_gram38_left_eq : splitChild? row30498Orientation.signs box30498_11_gram38_run0 0 0 2 10 (-98260669822043) false = box30498_11_gram38_left := by decide +kernel

private def box30498_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_11_gram38_run0 0 0 2 10 (-98260669822043) true).map Grid.toRows)
private def box30498_11_gram38_right : Option (Grid 12) := box30498_11_gram38_rightRows.map Grid.ofRows
private theorem box30498_11_gram38_right_eq : splitChild? row30498Orientation.signs box30498_11_gram38_run0 0 0 2 10 (-98260669822043) true = box30498_11_gram38_right := by decide +kernel

private def box30498_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram38_left.bind (run row30498Orientation.signs 32 0xa1959175716595a491a461a4a194a954a953a1b0ba60a3207120541053a895b791b732a740a6b175a38260826072b7627562b052405132a071502150a320712050a832a7b2a582a5b26576a275a265a254a270a250a2a382a082a07232a0))).map Grid.toRows)
private def box30498_11_gram39_run0 : Option (Grid 12) := box30498_11_gram39_run0Rows.map Grid.ofRows
private theorem box30498_11_gram39_run0_eq : (box30498_11_gram38_left.bind (run row30498Orientation.signs 32 0xa1959175716595a491a461a4a194a954a953a1b0ba60a3207120541053a895b791b732a740a6b175a38260826072b7627562b052405132a071502150a320712050a832a7b2a582a5b26576a275a265a254a270a250a2a382a082a07232a0)) = box30498_11_gram39_run0 := by decide +kernel

private def box30498_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram39_run0.bind (run row30498Orientation.signs 15 0xa1959175716595a491a461a4a194a954a953a1b0ba60a3207120541053a8))).map Grid.toRows)
private def box30498_11_gram39_run32 : Option (Grid 12) := box30498_11_gram39_run32Rows.map Grid.ofRows
private theorem box30498_11_gram39_run32_eq : (box30498_11_gram39_run0.bind (run row30498Orientation.signs 15 0xa1959175716595a491a461a4a194a954a953a1b0ba60a3207120541053a8)) = box30498_11_gram39_run32 := by decide +kernel

private theorem box30498_11_gram39_run : box30498_11_gram38_left.bind (run row30498Orientation.signs 47 0xa1959175716595a491a461a4a194a954a953a1b0ba60a3207120541053a895b791b732a740a6b175a38260826072b7627562b052405132a071502150a320712050a832a7b2a582a5b26576a275a265a254a270a250a2a382a082a07232a0) = box30498_11_gram39_run32 :=
  run_from_eq row30498Orientation.signs 32 15 0xa1959175716595a491a461a4a194a954a953a1b0ba60a3207120541053a895b791b732a740a6b175a38260826072b7627562b052405132a071502150a320712050a832a7b2a582a5b26576a275a265a254a270a250a2a382a082a07232a0 box30498_11_gram39_run0_eq (box30498_11_gram39_run32_eq)

def box30498_11_gram39 : Tree 12 := .close 47 0xa1959175716595a491a461a4a194a954a953a1b0ba60a3207120541053a895b791b732a740a6b175a38260826072b7627562b052405132a071502150a320712050a832a7b2a582a5b26576a275a265a254a270a250a2a382a082a07232a0
private theorem box30498_11_gram39_checked : box30498_11_gram39.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box30498_11_gram39_run (by decide +kernel)

private def box30498_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram38_right.bind (run row30498Orientation.signs 25 0x50a440515041549774a554714051712095b7549740a660826072b7627562215050a895b7b765b26576a275a265a250a2a072))).map Grid.toRows)
private def box30498_11_gram40_run0 : Option (Grid 12) := box30498_11_gram40_run0Rows.map Grid.ofRows
private theorem box30498_11_gram40_run0_eq : (box30498_11_gram38_right.bind (run row30498Orientation.signs 25 0x50a440515041549774a554714051712095b7549740a660826072b7627562215050a895b7b765b26576a275a265a250a2a072)) = box30498_11_gram40_run0 := by decide +kernel

private theorem box30498_11_gram40_run : box30498_11_gram38_right.bind (run row30498Orientation.signs 25 0x50a440515041549774a554714051712095b7549740a660826072b7627562215050a895b7b765b26576a275a265a250a2a072) = box30498_11_gram40_run0 :=
  box30498_11_gram40_run0_eq

def box30498_11_gram40 : Tree 12 := .close 25 0x50a440515041549774a554714051712095b7549740a660826072b7627562215050a895b7b765b26576a275a265a250a2a072
private theorem box30498_11_gram40_checked : box30498_11_gram40.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram40_run (by decide +kernel)

def box30498_11_gram38 : Tree 12 := .split 15 0x42a66475a382547132a07120b762215050a8b7a575a265a2a38265a032a0 2 10 (-98260669822043) box30498_11_gram39 box30498_11_gram40
private theorem box30498_11_gram38_checked : box30498_11_gram38.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram38_run box30498_11_gram38_left_eq box30498_11_gram38_right_eq box30498_11_gram39_checked box30498_11_gram40_checked

private def box30498_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram37_right.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a684a264a254a270a2a082608242a687b582b5b8a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2))).map Grid.toRows)
private def box30498_11_gram41_run0 : Option (Grid 12) := box30498_11_gram41_run0Rows.map Grid.ofRows
private theorem box30498_11_gram41_run0_eq : (box30498_11_gram37_right.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a684a264a254a270a2a082608242a687b582b5b8a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2)) = box30498_11_gram41_run0 := by decide +kernel

private def box30498_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram41_run0.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a6))).map Grid.toRows)
private def box30498_11_gram41_run32 : Option (Grid 12) := box30498_11_gram41_run32Rows.map Grid.ofRows
private theorem box30498_11_gram41_run32_eq : (box30498_11_gram41_run0.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a6)) = box30498_11_gram41_run32 := by decide +kernel

private def box30498_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram41_run32.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b02150))).map Grid.toRows)
private def box30498_11_gram41_run64 : Option (Grid 12) := box30498_11_gram41_run64Rows.map Grid.ofRows
private theorem box30498_11_gram41_run64_eq : (box30498_11_gram41_run32.bind (run row30498Orientation.signs 32 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b02150)) = box30498_11_gram41_run64 := by decide +kernel

private def box30498_11_gram41_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_11_gram41_run64.bind (run row30498Orientation.signs 8 0x41b991b7b497b19771a5b475b1759175))).map Grid.toRows)
private def box30498_11_gram41_run96 : Option (Grid 12) := box30498_11_gram41_run96Rows.map Grid.ofRows
private theorem box30498_11_gram41_run96_eq : (box30498_11_gram41_run64.bind (run row30498Orientation.signs 8 0x41b991b7b497b19771a5b475b1759175)) = box30498_11_gram41_run96 := by decide +kernel

private theorem box30498_11_gram41_run : box30498_11_gram37_right.bind (run row30498Orientation.signs 104 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a684a264a254a270a2a082608242a687b582b5b8a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2) = box30498_11_gram41_run96 :=
  run_from_eq row30498Orientation.signs 32 72 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a684a264a254a270a2a082608242a687b582b5b8a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2 box30498_11_gram41_run0_eq (run_from_eq row30498Orientation.signs 32 40 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a6 box30498_11_gram41_run32_eq (run_from_eq row30498Orientation.signs 32 8 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b02150 box30498_11_gram41_run64_eq (box30498_11_gram41_run96_eq)))

def box30498_11_gram41 : Tree 12 := .close 104 0x41b991b7b497b19771a5b475b1759175a1b471b4b794917497549783984275425471b761712074b995b792a7b49787b587a584a542a5b485b17561a4a9549254a154978387a2984275425471a1b021507120b7a995b792a782b5b8a584a574a542a5b175a9549254754254715041ba602140712092ba95b792a740a6a954754264a042a021505410b0524051504140a684a264a254a270a2a082608242a687b582b5b8a542a56475547171b0ba607120541040ba95b7b497b762b0524051ba60215050a8b7a5b2a5b0a5a97565a250a2
private theorem box30498_11_gram41_checked : box30498_11_gram41.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box30498_11_gram41_run (by decide +kernel)

def box30498_11_gram37 : Tree 12 := .split 11 0x6072b862b05286a082a050a876a280a270a250a2a072 5 10 (89054781483539) box30498_11_gram38 box30498_11_gram41
private theorem box30498_11_gram37_checked : box30498_11_gram37.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram37_run box30498_11_gram37_left_eq box30498_11_gram37_right_eq box30498_11_gram38_checked box30498_11_gram41_checked

def box30498_11_gram35 : Tree 12 := .split 1 0xb2a5 2 10 (-103857954392577) box30498_11_gram36 box30498_11_gram37
private theorem box30498_11_gram35_checked : box30498_11_gram35.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box30498_11_gram35_run box30498_11_gram35_left_eq box30498_11_gram35_right_eq box30498_11_gram36_checked box30498_11_gram37_checked

def box30498_11_gram29 : Tree 12 := .split 7 0xa382a07232a070a2a382a082a072 5 10 (79974951329476) box30498_11_gram30 box30498_11_gram35
theorem box30498_11_gram29_checked : box30498_11_gram29.checkToFrom row30498Orientation.signs (fun _ => false) box30498_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box30498_11_gram29_run box30498_11_gram29_left_eq box30498_11_gram29_right_eq box30498_11_gram30_checked box30498_11_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

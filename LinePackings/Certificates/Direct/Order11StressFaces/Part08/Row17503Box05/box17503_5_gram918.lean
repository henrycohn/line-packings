module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_5_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram917_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram918_run0 : Option (Grid 11) := box17503_5_gram918_run0Rows.map Grid.ofRows
private theorem box17503_5_gram918_run0_eq : (box17503_5_gram917_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram918_run0 := by decide +kernel

private theorem box17503_5_gram918_run : box17503_5_gram917_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram918_run0 :=
  box17503_5_gram918_run0_eq

private def box17503_5_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram918_run0 0 0 1 10 (120189499548353) false).map Grid.toRows)
private def box17503_5_gram918_left : Option (Grid 11) := box17503_5_gram918_leftRows.map Grid.ofRows
private theorem box17503_5_gram918_left_eq : splitChild? row17503Orientation.signs box17503_5_gram918_run0 0 0 1 10 (120189499548353) false = box17503_5_gram918_left := by decide +kernel

private def box17503_5_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram918_run0 0 0 1 10 (120189499548353) true).map Grid.toRows)
private def box17503_5_gram918_right : Option (Grid 11) := box17503_5_gram918_rightRows.map Grid.ofRows
private theorem box17503_5_gram918_right_eq : splitChild? row17503Orientation.signs box17503_5_gram918_run0 0 0 1 10 (120189499548353) true = box17503_5_gram918_right := by decide +kernel

private theorem box17503_5_gram919_run : box17503_5_gram918_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram918_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram918_left

private def box17503_5_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram918_left 0 0 8 10 (-18046266511060) false).map Grid.toRows)
private def box17503_5_gram919_left : Option (Grid 11) := box17503_5_gram919_leftRows.map Grid.ofRows
private theorem box17503_5_gram919_left_eq : splitChild? row17503Orientation.signs box17503_5_gram918_left 0 0 8 10 (-18046266511060) false = box17503_5_gram919_left := by decide +kernel

private def box17503_5_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram918_left 0 0 8 10 (-18046266511060) true).map Grid.toRows)
private def box17503_5_gram919_right : Option (Grid 11) := box17503_5_gram919_rightRows.map Grid.ofRows
private theorem box17503_5_gram919_right_eq : splitChild? row17503Orientation.signs box17503_5_gram918_left 0 0 8 10 (-18046266511060) true = box17503_5_gram919_right := by decide +kernel

private theorem box17503_5_gram920_run : box17503_5_gram919_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram919_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram919_left

private def box17503_5_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram919_left 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram920_left : Option (Grid 11) := box17503_5_gram920_leftRows.map Grid.ofRows
private theorem box17503_5_gram920_left_eq : splitChild? row17503Orientation.signs box17503_5_gram919_left 0 0 1 8 (122614586246532) false = box17503_5_gram920_left := by decide +kernel

private def box17503_5_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram919_left 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram920_right : Option (Grid 11) := box17503_5_gram920_rightRows.map Grid.ofRows
private theorem box17503_5_gram920_right_eq : splitChild? row17503Orientation.signs box17503_5_gram919_left 0 0 1 8 (122614586246532) true = box17503_5_gram920_right := by decide +kernel

private def box17503_5_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram920_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram921_run0 : Option (Grid 11) := box17503_5_gram921_run0Rows.map Grid.ofRows
private theorem box17503_5_gram921_run0_eq : (box17503_5_gram920_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram921_run0 := by decide +kernel

private theorem box17503_5_gram921_run : box17503_5_gram920_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram921_run0 :=
  box17503_5_gram921_run0_eq

def box17503_5_gram921 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram921_checked : box17503_5_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram920_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram921_run (by decide +kernel)

private def box17503_5_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram920_right.bind (run row17503Orientation.signs 7 0x817387a187a3a37171a887a3a381))).map Grid.toRows)
private def box17503_5_gram922_run0 : Option (Grid 11) := box17503_5_gram922_run0Rows.map Grid.ofRows
private theorem box17503_5_gram922_run0_eq : (box17503_5_gram920_right.bind (run row17503Orientation.signs 7 0x817387a187a3a37171a887a3a381)) = box17503_5_gram922_run0 := by decide +kernel

private theorem box17503_5_gram922_run : box17503_5_gram920_right.bind (run row17503Orientation.signs 7 0x817387a187a3a37171a887a3a381) = box17503_5_gram922_run0 :=
  box17503_5_gram922_run0_eq

def box17503_5_gram922 : Tree 11 := .close 7 0x817387a187a3a37171a887a3a381
private theorem box17503_5_gram922_checked : box17503_5_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram920_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram922_run (by decide +kernel)

def box17503_5_gram920 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram921 box17503_5_gram922
private theorem box17503_5_gram920_checked : box17503_5_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram919_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram920_run box17503_5_gram920_left_eq box17503_5_gram920_right_eq box17503_5_gram921_checked box17503_5_gram922_checked

private def box17503_5_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram919_right.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_5_gram923_run0 : Option (Grid 11) := box17503_5_gram923_run0Rows.map Grid.ofRows
private theorem box17503_5_gram923_run0_eq : (box17503_5_gram919_right.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_5_gram923_run0 := by decide +kernel

private theorem box17503_5_gram923_run : box17503_5_gram919_right.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_5_gram923_run0 :=
  box17503_5_gram923_run0_eq

def box17503_5_gram923 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_5_gram923_checked : box17503_5_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram919_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram923_run (by decide +kernel)

def box17503_5_gram919 : Tree 11 := .split 0 0x0 8 10 (-18046266511060) box17503_5_gram920 box17503_5_gram923
private theorem box17503_5_gram919_checked : box17503_5_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram918_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram919_run box17503_5_gram919_left_eq box17503_5_gram919_right_eq box17503_5_gram920_checked box17503_5_gram923_checked

private def box17503_5_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram918_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_5_gram924_run0 : Option (Grid 11) := box17503_5_gram924_run0Rows.map Grid.ofRows
private theorem box17503_5_gram924_run0_eq : (box17503_5_gram918_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_5_gram924_run0 := by decide +kernel

private theorem box17503_5_gram924_run : box17503_5_gram918_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_5_gram924_run0 :=
  box17503_5_gram924_run0_eq

private def box17503_5_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram924_run0 0 0 8 10 (-18046266511060) false).map Grid.toRows)
private def box17503_5_gram924_left : Option (Grid 11) := box17503_5_gram924_leftRows.map Grid.ofRows
private theorem box17503_5_gram924_left_eq : splitChild? row17503Orientation.signs box17503_5_gram924_run0 0 0 8 10 (-18046266511060) false = box17503_5_gram924_left := by decide +kernel

private def box17503_5_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram924_run0 0 0 8 10 (-18046266511060) true).map Grid.toRows)
private def box17503_5_gram924_right : Option (Grid 11) := box17503_5_gram924_rightRows.map Grid.ofRows
private theorem box17503_5_gram924_right_eq : splitChild? row17503Orientation.signs box17503_5_gram924_run0 0 0 8 10 (-18046266511060) true = box17503_5_gram924_right := by decide +kernel

private def box17503_5_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram924_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_5_gram925_run0 : Option (Grid 11) := box17503_5_gram925_run0Rows.map Grid.ofRows
private theorem box17503_5_gram925_run0_eq : (box17503_5_gram924_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_5_gram925_run0 := by decide +kernel

private theorem box17503_5_gram925_run : box17503_5_gram924_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_5_gram925_run0 :=
  box17503_5_gram925_run0_eq

private def box17503_5_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram925_run0 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram925_left : Option (Grid 11) := box17503_5_gram925_leftRows.map Grid.ofRows
private theorem box17503_5_gram925_left_eq : splitChild? row17503Orientation.signs box17503_5_gram925_run0 0 0 1 8 (122614586246532) false = box17503_5_gram925_left := by decide +kernel

private def box17503_5_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram925_run0 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram925_right : Option (Grid 11) := box17503_5_gram925_rightRows.map Grid.ofRows
private theorem box17503_5_gram925_right_eq : splitChild? row17503Orientation.signs box17503_5_gram925_run0 0 0 1 8 (122614586246532) true = box17503_5_gram925_right := by decide +kernel

private def box17503_5_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram925_left.bind (run row17503Orientation.signs 8 0x3041409890524381923184a032a09580a285938190814081904184a082a0a380a25050a891a440a1a981a0818031))).map Grid.toRows)
private def box17503_5_gram926_run0 : Option (Grid 11) := box17503_5_gram926_run0Rows.map Grid.ofRows
private theorem box17503_5_gram926_run0_eq : (box17503_5_gram925_left.bind (run row17503Orientation.signs 8 0x3041409890524381923184a032a09580a285938190814081904184a082a0a380a25050a891a440a1a981a0818031)) = box17503_5_gram926_run0 := by decide +kernel

private def box17503_5_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram926_run0.bind (run row17503Orientation.signs 8 0x3041409890524381923184a032a09580a285938190814081904184a082a0))).map Grid.toRows)
private def box17503_5_gram926_run8 : Option (Grid 11) := box17503_5_gram926_run8Rows.map Grid.ofRows
private theorem box17503_5_gram926_run8_eq : (box17503_5_gram926_run0.bind (run row17503Orientation.signs 8 0x3041409890524381923184a032a09580a285938190814081904184a082a0)) = box17503_5_gram926_run8 := by decide +kernel

private def box17503_5_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram926_run8.bind (run row17503Orientation.signs 7 0x3041409890524381923184a032a0))).map Grid.toRows)
private def box17503_5_gram926_run16 : Option (Grid 11) := box17503_5_gram926_run16Rows.map Grid.ofRows
private theorem box17503_5_gram926_run16_eq : (box17503_5_gram926_run8.bind (run row17503Orientation.signs 7 0x3041409890524381923184a032a0)) = box17503_5_gram926_run16 := by decide +kernel

private theorem box17503_5_gram926_run : box17503_5_gram925_left.bind (run row17503Orientation.signs 23 0x3041409890524381923184a032a09580a285938190814081904184a082a0a380a25050a891a440a1a981a0818031) = box17503_5_gram926_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x3041409890524381923184a032a09580a285938190814081904184a082a0a380a25050a891a440a1a981a0818031 box17503_5_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x3041409890524381923184a032a09580a285938190814081904184a082a0 box17503_5_gram926_run8_eq (box17503_5_gram926_run16_eq))

def box17503_5_gram926 : Tree 11 := .close 23 0x3041409890524381923184a032a09580a285938190814081904184a082a0a380a25050a891a440a1a981a0818031
private theorem box17503_5_gram926_checked : box17503_5_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram925_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram926_run (by decide +kernel)

private def box17503_5_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram925_right.bind (run row17503Orientation.signs 8 0x51839031538053a850a8a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram927_run0 : Option (Grid 11) := box17503_5_gram927_run0Rows.map Grid.ofRows
private theorem box17503_5_gram927_run0_eq : (box17503_5_gram925_right.bind (run row17503Orientation.signs 8 0x51839031538053a850a8a3819381a0818031)) = box17503_5_gram927_run0 := by decide +kernel

private def box17503_5_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram927_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_5_gram927_run8 : Option (Grid 11) := box17503_5_gram927_run8Rows.map Grid.ofRows
private theorem box17503_5_gram927_run8_eq : (box17503_5_gram927_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_5_gram927_run8 := by decide +kernel

private theorem box17503_5_gram927_run : box17503_5_gram925_right.bind (run row17503Orientation.signs 9 0x51839031538053a850a8a3819381a0818031) = box17503_5_gram927_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51839031538053a850a8a3819381a0818031 box17503_5_gram927_run0_eq (box17503_5_gram927_run8_eq)

private def box17503_5_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram927_run8 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram927_left : Option (Grid 11) := box17503_5_gram927_leftRows.map Grid.ofRows
private theorem box17503_5_gram927_left_eq : splitChild? row17503Orientation.signs box17503_5_gram927_run8 0 0 1 10 (132957403678015) false = box17503_5_gram927_left := by decide +kernel

private def box17503_5_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram927_run8 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram927_right : Option (Grid 11) := box17503_5_gram927_rightRows.map Grid.ofRows
private theorem box17503_5_gram927_right_eq : splitChild? row17503Orientation.signs box17503_5_gram927_run8 0 0 1 10 (132957403678015) true = box17503_5_gram927_right := by decide +kernel

private def box17503_5_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram927_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081))).map Grid.toRows)
private def box17503_5_gram928_run0 : Option (Grid 11) := box17503_5_gram928_run0Rows.map Grid.ofRows
private theorem box17503_5_gram928_run0_eq : (box17503_5_gram927_left.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081)) = box17503_5_gram928_run0 := by decide +kernel

private def box17503_5_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram928_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1))).map Grid.toRows)
private def box17503_5_gram928_run8 : Option (Grid 11) := box17503_5_gram928_run8Rows.map Grid.ofRows
private theorem box17503_5_gram928_run8_eq : (box17503_5_gram928_run0.bind (run row17503Orientation.signs 8 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1)) = box17503_5_gram928_run8 := by decide +kernel

private def box17503_5_gram928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram928_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859285))).map Grid.toRows)
private def box17503_5_gram928_run16 : Option (Grid 11) := box17503_5_gram928_run16Rows.map Grid.ofRows
private theorem box17503_5_gram928_run16_eq : (box17503_5_gram928_run8.bind (run row17503Orientation.signs 7 0x21a72197a28772969276a2859285)) = box17503_5_gram928_run16 := by decide +kernel

private theorem box17503_5_gram928_run : box17503_5_gram927_left.bind (run row17503Orientation.signs 23 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081) = box17503_5_gram928_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081 box17503_5_gram928_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1 box17503_5_gram928_run8_eq (box17503_5_gram928_run16_eq))

def box17503_5_gram928 : Tree 11 := .close 23 0x21a72197a28772969276a285928572859781957182a0a087918487a175a1a25184a075a851a887a340a1a381a081
private theorem box17503_5_gram928_checked : box17503_5_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram927_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram928_run (by decide +kernel)

private def box17503_5_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram927_right.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041))).map Grid.toRows)
private def box17503_5_gram929_run0 : Option (Grid 11) := box17503_5_gram929_run0Rows.map Grid.ofRows
private theorem box17503_5_gram929_run0_eq : (box17503_5_gram927_right.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041)) = box17503_5_gram929_run0 := by decide +kernel

private def box17503_5_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram929_run0.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a0958091849084))).map Grid.toRows)
private def box17503_5_gram929_run8 : Option (Grid 11) := box17503_5_gram929_run8Rows.map Grid.ofRows
private theorem box17503_5_gram929_run8_eq : (box17503_5_gram929_run0.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a0958091849084)) = box17503_5_gram929_run8 := by decide +kernel

private def box17503_5_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram929_run8.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a2859285))).map Grid.toRows)
private def box17503_5_gram929_run16 : Option (Grid 11) := box17503_5_gram929_run16Rows.map Grid.ofRows
private theorem box17503_5_gram929_run16_eq : (box17503_5_gram929_run8.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a2859285)) = box17503_5_gram929_run16 := by decide +kernel

private def box17503_5_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram929_run16.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a9828652))).map Grid.toRows)
private def box17503_5_gram929_run24 : Option (Grid 11) := box17503_5_gram929_run24Rows.map Grid.ofRows
private theorem box17503_5_gram929_run24_eq : (box17503_5_gram929_run16.bind (run row17503Orientation.signs 8 0x9172976272a17261923121a03240429861987296a28591a421a4a9828652)) = box17503_5_gram929_run24 := by decide +kernel

private def box17503_5_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram929_run24.bind (run row17503Orientation.signs 7 0x9172976272a17261923121a03240))).map Grid.toRows)
private def box17503_5_gram929_run32 : Option (Grid 11) := box17503_5_gram929_run32Rows.map Grid.ofRows
private theorem box17503_5_gram929_run32_eq : (box17503_5_gram929_run24.bind (run row17503Orientation.signs 7 0x9172976272a17261923121a03240)) = box17503_5_gram929_run32 := by decide +kernel

private theorem box17503_5_gram929_run : box17503_5_gram927_right.bind (run row17503Orientation.signs 39 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041) = box17503_5_gram929_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041 box17503_5_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a0958091849084 box17503_5_gram929_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a2859285 box17503_5_gram929_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x9172976272a17261923121a03240429861987296a28591a421a4a9828652 box17503_5_gram929_run24_eq (box17503_5_gram929_run32_eq))))

def box17503_5_gram929 : Tree 11 := .close 39 0x9172976272a17261923121a03240429861987296a28591a421a4a98286526152923182a021a032404298a285928582a042a0a285938182a09580918490844381a25184a051a850a851a440a1a041
private theorem box17503_5_gram929_checked : box17503_5_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram927_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram929_run (by decide +kernel)

def box17503_5_gram927 : Tree 11 := .split 9 0x51839031538053a850a8a3819381a0818031 1 10 (132957403678015) box17503_5_gram928 box17503_5_gram929
private theorem box17503_5_gram927_checked : box17503_5_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram925_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram927_run box17503_5_gram927_left_eq box17503_5_gram927_right_eq box17503_5_gram928_checked box17503_5_gram929_checked

def box17503_5_gram925 : Tree 11 := .split 2 0x918484a1 1 8 (122614586246532) box17503_5_gram926 box17503_5_gram927
private theorem box17503_5_gram925_checked : box17503_5_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram924_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram925_run box17503_5_gram925_left_eq box17503_5_gram925_right_eq box17503_5_gram926_checked box17503_5_gram927_checked

private def box17503_5_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram924_right.bind (run row17503Orientation.signs 8 0x4398403184a043104398403184a043104398403184a04310403143104398403184a043104031439884a0431040a1a081a083))).map Grid.toRows)
private def box17503_5_gram930_run0 : Option (Grid 11) := box17503_5_gram930_run0Rows.map Grid.ofRows
private theorem box17503_5_gram930_run0_eq : (box17503_5_gram924_right.bind (run row17503Orientation.signs 8 0x4398403184a043104398403184a043104398403184a04310403143104398403184a043104031439884a0431040a1a081a083)) = box17503_5_gram930_run0 := by decide +kernel

private def box17503_5_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram930_run0.bind (run row17503Orientation.signs 8 0x4398403184a043104398403184a043104398403184a04310403143104398403184a0))).map Grid.toRows)
private def box17503_5_gram930_run8 : Option (Grid 11) := box17503_5_gram930_run8Rows.map Grid.ofRows
private theorem box17503_5_gram930_run8_eq : (box17503_5_gram930_run0.bind (run row17503Orientation.signs 8 0x4398403184a043104398403184a043104398403184a04310403143104398403184a0)) = box17503_5_gram930_run8 := by decide +kernel

private def box17503_5_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram930_run8.bind (run row17503Orientation.signs 8 0x4398403184a043104398403184a043104398))).map Grid.toRows)
private def box17503_5_gram930_run16 : Option (Grid 11) := box17503_5_gram930_run16Rows.map Grid.ofRows
private theorem box17503_5_gram930_run16_eq : (box17503_5_gram930_run8.bind (run row17503Orientation.signs 8 0x4398403184a043104398403184a043104398)) = box17503_5_gram930_run16 := by decide +kernel

private def box17503_5_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram930_run16.bind (run row17503Orientation.signs 1 0x4398))).map Grid.toRows)
private def box17503_5_gram930_run24 : Option (Grid 11) := box17503_5_gram930_run24Rows.map Grid.ofRows
private theorem box17503_5_gram930_run24_eq : (box17503_5_gram930_run16.bind (run row17503Orientation.signs 1 0x4398)) = box17503_5_gram930_run24 := by decide +kernel

private theorem box17503_5_gram930_run : box17503_5_gram924_right.bind (run row17503Orientation.signs 25 0x4398403184a043104398403184a043104398403184a04310403143104398403184a043104031439884a0431040a1a081a083) = box17503_5_gram930_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4398403184a043104398403184a043104398403184a04310403143104398403184a043104031439884a0431040a1a081a083 box17503_5_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4398403184a043104398403184a043104398403184a04310403143104398403184a0 box17503_5_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4398403184a043104398403184a043104398 box17503_5_gram930_run16_eq (box17503_5_gram930_run24_eq)))

private def box17503_5_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram930_run24 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram930_left : Option (Grid 11) := box17503_5_gram930_leftRows.map Grid.ofRows
private theorem box17503_5_gram930_left_eq : splitChild? row17503Orientation.signs box17503_5_gram930_run24 0 0 1 8 (122614586246532) false = box17503_5_gram930_left := by decide +kernel

private def box17503_5_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram930_run24 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram930_right : Option (Grid 11) := box17503_5_gram930_rightRows.map Grid.ofRows
private theorem box17503_5_gram930_right_eq : splitChild? row17503Orientation.signs box17503_5_gram930_run24 0 0 1 8 (122614586246532) true = box17503_5_gram930_right := by decide +kernel

private def box17503_5_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram930_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_5_gram931_run0 : Option (Grid 11) := box17503_5_gram931_run0Rows.map Grid.ofRows
private theorem box17503_5_gram931_run0_eq : (box17503_5_gram930_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_5_gram931_run0 := by decide +kernel

private theorem box17503_5_gram931_run : box17503_5_gram930_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_5_gram931_run0 :=
  box17503_5_gram931_run0_eq

def box17503_5_gram931 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_5_gram931_checked : box17503_5_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram930_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram931_run (by decide +kernel)

private def box17503_5_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram930_right.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0a38043104381a0818031403184a04310))).map Grid.toRows)
private def box17503_5_gram932_run0 : Option (Grid 11) := box17503_5_gram932_run0Rows.map Grid.ofRows
private theorem box17503_5_gram932_run0_eq : (box17503_5_gram930_right.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0a38043104381a0818031403184a04310)) = box17503_5_gram932_run0 := by decide +kernel

private def box17503_5_gram932_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram932_run0.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0))).map Grid.toRows)
private def box17503_5_gram932_run8 : Option (Grid 11) := box17503_5_gram932_run8Rows.map Grid.ofRows
private theorem box17503_5_gram932_run8_eq : (box17503_5_gram932_run0.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0)) = box17503_5_gram932_run8 := by decide +kernel

private def box17503_5_gram932_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram932_run8.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a04310))).map Grid.toRows)
private def box17503_5_gram932_run16 : Option (Grid 11) := box17503_5_gram932_run16Rows.map Grid.ofRows
private theorem box17503_5_gram932_run16_eq : (box17503_5_gram932_run8.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a04310)) = box17503_5_gram932_run16 := by decide +kernel

private def box17503_5_gram932_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram932_run16.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a8404310))).map Grid.toRows)
private def box17503_5_gram932_run24 : Option (Grid 11) := box17503_5_gram932_run24Rows.map Grid.ofRows
private theorem box17503_5_gram932_run24_eq : (box17503_5_gram932_run16.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a8404310)) = box17503_5_gram932_run24 := by decide +kernel

private def box17503_5_gram932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram932_run24.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a3))).map Grid.toRows)
private def box17503_5_gram932_run32 : Option (Grid 11) := box17503_5_gram932_run32Rows.map Grid.ofRows
private theorem box17503_5_gram932_run32_eq : (box17503_5_gram932_run24.bind (run row17503Orientation.signs 8 0x90626032329190312130321021877296978387a192719231a84071a87296918487a3)) = box17503_5_gram932_run32 := by decide +kernel

private def box17503_5_gram932_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram932_run32.bind (run row17503Orientation.signs 8 0x906260323291903121303210218772969783))).map Grid.toRows)
private def box17503_5_gram932_run40 : Option (Grid 11) := box17503_5_gram932_run40Rows.map Grid.ofRows
private theorem box17503_5_gram932_run40_eq : (box17503_5_gram932_run32.bind (run row17503Orientation.signs 8 0x906260323291903121303210218772969783)) = box17503_5_gram932_run40 := by decide +kernel

private def box17503_5_gram932_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram932_run40.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_5_gram932_run48 : Option (Grid 11) := box17503_5_gram932_run48Rows.map Grid.ofRows
private theorem box17503_5_gram932_run48_eq : (box17503_5_gram932_run40.bind (run row17503Orientation.signs 1 0x9062)) = box17503_5_gram932_run48 := by decide +kernel

private theorem box17503_5_gram932_run : box17503_5_gram930_right.bind (run row17503Orientation.signs 49 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0a38043104381a0818031403184a04310) = box17503_5_gram932_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0a38043104381a0818031403184a04310 box17503_5_gram932_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0 box17503_5_gram932_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a04310 box17503_5_gram932_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a8404310 box17503_5_gram932_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x90626032329190312130321021877296978387a192719231a84071a87296918487a3 box17503_5_gram932_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x906260323291903121303210218772969783 box17503_5_gram932_run40_eq (box17503_5_gram932_run48_eq))))))

def box17503_5_gram932 : Tree 11 := .close 49 0x90626032329190312130321021877296978387a192719231a84071a87296918487a397819381a3419231403184a0a84043104398918487a39381a341403184a0431043989184403184a043104398403184a0a38043104381a0818031403184a04310
private theorem box17503_5_gram932_checked : box17503_5_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram930_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram932_run (by decide +kernel)

def box17503_5_gram930 : Tree 11 := .split 25 0x4398403184a043104398403184a043104398403184a04310403143104398403184a043104031439884a0431040a1a081a083 1 8 (122614586246532) box17503_5_gram931 box17503_5_gram932
private theorem box17503_5_gram930_checked : box17503_5_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram924_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram930_run box17503_5_gram930_left_eq box17503_5_gram930_right_eq box17503_5_gram931_checked box17503_5_gram932_checked

def box17503_5_gram924 : Tree 11 := .split 1 0xa041 8 10 (-18046266511060) box17503_5_gram925 box17503_5_gram930
private theorem box17503_5_gram924_checked : box17503_5_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram918_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram924_run box17503_5_gram924_left_eq box17503_5_gram924_right_eq box17503_5_gram925_checked box17503_5_gram930_checked

def box17503_5_gram918 : Tree 11 := .split 1 0x8031 1 10 (120189499548353) box17503_5_gram919 box17503_5_gram924
theorem box17503_5_gram918_checked : box17503_5_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram917_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram918_run box17503_5_gram918_left_eq box17503_5_gram918_right_eq box17503_5_gram919_checked box17503_5_gram924_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

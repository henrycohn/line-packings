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
private theorem box17503_5_gram557_run : box17503_5_gram531_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram531_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram531_right

private def box17503_5_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram531_right 0 0 1 8 (122614586246532) false).map Grid.toRows)
private def box17503_5_gram557_left : Option (Grid 11) := box17503_5_gram557_leftRows.map Grid.ofRows
private theorem box17503_5_gram557_left_eq : splitChild? row17503Orientation.signs box17503_5_gram531_right 0 0 1 8 (122614586246532) false = box17503_5_gram557_left := by decide +kernel

private def box17503_5_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram531_right 0 0 1 8 (122614586246532) true).map Grid.toRows)
private def box17503_5_gram557_right : Option (Grid 11) := box17503_5_gram557_rightRows.map Grid.ofRows
private theorem box17503_5_gram557_right_eq : splitChild? row17503Orientation.signs box17503_5_gram531_right 0 0 1 8 (122614586246532) true = box17503_5_gram557_right := by decide +kernel

private def box17503_5_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram557_left.bind (run row17503Orientation.signs 5 0xa081a041408184a18031))).map Grid.toRows)
private def box17503_5_gram558_run0 : Option (Grid 11) := box17503_5_gram558_run0Rows.map Grid.ofRows
private theorem box17503_5_gram558_run0_eq : (box17503_5_gram557_left.bind (run row17503Orientation.signs 5 0xa081a041408184a18031)) = box17503_5_gram558_run0 := by decide +kernel

private theorem box17503_5_gram558_run : box17503_5_gram557_left.bind (run row17503Orientation.signs 5 0xa081a041408184a18031) = box17503_5_gram558_run0 :=
  box17503_5_gram558_run0_eq

private def box17503_5_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram558_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram558_left : Option (Grid 11) := box17503_5_gram558_leftRows.map Grid.ofRows
private theorem box17503_5_gram558_left_eq : splitChild? row17503Orientation.signs box17503_5_gram558_run0 0 0 1 10 (132957403678015) false = box17503_5_gram558_left := by decide +kernel

private def box17503_5_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram558_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram558_right : Option (Grid 11) := box17503_5_gram558_rightRows.map Grid.ofRows
private theorem box17503_5_gram558_right_eq : splitChild? row17503Orientation.signs box17503_5_gram558_run0 0 0 1 10 (132957403678015) true = box17503_5_gram558_right := by decide +kernel

private theorem box17503_5_gram559_run : box17503_5_gram558_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram558_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram558_left

private def box17503_5_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram558_left 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram559_left : Option (Grid 11) := box17503_5_gram559_leftRows.map Grid.ofRows
private theorem box17503_5_gram559_left_eq : splitChild? row17503Orientation.signs box17503_5_gram558_left 0 0 8 10 (-107421595418692) false = box17503_5_gram559_left := by decide +kernel

private def box17503_5_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram558_left 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram559_right : Option (Grid 11) := box17503_5_gram559_rightRows.map Grid.ofRows
private theorem box17503_5_gram559_right_eq : splitChild? row17503Orientation.signs box17503_5_gram558_left 0 0 8 10 (-107421595418692) true = box17503_5_gram559_right := by decide +kernel

private def box17503_5_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram559_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a851a850a882a587a3a381a081408184a0))).map Grid.toRows)
private def box17503_5_gram560_run0 : Option (Grid 11) := box17503_5_gram560_run0Rows.map Grid.ofRows
private theorem box17503_5_gram560_run0_eq : (box17503_5_gram559_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a851a850a882a587a3a381a081408184a0)) = box17503_5_gram560_run0 := by decide +kernel

private def box17503_5_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram560_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a8))).map Grid.toRows)
private def box17503_5_gram560_run8 : Option (Grid 11) := box17503_5_gram560_run8Rows.map Grid.ofRows
private theorem box17503_5_gram560_run8_eq : (box17503_5_gram560_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a8)) = box17503_5_gram560_run8 := by decide +kernel

private def box17503_5_gram560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram560_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184a981978184a082a09184))).map Grid.toRows)
private def box17503_5_gram560_run16 : Option (Grid 11) := box17503_5_gram560_run16Rows.map Grid.ofRows
private theorem box17503_5_gram560_run16_eq : (box17503_5_gram560_run8.bind (run row17503Orientation.signs 8 0x312021a932a89276a28572859184a981978184a082a09184)) = box17503_5_gram560_run16 := by decide +kernel

private def box17503_5_gram560_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram560_run16.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_5_gram560_run24 : Option (Grid 11) := box17503_5_gram560_run24Rows.map Grid.ofRows
private theorem box17503_5_gram560_run24_eq : (box17503_5_gram560_run16.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_5_gram560_run24 := by decide +kernel

private theorem box17503_5_gram560_run : box17503_5_gram559_left.bind (run row17503Orientation.signs 28 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a851a850a882a587a3a381a081408184a0) = box17503_5_gram560_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a851a850a882a587a3a381a081408184a0 box17503_5_gram560_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a8 box17503_5_gram560_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a89276a28572859184a981978184a082a09184 box17503_5_gram560_run16_eq (box17503_5_gram560_run24_eq)))

def box17503_5_gram560 : Tree 11 := .close 28 0x312021a932a89276a28572859184a981978184a082a09184718387a175a14081a25184a0215075a851a850a882a587a3a381a081408184a0
private theorem box17503_5_gram560_checked : box17503_5_gram560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram559_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram560_run (by decide +kernel)

private def box17503_5_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram559_right.bind (run row17503Orientation.signs 8 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081408184a0))).map Grid.toRows)
private def box17503_5_gram561_run0 : Option (Grid 11) := box17503_5_gram561_run0Rows.map Grid.ofRows
private theorem box17503_5_gram561_run0_eq : (box17503_5_gram559_right.bind (run row17503Orientation.signs 8 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081408184a0)) = box17503_5_gram561_run0 := by decide +kernel

private def box17503_5_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram561_run0.bind (run row17503Orientation.signs 8 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a251))).map Grid.toRows)
private def box17503_5_gram561_run8 : Option (Grid 11) := box17503_5_gram561_run8Rows.map Grid.ofRows
private theorem box17503_5_gram561_run8_eq : (box17503_5_gram561_run0.bind (run row17503Orientation.signs 8 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a251)) = box17503_5_gram561_run8 := by decide +kernel

private def box17503_5_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram561_run8.bind (run row17503Orientation.signs 8 0xa2877296a285928572859543978193814381873184a0))).map Grid.toRows)
private def box17503_5_gram561_run16 : Option (Grid 11) := box17503_5_gram561_run16Rows.map Grid.ofRows
private theorem box17503_5_gram561_run16_eq : (box17503_5_gram561_run8.bind (run row17503Orientation.signs 8 0xa2877296a285928572859543978193814381873184a0)) = box17503_5_gram561_run16 := by decide +kernel

private def box17503_5_gram561_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram561_run16.bind (run row17503Orientation.signs 3 0xa2877296a285))).map Grid.toRows)
private def box17503_5_gram561_run24 : Option (Grid 11) := box17503_5_gram561_run24Rows.map Grid.ofRows
private theorem box17503_5_gram561_run24_eq : (box17503_5_gram561_run16.bind (run row17503Orientation.signs 3 0xa2877296a285)) = box17503_5_gram561_run24 := by decide +kernel

private theorem box17503_5_gram561_run : box17503_5_gram559_right.bind (run row17503Orientation.signs 27 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081408184a0) = box17503_5_gram561_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081408184a0 box17503_5_gram561_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a251 box17503_5_gram561_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa2877296a285928572859543978193814381873184a0 box17503_5_gram561_run16_eq (box17503_5_gram561_run24_eq)))

def box17503_5_gram561 : Tree 11 := .close 27 0xa2877296a285928572859543978193814381873184a082a075a89184718387a154a14081a25184a053a851a887a3a381a081408184a0
private theorem box17503_5_gram561_checked : box17503_5_gram561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram559_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram561_run (by decide +kernel)

def box17503_5_gram559 : Tree 11 := .split 0 0x0 8 10 (-107421595418692) box17503_5_gram560 box17503_5_gram561
private theorem box17503_5_gram559_checked : box17503_5_gram559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram558_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram559_run box17503_5_gram559_left_eq box17503_5_gram559_right_eq box17503_5_gram560_checked box17503_5_gram561_checked

private def box17503_5_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram558_right.bind (run row17503Orientation.signs 4 0x9041938191a4a041))).map Grid.toRows)
private def box17503_5_gram562_run0 : Option (Grid 11) := box17503_5_gram562_run0Rows.map Grid.ofRows
private theorem box17503_5_gram562_run0_eq : (box17503_5_gram558_right.bind (run row17503Orientation.signs 4 0x9041938191a4a041)) = box17503_5_gram562_run0 := by decide +kernel

private theorem box17503_5_gram562_run : box17503_5_gram558_right.bind (run row17503Orientation.signs 4 0x9041938191a4a041) = box17503_5_gram562_run0 :=
  box17503_5_gram562_run0_eq

private def box17503_5_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram562_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram562_left : Option (Grid 11) := box17503_5_gram562_leftRows.map Grid.ofRows
private theorem box17503_5_gram562_left_eq : splitChild? row17503Orientation.signs box17503_5_gram562_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram562_left := by decide +kernel

private def box17503_5_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram562_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram562_right : Option (Grid 11) := box17503_5_gram562_rightRows.map Grid.ofRows
private theorem box17503_5_gram562_right_eq : splitChild? row17503Orientation.signs box17503_5_gram562_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram562_right := by decide +kernel

private def box17503_5_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram562_left.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a0215053a851a850a882a5a381a081408184a0))).map Grid.toRows)
private def box17503_5_gram563_run0 : Option (Grid 11) := box17503_5_gram563_run0Rows.map Grid.ofRows
private theorem box17503_5_gram563_run0_eq : (box17503_5_gram562_left.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a0215053a851a850a882a5a381a081408184a0)) = box17503_5_gram563_run0 := by decide +kernel

private def box17503_5_gram563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram563_run0.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a02150))).map Grid.toRows)
private def box17503_5_gram563_run8 : Option (Grid 11) := box17503_5_gram563_run8Rows.map Grid.ofRows
private theorem box17503_5_gram563_run8_eq : (box17503_5_gram563_run0.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a02150)) = box17503_5_gram563_run8 := by decide +kernel

private def box17503_5_gram563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram563_run8.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a0))).map Grid.toRows)
private def box17503_5_gram563_run16 : Option (Grid 11) := box17503_5_gram563_run16Rows.map Grid.ofRows
private theorem box17503_5_gram563_run16_eq : (box17503_5_gram563_run8.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a0)) = box17503_5_gram563_run16 := by decide +kernel

private def box17503_5_gram563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram563_run16.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a1))).map Grid.toRows)
private def box17503_5_gram563_run24 : Option (Grid 11) := box17503_5_gram563_run24Rows.map Grid.ofRows
private theorem box17503_5_gram563_run24_eq : (box17503_5_gram563_run16.bind (run row17503Orientation.signs 8 0xa941a92191802180a920a285905292a1)) = box17503_5_gram563_run24 := by decide +kernel

private theorem box17503_5_gram563_run : box17503_5_gram562_left.bind (run row17503Orientation.signs 32 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a0215053a851a850a882a5a381a081408184a0) = box17503_5_gram563_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a0215053a851a850a882a5a381a081408184a0 box17503_5_gram563_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a02150 box17503_5_gram563_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a0 box17503_5_gram563_run16_eq (box17503_5_gram563_run24_eq)))

def box17503_5_gram563 : Tree 11 := .close 32 0xa941a92191802180a920a285905292a182a0a9802180213032a8a285908182a09084954354a14381a251904184a0215053a851a850a882a5a381a081408184a0
private theorem box17503_5_gram563_checked : box17503_5_gram563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram562_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram563_run (by decide +kernel)

private def box17503_5_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram562_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a2859184954384a082a054a14081a25184a053a851a850a8a3814381a081))).map Grid.toRows)
private def box17503_5_gram564_run0 : Option (Grid 11) := box17503_5_gram564_run0Rows.map Grid.ofRows
private theorem box17503_5_gram564_run0_eq : (box17503_5_gram562_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a2859184954384a082a054a14081a25184a053a851a850a8a3814381a081)) = box17503_5_gram564_run0 := by decide +kernel

private def box17503_5_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram564_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a2859184954384a082a054a14081))).map Grid.toRows)
private def box17503_5_gram564_run8 : Option (Grid 11) := box17503_5_gram564_run8Rows.map Grid.ofRows
private theorem box17503_5_gram564_run8_eq : (box17503_5_gram564_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98121a0a2859184954384a082a054a14081)) = box17503_5_gram564_run8 := by decide +kernel

private def box17503_5_gram564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram564_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981))).map Grid.toRows)
private def box17503_5_gram564_run16 : Option (Grid 11) := box17503_5_gram564_run16Rows.map Grid.ofRows
private theorem box17503_5_gram564_run16_eq : (box17503_5_gram564_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981)) = box17503_5_gram564_run16 := by decide +kernel

private theorem box17503_5_gram564_run : box17503_5_gram562_right.bind (run row17503Orientation.signs 21 0x809490a2905292a1a98121a0a2859184954384a082a054a14081a25184a053a851a850a8a3814381a081) = box17503_5_gram564_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a98121a0a2859184954384a082a054a14081a25184a053a851a850a8a3814381a081 box17503_5_gram564_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a98121a0a2859184954384a082a054a14081 box17503_5_gram564_run8_eq (box17503_5_gram564_run16_eq))

def box17503_5_gram564 : Tree 11 := .close 21 0x809490a2905292a1a98121a0a2859184954384a082a054a14081a25184a053a851a850a8a3814381a081
private theorem box17503_5_gram564_checked : box17503_5_gram564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram562_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram564_run (by decide +kernel)

def box17503_5_gram562 : Tree 11 := .split 4 0x9041938191a4a041 8 10 (-107421595418692) box17503_5_gram563 box17503_5_gram564
private theorem box17503_5_gram562_checked : box17503_5_gram562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram558_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram562_run box17503_5_gram562_left_eq box17503_5_gram562_right_eq box17503_5_gram563_checked box17503_5_gram564_checked

def box17503_5_gram558 : Tree 11 := .split 5 0xa081a041408184a18031 1 10 (132957403678015) box17503_5_gram559 box17503_5_gram562
private theorem box17503_5_gram558_checked : box17503_5_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram557_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram558_run box17503_5_gram558_left_eq box17503_5_gram558_right_eq box17503_5_gram559_checked box17503_5_gram562_checked

private def box17503_5_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram557_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram565_run0 : Option (Grid 11) := box17503_5_gram565_run0Rows.map Grid.ofRows
private theorem box17503_5_gram565_run0_eq : (box17503_5_gram557_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram565_run0 := by decide +kernel

private theorem box17503_5_gram565_run : box17503_5_gram557_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram565_run0 :=
  box17503_5_gram565_run0_eq

private def box17503_5_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram565_run0 0 0 1 10 (132957403678015) false).map Grid.toRows)
private def box17503_5_gram565_left : Option (Grid 11) := box17503_5_gram565_leftRows.map Grid.ofRows
private theorem box17503_5_gram565_left_eq : splitChild? row17503Orientation.signs box17503_5_gram565_run0 0 0 1 10 (132957403678015) false = box17503_5_gram565_left := by decide +kernel

private def box17503_5_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram565_run0 0 0 1 10 (132957403678015) true).map Grid.toRows)
private def box17503_5_gram565_right : Option (Grid 11) := box17503_5_gram565_rightRows.map Grid.ofRows
private theorem box17503_5_gram565_right_eq : splitChild? row17503Orientation.signs box17503_5_gram565_run0 0 0 1 10 (132957403678015) true = box17503_5_gram565_right := by decide +kernel

private def box17503_5_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram565_left.bind (run row17503Orientation.signs 6 0xa04190414381408184a1a981))).map Grid.toRows)
private def box17503_5_gram566_run0 : Option (Grid 11) := box17503_5_gram566_run0Rows.map Grid.ofRows
private theorem box17503_5_gram566_run0_eq : (box17503_5_gram565_left.bind (run row17503Orientation.signs 6 0xa04190414381408184a1a981)) = box17503_5_gram566_run0 := by decide +kernel

private theorem box17503_5_gram566_run : box17503_5_gram565_left.bind (run row17503Orientation.signs 6 0xa04190414381408184a1a981) = box17503_5_gram566_run0 :=
  box17503_5_gram566_run0_eq

private def box17503_5_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram566_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram566_left : Option (Grid 11) := box17503_5_gram566_leftRows.map Grid.ofRows
private theorem box17503_5_gram566_left_eq : splitChild? row17503Orientation.signs box17503_5_gram566_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram566_left := by decide +kernel

private def box17503_5_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram566_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram566_right : Option (Grid 11) := box17503_5_gram566_rightRows.map Grid.ofRows
private theorem box17503_5_gram566_right_eq : splitChild? row17503Orientation.signs box17503_5_gram566_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram566_right := by decide +kernel

private def box17503_5_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram566_left.bind (run row17503Orientation.signs 4 0xa25191a851a882a5))).map Grid.toRows)
private def box17503_5_gram567_run0 : Option (Grid 11) := box17503_5_gram567_run0Rows.map Grid.ofRows
private theorem box17503_5_gram567_run0_eq : (box17503_5_gram566_left.bind (run row17503Orientation.signs 4 0xa25191a851a882a5)) = box17503_5_gram567_run0 := by decide +kernel

private theorem box17503_5_gram567_run : box17503_5_gram566_left.bind (run row17503Orientation.signs 4 0xa25191a851a882a5) = box17503_5_gram567_run0 :=
  box17503_5_gram567_run0_eq

private def box17503_5_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram567_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram567_left : Option (Grid 11) := box17503_5_gram567_leftRows.map Grid.ofRows
private theorem box17503_5_gram567_left_eq : splitChild? row17503Orientation.signs box17503_5_gram567_run0 0 0 1 8 (134978309259830) false = box17503_5_gram567_left := by decide +kernel

private def box17503_5_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram567_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram567_right : Option (Grid 11) := box17503_5_gram567_rightRows.map Grid.ofRows
private theorem box17503_5_gram567_right_eq : splitChild? row17503Orientation.signs box17503_5_gram567_run0 0 0 1 8 (134978309259830) true = box17503_5_gram567_right := by decide +kernel

private def box17503_5_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram567_left.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a850a8918484a190a1a981a381a0818031))).map Grid.toRows)
private def box17503_5_gram568_run0 : Option (Grid 11) := box17503_5_gram568_run0Rows.map Grid.ofRows
private theorem box17503_5_gram568_run0_eq : (box17503_5_gram567_left.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a850a8918484a190a1a981a381a0818031)) = box17503_5_gram568_run0 := by decide +kernel

private def box17503_5_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram568_run0.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a8))).map Grid.toRows)
private def box17503_5_gram568_run8 : Option (Grid 11) := box17503_5_gram568_run8Rows.map Grid.ofRows
private theorem box17503_5_gram568_run8_eq : (box17503_5_gram568_run0.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a8)) = box17503_5_gram568_run8 := by decide +kernel

private def box17503_5_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram568_run8.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981))).map Grid.toRows)
private def box17503_5_gram568_run16 : Option (Grid 11) := box17503_5_gram568_run16Rows.map Grid.ofRows
private theorem box17503_5_gram568_run16_eq : (box17503_5_gram568_run8.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981)) = box17503_5_gram568_run16 := by decide +kernel

private def box17503_5_gram568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram568_run16.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985))).map Grid.toRows)
private def box17503_5_gram568_run24 : Option (Grid 11) := box17503_5_gram568_run24Rows.map Grid.ofRows
private theorem box17503_5_gram568_run24_eq : (box17503_5_gram568_run16.bind (run row17503Orientation.signs 8 0x9052953292a19381a92191802130a920321021a932a891a8a985)) = box17503_5_gram568_run24 := by decide +kernel

private def box17503_5_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram568_run24.bind (run row17503Orientation.signs 5 0x9052953292a19381a921))).map Grid.toRows)
private def box17503_5_gram568_run32 : Option (Grid 11) := box17503_5_gram568_run32Rows.map Grid.ofRows
private theorem box17503_5_gram568_run32_eq : (box17503_5_gram568_run24.bind (run row17503Orientation.signs 5 0x9052953292a19381a921)) = box17503_5_gram568_run32 := by decide +kernel

private theorem box17503_5_gram568_run : box17503_5_gram567_left.bind (run row17503Orientation.signs 37 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a850a8918484a190a1a981a381a0818031) = box17503_5_gram568_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a850a8918484a190a1a981a381a0818031 box17503_5_gram568_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a8 box17503_5_gram568_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981 box17503_5_gram568_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9052953292a19381a92191802130a920321021a932a891a8a985 box17503_5_gram568_run24_eq (box17503_5_gram568_run32_eq))))

def box17503_5_gram568 : Tree 11 := .close 37 0x9052953292a19381a92191802130a920321021a932a891a8a985a285a94395439062605254a192a1a981938143819081a25182a0215053a851a850a8918484a190a1a981a381a0818031
private theorem box17503_5_gram568_checked : box17503_5_gram568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram567_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram568_run (by decide +kernel)

private def box17503_5_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram567_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a985a285954354a193814381408182a053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram569_run0 : Option (Grid 11) := box17503_5_gram569_run0Rows.map Grid.ofRows
private theorem box17503_5_gram569_run0_eq : (box17503_5_gram567_right.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a985a285954354a193814381408182a053a891a851a850a884a1a381a0818031)) = box17503_5_gram569_run0 := by decide +kernel

private def box17503_5_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram569_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a985a285954354a193814381408182a0))).map Grid.toRows)
private def box17503_5_gram569_run8 : Option (Grid 11) := box17503_5_gram569_run8Rows.map Grid.ofRows
private theorem box17503_5_gram569_run8_eq : (box17503_5_gram569_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a985a285954354a193814381408182a0)) = box17503_5_gram569_run8 := by decide +kernel

private def box17503_5_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram569_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_5_gram569_run16 : Option (Grid 11) := box17503_5_gram569_run16Rows.map Grid.ofRows
private theorem box17503_5_gram569_run16_eq : (box17503_5_gram569_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_5_gram569_run16 := by decide +kernel

private theorem box17503_5_gram569_run : box17503_5_gram567_right.bind (run row17503Orientation.signs 21 0x809490a2905292a121a0a985a285954354a193814381408182a053a891a851a850a884a1a381a0818031) = box17503_5_gram569_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a0a985a285954354a193814381408182a053a891a851a850a884a1a381a0818031 box17503_5_gram569_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a0a985a285954354a193814381408182a0 box17503_5_gram569_run8_eq (box17503_5_gram569_run16_eq))

def box17503_5_gram569 : Tree 11 := .close 21 0x809490a2905292a121a0a985a285954354a193814381408182a053a891a851a850a884a1a381a0818031
private theorem box17503_5_gram569_checked : box17503_5_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram567_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram569_run (by decide +kernel)

def box17503_5_gram567 : Tree 11 := .split 4 0xa25191a851a882a5 1 8 (134978309259830) box17503_5_gram568 box17503_5_gram569
private theorem box17503_5_gram567_checked : box17503_5_gram567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram566_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram567_run box17503_5_gram567_left_eq box17503_5_gram567_right_eq box17503_5_gram568_checked box17503_5_gram569_checked

private def box17503_5_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram566_right.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381a25175a853a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_5_gram570_run0 : Option (Grid 11) := box17503_5_gram570_run0Rows.map Grid.ofRows
private theorem box17503_5_gram570_run0_eq : (box17503_5_gram566_right.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381a25175a853a851a850a884a1a381a081)) = box17503_5_gram570_run0 := by decide +kernel

private def box17503_5_gram570_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram570_run0.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381))).map Grid.toRows)
private def box17503_5_gram570_run8 : Option (Grid 11) := box17503_5_gram570_run8Rows.map Grid.ofRows
private theorem box17503_5_gram570_run8_eq : (box17503_5_gram570_run0.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381)) = box17503_5_gram570_run8 := by decide +kernel

private def box17503_5_gram570_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram570_run8.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a1))).map Grid.toRows)
private def box17503_5_gram570_run16 : Option (Grid 11) := box17503_5_gram570_run16Rows.map Grid.ofRows
private theorem box17503_5_gram570_run16_eq : (box17503_5_gram570_run8.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a1)) = box17503_5_gram570_run16 := by decide +kernel

private def box17503_5_gram570_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram570_run16.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276))).map Grid.toRows)
private def box17503_5_gram570_run24 : Option (Grid 11) := box17503_5_gram570_run24Rows.map Grid.ofRows
private theorem box17503_5_gram570_run24_eq : (box17503_5_gram570_run16.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276)) = box17503_5_gram570_run24 := by decide +kernel

private def box17503_5_gram570_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram570_run24.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a041429840989276))).map Grid.toRows)
private def box17503_5_gram570_run32 : Option (Grid 11) := box17503_5_gram570_run32Rows.map Grid.ofRows
private theorem box17503_5_gram570_run32_eq : (box17503_5_gram570_run24.bind (run row17503Orientation.signs 8 0x90a2a04240a19081a941a041429840989276)) = box17503_5_gram570_run32 := by decide +kernel

private def box17503_5_gram570_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram570_run32.bind (run row17503Orientation.signs 1 0x90a2))).map Grid.toRows)
private def box17503_5_gram570_run40 : Option (Grid 11) := box17503_5_gram570_run40Rows.map Grid.ofRows
private theorem box17503_5_gram570_run40_eq : (box17503_5_gram570_run32.bind (run row17503Orientation.signs 1 0x90a2)) = box17503_5_gram570_run40 := by decide +kernel

private theorem box17503_5_gram570_run : box17503_5_gram566_right.bind (run row17503Orientation.signs 41 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381a25175a853a851a850a884a1a381a081) = box17503_5_gram570_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381a25175a853a851a850a884a1a381a081 box17503_5_gram570_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381 box17503_5_gram570_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a1 box17503_5_gram570_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276 box17503_5_gram570_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x90a2a04240a19081a941a041429840989276 box17503_5_gram570_run32_eq (box17503_5_gram570_run40_eq)))))

def box17503_5_gram570 : Tree 11 := .close 41 0x90a2a04240a19081a941a04142984098927691a2905292a190a19781a94191a29276954372a121a0a28582a0a28571a487a174a182a042a087a5745375a154a19381a25175a853a851a850a884a1a381a081
private theorem box17503_5_gram570_checked : box17503_5_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram566_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram570_run (by decide +kernel)

def box17503_5_gram566 : Tree 11 := .split 6 0xa04190414381408184a1a981 8 10 (-107421595418692) box17503_5_gram567 box17503_5_gram570
private theorem box17503_5_gram566_checked : box17503_5_gram566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram565_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram566_run box17503_5_gram566_left_eq box17503_5_gram566_right_eq box17503_5_gram567_checked box17503_5_gram570_checked

private def box17503_5_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram565_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_5_gram571_run0 : Option (Grid 11) := box17503_5_gram571_run0Rows.map Grid.ofRows
private theorem box17503_5_gram571_run0_eq : (box17503_5_gram565_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_5_gram571_run0 := by decide +kernel

private theorem box17503_5_gram571_run : box17503_5_gram565_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_5_gram571_run0 :=
  box17503_5_gram571_run0_eq

private def box17503_5_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram571_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram571_left : Option (Grid 11) := box17503_5_gram571_leftRows.map Grid.ofRows
private theorem box17503_5_gram571_left_eq : splitChild? row17503Orientation.signs box17503_5_gram571_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram571_left := by decide +kernel

private def box17503_5_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram571_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram571_right : Option (Grid 11) := box17503_5_gram571_rightRows.map Grid.ofRows
private theorem box17503_5_gram571_right_eq : splitChild? row17503Orientation.signs box17503_5_gram571_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram571_right := by decide +kernel

private def box17503_5_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram571_left.bind (run row17503Orientation.signs 5 0x903154a1938191a851a8))).map Grid.toRows)
private def box17503_5_gram572_run0 : Option (Grid 11) := box17503_5_gram572_run0Rows.map Grid.ofRows
private theorem box17503_5_gram572_run0_eq : (box17503_5_gram571_left.bind (run row17503Orientation.signs 5 0x903154a1938191a851a8)) = box17503_5_gram572_run0 := by decide +kernel

private theorem box17503_5_gram572_run : box17503_5_gram571_left.bind (run row17503Orientation.signs 5 0x903154a1938191a851a8) = box17503_5_gram572_run0 :=
  box17503_5_gram572_run0_eq

private def box17503_5_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram572_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram572_left : Option (Grid 11) := box17503_5_gram572_leftRows.map Grid.ofRows
private theorem box17503_5_gram572_left_eq : splitChild? row17503Orientation.signs box17503_5_gram572_run0 0 0 1 8 (134978309259830) false = box17503_5_gram572_left := by decide +kernel

private def box17503_5_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram572_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram572_right : Option (Grid 11) := box17503_5_gram572_rightRows.map Grid.ofRows
private theorem box17503_5_gram572_right_eq : splitChild? row17503Orientation.signs box17503_5_gram572_run0 0 0 1 8 (134978309259830) true = box17503_5_gram572_right := by decide +kernel

private def box17503_5_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram572_left.bind (run row17503Orientation.signs 8 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a850a884a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_5_gram573_run0 : Option (Grid 11) := box17503_5_gram573_run0Rows.map Grid.ofRows
private theorem box17503_5_gram573_run0_eq : (box17503_5_gram572_left.bind (run row17503Orientation.signs 8 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a850a884a1a981a3819381a08190818031)) = box17503_5_gram573_run0 := by decide +kernel

private def box17503_5_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram573_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a8))).map Grid.toRows)
private def box17503_5_gram573_run8 : Option (Grid 11) := box17503_5_gram573_run8Rows.map Grid.ofRows
private theorem box17503_5_gram573_run8_eq : (box17503_5_gram573_run0.bind (run row17503Orientation.signs 8 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a8)) = box17503_5_gram573_run8 := by decide +kernel

private def box17503_5_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram573_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a12130321032a921a9a985a285a94395436052))).map Grid.toRows)
private def box17503_5_gram573_run16 : Option (Grid 11) := box17503_5_gram573_run16Rows.map Grid.ofRows
private theorem box17503_5_gram573_run16_eq : (box17503_5_gram573_run8.bind (run row17503Orientation.signs 8 0x806486926092905292a12130321032a921a9a985a285a94395436052)) = box17503_5_gram573_run16 := by decide +kernel

private def box17503_5_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram573_run16.bind (run row17503Orientation.signs 6 0x806486926092905292a12130))).map Grid.toRows)
private def box17503_5_gram573_run24 : Option (Grid 11) := box17503_5_gram573_run24Rows.map Grid.ofRows
private theorem box17503_5_gram573_run24_eq : (box17503_5_gram573_run16.bind (run row17503Orientation.signs 6 0x806486926092905292a12130)) = box17503_5_gram573_run24 := by decide +kernel

private theorem box17503_5_gram573_run : box17503_5_gram572_left.bind (run row17503Orientation.signs 30 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a850a884a1a981a3819381a08190818031) = box17503_5_gram573_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a850a884a1a981a3819381a08190818031 box17503_5_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a8 box17503_5_gram573_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x806486926092905292a12130321032a921a9a985a285a94395436052 box17503_5_gram573_run16_eq (box17503_5_gram573_run24_eq)))

def box17503_5_gram573 : Tree 11 := .close 30 0x806486926092905292a12130321032a921a9a985a285a9439543605254a14381408182a0a250215053a851a850a884a1a981a3819381a08190818031
private theorem box17503_5_gram573_checked : box17503_5_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram572_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram573_run (by decide +kernel)

private def box17503_5_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram572_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a853a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_5_gram574_run0 : Option (Grid 11) := box17503_5_gram574_run0Rows.map Grid.ofRows
private theorem box17503_5_gram574_run0_eq : (box17503_5_gram572_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a853a891a851a8718387a184a1a3818031)) = box17503_5_gram574_run0 := by decide +kernel

private def box17503_5_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram574_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a8))).map Grid.toRows)
private def box17503_5_gram574_run8 : Option (Grid 11) := box17503_5_gram574_run8Rows.map Grid.ofRows
private theorem box17503_5_gram574_run8_eq : (box17503_5_gram574_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a8)) = box17503_5_gram574_run8 := by decide +kernel

private def box17503_5_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram574_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381a251725121505198a9859543))).map Grid.toRows)
private def box17503_5_gram574_run16 : Option (Grid 11) := box17503_5_gram574_run16Rows.map Grid.ofRows
private theorem box17503_5_gram574_run16_eq : (box17503_5_gram574_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a491a4a9439381a251725121505198a9859543)) = box17503_5_gram574_run16 := by decide +kernel

private def box17503_5_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram574_run16.bind (run row17503Orientation.signs 6 0x312032a921a9927697a491a4))).map Grid.toRows)
private def box17503_5_gram574_run24 : Option (Grid 11) := box17503_5_gram574_run24Rows.map Grid.ofRows
private theorem box17503_5_gram574_run24_eq : (box17503_5_gram574_run16.bind (run row17503Orientation.signs 6 0x312032a921a9927697a491a4)) = box17503_5_gram574_run24 := by decide +kernel

private theorem box17503_5_gram574_run : box17503_5_gram572_right.bind (run row17503Orientation.signs 30 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a853a891a851a8718387a184a1a3818031) = box17503_5_gram574_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a853a891a851a8718387a184a1a3818031 box17503_5_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a8 box17503_5_gram574_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9927697a491a4a9439381a251725121505198a9859543 box17503_5_gram574_run16_eq (box17503_5_gram574_run24_eq)))

def box17503_5_gram574 : Tree 11 := .close 30 0x312032a921a9927697a491a4a9439381a251725121505198a9859543504375a174a154a143814081745175a853a891a851a8718387a184a1a3818031
private theorem box17503_5_gram574_checked : box17503_5_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram572_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram574_run (by decide +kernel)

def box17503_5_gram572 : Tree 11 := .split 5 0x903154a1938191a851a8 1 8 (134978309259830) box17503_5_gram573 box17503_5_gram574
private theorem box17503_5_gram572_checked : box17503_5_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram571_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram572_run box17503_5_gram572_left_eq box17503_5_gram572_right_eq box17503_5_gram573_checked box17503_5_gram574_checked

private def box17503_5_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram571_right.bind (run row17503Orientation.signs 7 0x54a1a25153a891a851a884a1a381))).map Grid.toRows)
private def box17503_5_gram575_run0 : Option (Grid 11) := box17503_5_gram575_run0Rows.map Grid.ofRows
private theorem box17503_5_gram575_run0_eq : (box17503_5_gram571_right.bind (run row17503Orientation.signs 7 0x54a1a25153a891a851a884a1a381)) = box17503_5_gram575_run0 := by decide +kernel

private theorem box17503_5_gram575_run : box17503_5_gram571_right.bind (run row17503Orientation.signs 7 0x54a1a25153a891a851a884a1a381) = box17503_5_gram575_run0 :=
  box17503_5_gram575_run0_eq

private def box17503_5_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram575_run0 0 0 1 8 (134978309259830) false).map Grid.toRows)
private def box17503_5_gram575_left : Option (Grid 11) := box17503_5_gram575_leftRows.map Grid.ofRows
private theorem box17503_5_gram575_left_eq : splitChild? row17503Orientation.signs box17503_5_gram575_run0 0 0 1 8 (134978309259830) false = box17503_5_gram575_left := by decide +kernel

private def box17503_5_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram575_run0 0 0 1 8 (134978309259830) true).map Grid.toRows)
private def box17503_5_gram575_right : Option (Grid 11) := box17503_5_gram575_rightRows.map Grid.ofRows
private theorem box17503_5_gram575_right_eq : splitChild? row17503Orientation.signs box17503_5_gram575_run0 0 0 1 8 (134978309259830) true = box17503_5_gram575_right := by decide +kernel

private def box17503_5_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram575_left.bind (run row17503Orientation.signs 8 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a9859184954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram576_run0 : Option (Grid 11) := box17503_5_gram576_run0Rows.map Grid.ofRows
private theorem box17503_5_gram576_run0_eq : (box17503_5_gram575_left.bind (run row17503Orientation.signs 8 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a9859184954384a1a38193814381a0818031)) = box17503_5_gram576_run0 := by decide +kernel

private def box17503_5_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram576_run0.bind (run row17503Orientation.signs 8 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a985))).map Grid.toRows)
private def box17503_5_gram576_run8 : Option (Grid 11) := box17503_5_gram576_run8Rows.map Grid.ofRows
private theorem box17503_5_gram576_run8_eq : (box17503_5_gram576_run0.bind (run row17503Orientation.signs 8 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a985)) = box17503_5_gram576_run8 := by decide +kernel

private def box17503_5_gram576_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram576_run8.bind (run row17503Orientation.signs 8 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a1))).map Grid.toRows)
private def box17503_5_gram576_run16 : Option (Grid 11) := box17503_5_gram576_run16Rows.map Grid.ofRows
private theorem box17503_5_gram576_run16_eq : (box17503_5_gram576_run8.bind (run row17503Orientation.signs 8 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a1)) = box17503_5_gram576_run16 := by decide +kernel

private def box17503_5_gram576_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram576_run16.bind (run row17503Orientation.signs 6 0x953292a1938121a0321032a9))).map Grid.toRows)
private def box17503_5_gram576_run24 : Option (Grid 11) := box17503_5_gram576_run24Rows.map Grid.ofRows
private theorem box17503_5_gram576_run24_eq : (box17503_5_gram576_run16.bind (run row17503Orientation.signs 6 0x953292a1938121a0321032a9)) = box17503_5_gram576_run24 := by decide +kernel

private theorem box17503_5_gram576_run : box17503_5_gram575_left.bind (run row17503Orientation.signs 30 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a9859184954384a1a38193814381a0818031) = box17503_5_gram576_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a9859184954384a1a38193814381a0818031 box17503_5_gram576_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a985 box17503_5_gram576_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a1 box17503_5_gram576_run16_eq (box17503_5_gram576_run24_eq)))

def box17503_5_gram576 : Tree 11 := .close 30 0x953292a1938121a0321032a921a991a8a985a28591a4a943954354a19381438182a0215053a851a850a8a9859184954384a1a38193814381a0818031
private theorem box17503_5_gram576_checked : box17503_5_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram575_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram576_run (by decide +kernel)

private def box17503_5_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram575_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram577_run0 : Option (Grid 11) := box17503_5_gram577_run0Rows.map Grid.ofRows
private theorem box17503_5_gram577_run0_eq : (box17503_5_gram575_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031)) = box17503_5_gram577_run0 := by decide +kernel

private def box17503_5_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram577_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a091a8))).map Grid.toRows)
private def box17503_5_gram577_run8 : Option (Grid 11) := box17503_5_gram577_run8Rows.map Grid.ofRows
private theorem box17503_5_gram577_run8_eq : (box17503_5_gram577_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28591a4a9439381438182a091a8)) = box17503_5_gram577_run8 := by decide +kernel

private def box17503_5_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram577_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_5_gram577_run16 : Option (Grid 11) := box17503_5_gram577_run16Rows.map Grid.ofRows
private theorem box17503_5_gram577_run16_eq : (box17503_5_gram577_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_5_gram577_run16 := by decide +kernel

private theorem box17503_5_gram577_run : box17503_5_gram575_right.bind (run row17503Orientation.signs 18 0x312032a921a9a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031) = box17503_5_gram577_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031 box17503_5_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a28591a4a9439381438182a091a8 box17503_5_gram577_run8_eq (box17503_5_gram577_run16_eq))

def box17503_5_gram577 : Tree 11 := .close 18 0x312032a921a9a28591a4a9439381438182a091a8a985954384a1a38193814381a0818031
private theorem box17503_5_gram577_checked : box17503_5_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram575_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram577_run (by decide +kernel)

def box17503_5_gram575 : Tree 11 := .split 7 0x54a1a25153a891a851a884a1a381 1 8 (134978309259830) box17503_5_gram576 box17503_5_gram577
private theorem box17503_5_gram575_checked : box17503_5_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram571_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram575_run box17503_5_gram575_left_eq box17503_5_gram575_right_eq box17503_5_gram576_checked box17503_5_gram577_checked

def box17503_5_gram571 : Tree 11 := .split 2 0x91a451a4 8 10 (-107421595418692) box17503_5_gram572 box17503_5_gram575
private theorem box17503_5_gram571_checked : box17503_5_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram565_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram571_run box17503_5_gram571_left_eq box17503_5_gram571_right_eq box17503_5_gram572_checked box17503_5_gram575_checked

def box17503_5_gram565 : Tree 11 := .split 1 0x8031 1 10 (132957403678015) box17503_5_gram566 box17503_5_gram571
private theorem box17503_5_gram565_checked : box17503_5_gram565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram557_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram565_run box17503_5_gram565_left_eq box17503_5_gram565_right_eq box17503_5_gram566_checked box17503_5_gram571_checked

def box17503_5_gram557 : Tree 11 := .split 0 0x0 1 8 (122614586246532) box17503_5_gram558 box17503_5_gram565
theorem box17503_5_gram557_checked : box17503_5_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram531_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram557_run box17503_5_gram557_left_eq box17503_5_gram557_right_eq box17503_5_gram558_checked box17503_5_gram565_checked

end LinePackings.DirectSubgraphs.Order11StressFaces

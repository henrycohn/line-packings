module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1837_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_22_gram1867_run0 : Option (Grid 12) := box27686_22_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1867_run0_eq : (box27686_22_gram1837_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_22_gram1867_run0 := by decide +kernel

private theorem box27686_22_gram1867_run : box27686_22_gram1837_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_22_gram1867_run0 :=
  box27686_22_gram1867_run0_eq

private def box27686_22_gram1867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1867_run0 0 0 3 7 (77677080496701) false).map Grid.toRows)
private def box27686_22_gram1867_left : Option (Grid 12) := box27686_22_gram1867_leftRows.map Grid.ofRows
private theorem box27686_22_gram1867_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1867_run0 0 0 3 7 (77677080496701) false = box27686_22_gram1867_left := by decide +kernel

private def box27686_22_gram1867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1867_run0 0 0 3 7 (77677080496701) true).map Grid.toRows)
private def box27686_22_gram1867_right : Option (Grid 12) := box27686_22_gram1867_rightRows.map Grid.ofRows
private theorem box27686_22_gram1867_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1867_run0 0 0 3 7 (77677080496701) true = box27686_22_gram1867_right := by decide +kernel

private def box27686_22_gram1868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1867_left.bind (run row27686Orientation.signs 12 0x637232a0a27376a232a0a273a031327043a7a072a3717031))).map Grid.toRows)
private def box27686_22_gram1868_run0 : Option (Grid 12) := box27686_22_gram1868_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1868_run0_eq : (box27686_22_gram1867_left.bind (run row27686Orientation.signs 12 0x637232a0a27376a232a0a273a031327043a7a072a3717031)) = box27686_22_gram1868_run0 := by decide +kernel

private theorem box27686_22_gram1868_run : box27686_22_gram1867_left.bind (run row27686Orientation.signs 12 0x637232a0a27376a232a0a273a031327043a7a072a3717031) = box27686_22_gram1868_run0 :=
  box27686_22_gram1868_run0_eq

private def box27686_22_gram1868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1868_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1868_left : Option (Grid 12) := box27686_22_gram1868_leftRows.map Grid.ofRows
private theorem box27686_22_gram1868_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1868_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1868_left := by decide +kernel

private def box27686_22_gram1868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1868_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1868_right : Option (Grid 12) := box27686_22_gram1868_rightRows.map Grid.ofRows
private theorem box27686_22_gram1868_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1868_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1868_right := by decide +kernel

private def box27686_22_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1868_left.bind (run row27686Orientation.signs 32 0xa27381732173a073a37287a132a0617587a3a27382738173a073a37287a1762132a021a7617587a3a273a073a37232a0a273a073a372762132a0974021a761a5a2732173a073a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031))).map Grid.toRows)
private def box27686_22_gram1869_run0 : Option (Grid 12) := box27686_22_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1869_run0_eq : (box27686_22_gram1868_left.bind (run row27686Orientation.signs 32 0xa27381732173a073a37287a132a0617587a3a27382738173a073a37287a1762132a021a7617587a3a273a073a37232a0a273a073a372762132a0974021a761a5a2732173a073a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031)) = box27686_22_gram1869_run0 := by decide +kernel

private def box27686_22_gram1869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1869_run0.bind (run row27686Orientation.signs 24 0xa27381732173a073a37287a132a0617587a3a27382738173a073a37287a1762132a021a7617587a3a273a073a37232a0))).map Grid.toRows)
private def box27686_22_gram1869_run32 : Option (Grid 12) := box27686_22_gram1869_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1869_run32_eq : (box27686_22_gram1869_run0.bind (run row27686Orientation.signs 24 0xa27381732173a073a37287a132a0617587a3a27382738173a073a37287a1762132a021a7617587a3a273a073a37232a0)) = box27686_22_gram1869_run32 := by decide +kernel

private theorem box27686_22_gram1869_run : box27686_22_gram1868_left.bind (run row27686Orientation.signs 56 0xa27381732173a073a37287a132a0617587a3a27382738173a073a37287a1762132a021a7617587a3a273a073a37232a0a273a073a372762132a0974021a761a5a2732173a073a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031) = box27686_22_gram1869_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xa27381732173a073a37287a132a0617587a3a27382738173a073a37287a1762132a021a7617587a3a273a073a37232a0a273a073a372762132a0974021a761a5a2732173a073a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031 box27686_22_gram1869_run0_eq (box27686_22_gram1869_run32_eq)

private def box27686_22_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1869_run32 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1869_left : Option (Grid 12) := box27686_22_gram1869_leftRows.map Grid.ofRows
private theorem box27686_22_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1869_run32 0 0 1 10 (150992513048507) false = box27686_22_gram1869_left := by decide +kernel

private def box27686_22_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1869_run32 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1869_right : Option (Grid 12) := box27686_22_gram1869_rightRows.map Grid.ofRows
private theorem box27686_22_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1869_run32 0 0 1 10 (150992513048507) true = box27686_22_gram1869_right := by decide +kernel

private def box27686_22_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1869_left.bind (run row27686Orientation.signs 32 0x763232617631632132a063b996b8b39821a798b6a2732173a3729671a0515031862132a09840974086b996b884a782a798b6617582a38173a07380739753a37287a196715371705195418621762132a0984084a782a721a7617587a382a3a273817321738073507397539543a37287a175a154a1762132a0))).map Grid.toRows)
private def box27686_22_gram1870_run0 : Option (Grid 12) := box27686_22_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1870_run0_eq : (box27686_22_gram1869_left.bind (run row27686Orientation.signs 32 0x763232617631632132a063b996b8b39821a798b6a2732173a3729671a0515031862132a09840974086b996b884a782a798b6617582a38173a07380739753a37287a196715371705195418621762132a0984084a782a721a7617587a382a3a273817321738073507397539543a37287a175a154a1762132a0)) = box27686_22_gram1870_run0 := by decide +kernel

private def box27686_22_gram1870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1870_run0.bind (run row27686Orientation.signs 28 0x763232617631632132a063b996b8b39821a798b6a2732173a3729671a0515031862132a09840974086b996b884a782a798b6617582a38173))).map Grid.toRows)
private def box27686_22_gram1870_run32 : Option (Grid 12) := box27686_22_gram1870_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1870_run32_eq : (box27686_22_gram1870_run0.bind (run row27686Orientation.signs 28 0x763232617631632132a063b996b8b39821a798b6a2732173a3729671a0515031862132a09840974086b996b884a782a798b6617582a38173)) = box27686_22_gram1870_run32 := by decide +kernel

private theorem box27686_22_gram1870_run : box27686_22_gram1869_left.bind (run row27686Orientation.signs 60 0x763232617631632132a063b996b8b39821a798b6a2732173a3729671a0515031862132a09840974086b996b884a782a798b6617582a38173a07380739753a37287a196715371705195418621762132a0984084a782a721a7617587a382a3a273817321738073507397539543a37287a175a154a1762132a0) = box27686_22_gram1870_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x763232617631632132a063b996b8b39821a798b6a2732173a3729671a0515031862132a09840974086b996b884a782a798b6617582a38173a07380739753a37287a196715371705195418621762132a0984084a782a721a7617587a382a3a273817321738073507397539543a37287a175a154a1762132a0 box27686_22_gram1870_run0_eq (box27686_22_gram1870_run32_eq)

def box27686_22_gram1870 : Tree 12 := .close 60 0x763232617631632132a063b996b8b39821a798b6a2732173a3729671a0515031862132a09840974086b996b884a782a798b6617582a38173a07380739753a37287a196715371705195418621762132a0984084a782a721a7617587a382a3a273817321738073507397539543a37287a175a154a1762132a0
private theorem box27686_22_gram1870_checked : box27686_22_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1869_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1870_run (by decide +kernel)

private def box27686_22_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1869_right.bind (run row27686Orientation.signs 3 0x312032a7a371))).map Grid.toRows)
private def box27686_22_gram1871_run0 : Option (Grid 12) := box27686_22_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1871_run0_eq : (box27686_22_gram1869_right.bind (run row27686Orientation.signs 3 0x312032a7a371)) = box27686_22_gram1871_run0 := by decide +kernel

private theorem box27686_22_gram1871_run : box27686_22_gram1869_right.bind (run row27686Orientation.signs 3 0x312032a7a371) = box27686_22_gram1871_run0 :=
  box27686_22_gram1871_run0_eq

def box27686_22_gram1871 : Tree 12 := .close 3 0x312032a7a371
private theorem box27686_22_gram1871_checked : box27686_22_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1869_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1871_run (by decide +kernel)

def box27686_22_gram1869 : Tree 12 := .split 56 0xa27381732173a073a37287a132a0617587a3a27382738173a073a37287a1762132a021a7617587a3a273a073a37232a0a273a073a372762132a0974021a761a5a2732173a073a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031 1 10 (150992513048507) box27686_22_gram1870 box27686_22_gram1871
private theorem box27686_22_gram1869_checked : box27686_22_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1868_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1869_run box27686_22_gram1869_left_eq box27686_22_gram1869_right_eq box27686_22_gram1870_checked box27686_22_gram1871_checked

private def box27686_22_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1868_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031))).map Grid.toRows)
private def box27686_22_gram1872_run0 : Option (Grid 12) := box27686_22_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1872_run0_eq : (box27686_22_gram1868_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031)) = box27686_22_gram1872_run0 := by decide +kernel

private theorem box27686_22_gram1872_run : box27686_22_gram1868_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031) = box27686_22_gram1872_run0 :=
  box27686_22_gram1872_run0_eq

def box27686_22_gram1872 : Tree 12 := .close 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031
private theorem box27686_22_gram1872_checked : box27686_22_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1868_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1872_run (by decide +kernel)

def box27686_22_gram1868 : Tree 12 := .split 12 0x637232a0a27376a232a0a273a031327043a7a072a3717031 1 7 (-36904747009045) box27686_22_gram1869 box27686_22_gram1872
private theorem box27686_22_gram1868_checked : box27686_22_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1867_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1868_run box27686_22_gram1868_left_eq box27686_22_gram1868_right_eq box27686_22_gram1869_checked box27686_22_gram1872_checked

private def box27686_22_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1867_right.bind (run row27686Orientation.signs 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031))).map Grid.toRows)
private def box27686_22_gram1873_run0 : Option (Grid 12) := box27686_22_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1873_run0_eq : (box27686_22_gram1867_right.bind (run row27686Orientation.signs 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031)) = box27686_22_gram1873_run0 := by decide +kernel

private theorem box27686_22_gram1873_run : box27686_22_gram1867_right.bind (run row27686Orientation.signs 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031) = box27686_22_gram1873_run0 :=
  box27686_22_gram1873_run0_eq

def box27686_22_gram1873 : Tree 12 := .close 30 0x321032a721a7a273a372a3212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a3717031
private theorem box27686_22_gram1873_checked : box27686_22_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1867_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1873_run (by decide +kernel)

def box27686_22_gram1867 : Tree 12 := .split 2 0x75a1a471 3 7 (77677080496701) box27686_22_gram1868 box27686_22_gram1873
theorem box27686_22_gram1867_checked : box27686_22_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1837_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1867_run box27686_22_gram1867_left_eq box27686_22_gram1867_right_eq box27686_22_gram1868_checked box27686_22_gram1873_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1907_left.bind (run row27686Orientation.signs 12 0x732121303210213032102130321071302130327170417531))).map Grid.toRows)
private def box27686_28_gram1908_run0 : Option (Grid 12) := box27686_28_gram1908_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1908_run0_eq : (box27686_28_gram1907_left.bind (run row27686Orientation.signs 12 0x732121303210213032102130321071302130327170417531)) = box27686_28_gram1908_run0 := by decide +kernel

private theorem box27686_28_gram1908_run : box27686_28_gram1907_left.bind (run row27686Orientation.signs 12 0x732121303210213032102130321071302130327170417531) = box27686_28_gram1908_run0 :=
  box27686_28_gram1908_run0_eq

private def box27686_28_gram1908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1908_run0 0 0 1 10 (164053118406456) false).map Grid.toRows)
private def box27686_28_gram1908_left : Option (Grid 12) := box27686_28_gram1908_leftRows.map Grid.ofRows
private theorem box27686_28_gram1908_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1908_run0 0 0 1 10 (164053118406456) false = box27686_28_gram1908_left := by decide +kernel

private def box27686_28_gram1908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1908_run0 0 0 1 10 (164053118406456) true).map Grid.toRows)
private def box27686_28_gram1908_right : Option (Grid 12) := box27686_28_gram1908_rightRows.map Grid.ofRows
private theorem box27686_28_gram1908_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1908_run0 0 0 1 10 (164053118406456) true = box27686_28_gram1908_right := by decide +kernel

private theorem box27686_28_gram1909_run : box27686_28_gram1908_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1908_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1908_left

private def box27686_28_gram1909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1908_left 0 0 3 7 (61675185032520) false).map Grid.toRows)
private def box27686_28_gram1909_left : Option (Grid 12) := box27686_28_gram1909_leftRows.map Grid.ofRows
private theorem box27686_28_gram1909_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1908_left 0 0 3 7 (61675185032520) false = box27686_28_gram1909_left := by decide +kernel

private def box27686_28_gram1909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1908_left 0 0 3 7 (61675185032520) true).map Grid.toRows)
private def box27686_28_gram1909_right : Option (Grid 12) := box27686_28_gram1909_rightRows.map Grid.ofRows
private theorem box27686_28_gram1909_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1908_left 0 0 3 7 (61675185032520) true = box27686_28_gram1909_right := by decide +kernel

private def box27686_28_gram1910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1909_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram1910_run0 : Option (Grid 12) := box27686_28_gram1910_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1910_run0_eq : (box27686_28_gram1909_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram1910_run0 := by decide +kernel

private theorem box27686_28_gram1910_run : box27686_28_gram1909_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram1910_run0 :=
  box27686_28_gram1910_run0_eq

private def box27686_28_gram1910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1910_run0 0 0 1 7 (-147236402466005) false).map Grid.toRows)
private def box27686_28_gram1910_left : Option (Grid 12) := box27686_28_gram1910_leftRows.map Grid.ofRows
private theorem box27686_28_gram1910_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1910_run0 0 0 1 7 (-147236402466005) false = box27686_28_gram1910_left := by decide +kernel

private def box27686_28_gram1910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1910_run0 0 0 1 7 (-147236402466005) true).map Grid.toRows)
private def box27686_28_gram1910_right : Option (Grid 12) := box27686_28_gram1910_rightRows.map Grid.ofRows
private theorem box27686_28_gram1910_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1910_run0 0 0 1 7 (-147236402466005) true = box27686_28_gram1910_right := by decide +kernel

private def box27686_28_gram1911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1910_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram1911_run0 : Option (Grid 12) := box27686_28_gram1911_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1911_run0_eq : (box27686_28_gram1910_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram1911_run0 := by decide +kernel

private theorem box27686_28_gram1911_run : box27686_28_gram1910_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram1911_run0 :=
  box27686_28_gram1911_run0_eq

def box27686_28_gram1911 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram1911_checked : box27686_28_gram1911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1910_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1911_run (by decide +kernel)

private def box27686_28_gram1912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1910_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031))).map Grid.toRows)
private def box27686_28_gram1912_run0 : Option (Grid 12) := box27686_28_gram1912_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1912_run0_eq : (box27686_28_gram1910_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031)) = box27686_28_gram1912_run0 := by decide +kernel

private theorem box27686_28_gram1912_run : box27686_28_gram1910_right.bind (run row27686Orientation.signs 7 0x43515471a97475a1437197417031) = box27686_28_gram1912_run0 :=
  box27686_28_gram1912_run0_eq

private def box27686_28_gram1912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1912_run0 0 0 1 10 (141507325715165) false).map Grid.toRows)
private def box27686_28_gram1912_left : Option (Grid 12) := box27686_28_gram1912_leftRows.map Grid.ofRows
private theorem box27686_28_gram1912_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1912_run0 0 0 1 10 (141507325715165) false = box27686_28_gram1912_left := by decide +kernel

private def box27686_28_gram1912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1912_run0 0 0 1 10 (141507325715165) true).map Grid.toRows)
private def box27686_28_gram1912_right : Option (Grid 12) := box27686_28_gram1912_rightRows.map Grid.ofRows
private theorem box27686_28_gram1912_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1912_run0 0 0 1 10 (141507325715165) true = box27686_28_gram1912_right := by decide +kernel

private def box27686_28_gram1913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1912_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471))).map Grid.toRows)
private def box27686_28_gram1913_run0 : Option (Grid 12) := box27686_28_gram1913_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1913_run0_eq : (box27686_28_gram1912_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471)) = box27686_28_gram1913_run0 := by decide +kernel

private theorem box27686_28_gram1913_run : box27686_28_gram1912_left.bind (run row27686Orientation.signs 8 0x40314351a051a341507375a154a1a471) = box27686_28_gram1913_run0 :=
  box27686_28_gram1913_run0_eq

private def box27686_28_gram1913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1913_run0 0 0 3 7 (41315422797066) false).map Grid.toRows)
private def box27686_28_gram1913_left : Option (Grid 12) := box27686_28_gram1913_leftRows.map Grid.ofRows
private theorem box27686_28_gram1913_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1913_run0 0 0 3 7 (41315422797066) false = box27686_28_gram1913_left := by decide +kernel

private def box27686_28_gram1913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1913_run0 0 0 3 7 (41315422797066) true).map Grid.toRows)
private def box27686_28_gram1913_right : Option (Grid 12) := box27686_28_gram1913_rightRows.map Grid.ofRows
private theorem box27686_28_gram1913_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1913_run0 0 0 3 7 (41315422797066) true = box27686_28_gram1913_right := by decide +kernel

private def box27686_28_gram1914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1913_left.bind (run row27686Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box27686_28_gram1914_run0 : Option (Grid 12) := box27686_28_gram1914_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1914_run0_eq : (box27686_28_gram1913_left.bind (run row27686Orientation.signs 1 0x87a3)) = box27686_28_gram1914_run0 := by decide +kernel

private theorem box27686_28_gram1914_run : box27686_28_gram1913_left.bind (run row27686Orientation.signs 1 0x87a3) = box27686_28_gram1914_run0 :=
  box27686_28_gram1914_run0_eq

private def box27686_28_gram1914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1914_run0 0 0 1 7 (-132442163033479) false).map Grid.toRows)
private def box27686_28_gram1914_left : Option (Grid 12) := box27686_28_gram1914_leftRows.map Grid.ofRows
private theorem box27686_28_gram1914_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1914_run0 0 0 1 7 (-132442163033479) false = box27686_28_gram1914_left := by decide +kernel

private def box27686_28_gram1914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1914_run0 0 0 1 7 (-132442163033479) true).map Grid.toRows)
private def box27686_28_gram1914_right : Option (Grid 12) := box27686_28_gram1914_rightRows.map Grid.ofRows
private theorem box27686_28_gram1914_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1914_run0 0 0 1 7 (-132442163033479) true = box27686_28_gram1914_right := by decide +kernel

private def box27686_28_gram1915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1914_left.bind (run row27686Orientation.signs 32 0x40a940a550a4a094a98390735471a341543198a0a4909870a9409740a37587a375a380a3a983a0739073a341403198709740a375807375a1a4715371437175317031))).map Grid.toRows)
private def box27686_28_gram1915_run0 : Option (Grid 12) := box27686_28_gram1915_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1915_run0_eq : (box27686_28_gram1914_left.bind (run row27686Orientation.signs 32 0x40a940a550a4a094a98390735471a341543198a0a4909870a9409740a37587a375a380a3a983a0739073a341403198709740a375807375a1a4715371437175317031)) = box27686_28_gram1915_run0 := by decide +kernel

private def box27686_28_gram1915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1915_run0.bind (run row27686Orientation.signs 1 0x40a9))).map Grid.toRows)
private def box27686_28_gram1915_run32 : Option (Grid 12) := box27686_28_gram1915_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1915_run32_eq : (box27686_28_gram1915_run0.bind (run row27686Orientation.signs 1 0x40a9)) = box27686_28_gram1915_run32 := by decide +kernel

private theorem box27686_28_gram1915_run : box27686_28_gram1914_left.bind (run row27686Orientation.signs 33 0x40a940a550a4a094a98390735471a341543198a0a4909870a9409740a37587a375a380a3a983a0739073a341403198709740a375807375a1a4715371437175317031) = box27686_28_gram1915_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x40a940a550a4a094a98390735471a341543198a0a4909870a9409740a37587a375a380a3a983a0739073a341403198709740a375807375a1a4715371437175317031 box27686_28_gram1915_run0_eq (box27686_28_gram1915_run32_eq)

def box27686_28_gram1915 : Tree 12 := .close 33 0x40a940a550a4a094a98390735471a341543198a0a4909870a9409740a37587a375a380a3a983a0739073a341403198709740a375807375a1a4715371437175317031
private theorem box27686_28_gram1915_checked : box27686_28_gram1915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1914_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1915_run (by decide +kernel)

private def box27686_28_gram1916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1914_right.bind (run row27686Orientation.signs 24 0x84a7879384938073984084a787938493974098a3a9409073974087a380a3a0737051a3415041403175a1a47143717031))).map Grid.toRows)
private def box27686_28_gram1916_run0 : Option (Grid 12) := box27686_28_gram1916_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1916_run0_eq : (box27686_28_gram1914_right.bind (run row27686Orientation.signs 24 0x84a7879384938073984084a787938493974098a3a9409073974087a380a3a0737051a3415041403175a1a47143717031)) = box27686_28_gram1916_run0 := by decide +kernel

private theorem box27686_28_gram1916_run : box27686_28_gram1914_right.bind (run row27686Orientation.signs 24 0x84a7879384938073984084a787938493974098a3a9409073974087a380a3a0737051a3415041403175a1a47143717031) = box27686_28_gram1916_run0 :=
  box27686_28_gram1916_run0_eq

private def box27686_28_gram1916_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1916_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram1916_left : Option (Grid 12) := box27686_28_gram1916_leftRows.map Grid.ofRows
private theorem box27686_28_gram1916_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1916_run0 0 0 1 10 (130234429369519) false = box27686_28_gram1916_left := by decide +kernel

private def box27686_28_gram1916_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1916_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram1916_right : Option (Grid 12) := box27686_28_gram1916_rightRows.map Grid.ofRows
private theorem box27686_28_gram1916_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1916_run0 0 0 1 10 (130234429369519) true = box27686_28_gram1916_right := by decide +kernel

private def box27686_28_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1916_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3419840))).map Grid.toRows)
private def box27686_28_gram1917_run0 : Option (Grid 12) := box27686_28_gram1917_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1917_run0_eq : (box27686_28_gram1916_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3419840)) = box27686_28_gram1917_run0 := by decide +kernel

private theorem box27686_28_gram1917_run : box27686_28_gram1916_left.bind (run row27686Orientation.signs 5 0xa094a983a471a3419840) = box27686_28_gram1917_run0 :=
  box27686_28_gram1917_run0_eq

def box27686_28_gram1917 : Tree 12 := .close 5 0xa094a983a471a3419840
private theorem box27686_28_gram1917_checked : box27686_28_gram1917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1916_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1917_run (by decide +kernel)

private def box27686_28_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1916_right.bind (run row27686Orientation.signs 23 0xa983a341a490a94090a3a9839873a0734351a341a940984084a787a380a387938493a07354a1a471a051a3419840))).map Grid.toRows)
private def box27686_28_gram1918_run0 : Option (Grid 12) := box27686_28_gram1918_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1918_run0_eq : (box27686_28_gram1916_right.bind (run row27686Orientation.signs 23 0xa983a341a490a94090a3a9839873a0734351a341a940984084a787a380a387938493a07354a1a471a051a3419840)) = box27686_28_gram1918_run0 := by decide +kernel

private theorem box27686_28_gram1918_run : box27686_28_gram1916_right.bind (run row27686Orientation.signs 23 0xa983a341a490a94090a3a9839873a0734351a341a940984084a787a380a387938493a07354a1a471a051a3419840) = box27686_28_gram1918_run0 :=
  box27686_28_gram1918_run0_eq

def box27686_28_gram1918 : Tree 12 := .close 23 0xa983a341a490a94090a3a9839873a0734351a341a940984084a787a380a387938493a07354a1a471a051a3419840
private theorem box27686_28_gram1918_checked : box27686_28_gram1918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1916_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1918_run (by decide +kernel)

def box27686_28_gram1916 : Tree 12 := .split 24 0x84a7879384938073984084a787938493974098a3a9409073974087a380a3a0737051a3415041403175a1a47143717031 1 10 (130234429369519) box27686_28_gram1917 box27686_28_gram1918
private theorem box27686_28_gram1916_checked : box27686_28_gram1916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1914_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1916_run box27686_28_gram1916_left_eq box27686_28_gram1916_right_eq box27686_28_gram1917_checked box27686_28_gram1918_checked

def box27686_28_gram1914 : Tree 12 := .split 1 0x87a3 1 7 (-132442163033479) box27686_28_gram1915 box27686_28_gram1916
private theorem box27686_28_gram1914_checked : box27686_28_gram1914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1913_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1914_run box27686_28_gram1914_left_eq box27686_28_gram1914_right_eq box27686_28_gram1915_checked box27686_28_gram1916_checked

private def box27686_28_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1913_right.bind (run row27686Orientation.signs 32 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a47154714351532121303210a37587a375a3713252a15471532121303210a375a27352a1a34153212130321021303210a375a2735273917321734371327175317031))).map Grid.toRows)
private def box27686_28_gram1919_run0 : Option (Grid 12) := box27686_28_gram1919_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1919_run0_eq : (box27686_28_gram1913_right.bind (run row27686Orientation.signs 32 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a47154714351532121303210a37587a375a3713252a15471532121303210a375a27352a1a34153212130321021303210a375a2735273917321734371327175317031)) = box27686_28_gram1919_run0 := by decide +kernel

private def box27686_28_gram1919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1919_run0.bind (run row27686Orientation.signs 32 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a471))).map Grid.toRows)
private def box27686_28_gram1919_run32 : Option (Grid 12) := box27686_28_gram1919_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1919_run32_eq : (box27686_28_gram1919_run0.bind (run row27686Orientation.signs 32 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a471)) = box27686_28_gram1919_run32 := by decide +kernel

private def box27686_28_gram1919_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1919_run32.bind (run row27686Orientation.signs 12 0x98a09870a940a37587a375a3a983a07380735471a3419870))).map Grid.toRows)
private def box27686_28_gram1919_run64 : Option (Grid 12) := box27686_28_gram1919_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1919_run64_eq : (box27686_28_gram1919_run32.bind (run row27686Orientation.signs 12 0x98a09870a940a37587a375a3a983a07380735471a3419870)) = box27686_28_gram1919_run64 := by decide +kernel

private theorem box27686_28_gram1919_run : box27686_28_gram1913_right.bind (run row27686Orientation.signs 76 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a47154714351532121303210a37587a375a3713252a15471532121303210a375a27352a1a34153212130321021303210a375a2735273917321734371327175317031) = box27686_28_gram1919_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a47154714351532121303210a37587a375a3713252a15471532121303210a375a27352a1a34153212130321021303210a375a2735273917321734371327175317031 box27686_28_gram1919_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a471 box27686_28_gram1919_run32_eq (box27686_28_gram1919_run64_eq))

private def box27686_28_gram1919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1919_run64 0 0 1 7 (-131623982297217) false).map Grid.toRows)
private def box27686_28_gram1919_left : Option (Grid 12) := box27686_28_gram1919_leftRows.map Grid.ofRows
private theorem box27686_28_gram1919_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1919_run64 0 0 1 7 (-131623982297217) false = box27686_28_gram1919_left := by decide +kernel

private def box27686_28_gram1919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1919_run64 0 0 1 7 (-131623982297217) true).map Grid.toRows)
private def box27686_28_gram1919_right : Option (Grid 12) := box27686_28_gram1919_rightRows.map Grid.ofRows
private theorem box27686_28_gram1919_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1919_run64 0 0 1 7 (-131623982297217) true = box27686_28_gram1919_right := by decide +kernel

private def box27686_28_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1919_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_28_gram1920_run0 : Option (Grid 12) := box27686_28_gram1920_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1920_run0_eq : (box27686_28_gram1919_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_28_gram1920_run0 := by decide +kernel

private theorem box27686_28_gram1920_run : box27686_28_gram1919_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_28_gram1920_run0 :=
  box27686_28_gram1920_run0_eq

def box27686_28_gram1920 : Tree 12 := .close 2 0xa7517531
private theorem box27686_28_gram1920_checked : box27686_28_gram1920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1919_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1920_run (by decide +kernel)

private def box27686_28_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1919_right.bind (run row27686Orientation.signs 17 0x91a4917497a3a983a471a341a490a375a175a983a07375a1a4715371435170314031))).map Grid.toRows)
private def box27686_28_gram1921_run0 : Option (Grid 12) := box27686_28_gram1921_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1921_run0_eq : (box27686_28_gram1919_right.bind (run row27686Orientation.signs 17 0x91a4917497a3a983a471a341a490a375a175a983a07375a1a4715371435170314031)) = box27686_28_gram1921_run0 := by decide +kernel

private theorem box27686_28_gram1921_run : box27686_28_gram1919_right.bind (run row27686Orientation.signs 17 0x91a4917497a3a983a471a341a490a375a175a983a07375a1a4715371435170314031) = box27686_28_gram1921_run0 :=
  box27686_28_gram1921_run0_eq

def box27686_28_gram1921 : Tree 12 := .close 17 0x91a4917497a3a983a471a341a490a375a175a983a07375a1a4715371435170314031
private theorem box27686_28_gram1921_checked : box27686_28_gram1921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1919_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1921_run (by decide +kernel)

def box27686_28_gram1919 : Tree 12 := .split 76 0x98a09870a940a37587a375a3a983a07380735471a34198709740a37587a375a34351a341a37575a354714351a34140315321a37575a352a154714351a3417031a37575a3a2738073a47154714351a34175a371327032a47154714351532121303210a37587a375a3713252a15471532121303210a375a27352a1a34153212130321021303210a375a2735273917321734371327175317031 1 7 (-131623982297217) box27686_28_gram1920 box27686_28_gram1921
private theorem box27686_28_gram1919_checked : box27686_28_gram1919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1913_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1919_run box27686_28_gram1919_left_eq box27686_28_gram1919_right_eq box27686_28_gram1920_checked box27686_28_gram1921_checked

def box27686_28_gram1913 : Tree 12 := .split 8 0x40314351a051a341507375a154a1a471 3 7 (41315422797066) box27686_28_gram1914 box27686_28_gram1919
private theorem box27686_28_gram1913_checked : box27686_28_gram1913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1912_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1913_run box27686_28_gram1913_left_eq box27686_28_gram1913_right_eq box27686_28_gram1914_checked box27686_28_gram1919_checked

private def box27686_28_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1912_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_28_gram1922_run0 : Option (Grid 12) := box27686_28_gram1922_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1922_run0_eq : (box27686_28_gram1912_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_28_gram1922_run0 := by decide +kernel

private theorem box27686_28_gram1922_run : box27686_28_gram1912_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_28_gram1922_run0 :=
  box27686_28_gram1922_run0_eq

private def box27686_28_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1922_run0 0 0 3 7 (39223837253325) false).map Grid.toRows)
private def box27686_28_gram1922_left : Option (Grid 12) := box27686_28_gram1922_leftRows.map Grid.ofRows
private theorem box27686_28_gram1922_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1922_run0 0 0 3 7 (39223837253325) false = box27686_28_gram1922_left := by decide +kernel

private def box27686_28_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1922_run0 0 0 3 7 (39223837253325) true).map Grid.toRows)
private def box27686_28_gram1922_right : Option (Grid 12) := box27686_28_gram1922_rightRows.map Grid.ofRows
private theorem box27686_28_gram1922_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1922_run0 0 0 3 7 (39223837253325) true = box27686_28_gram1922_right := by decide +kernel

private theorem box27686_28_gram1923_run : box27686_28_gram1922_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1922_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1922_left

private def box27686_28_gram1923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1922_left 0 0 1 7 (-132442163033479) false).map Grid.toRows)
private def box27686_28_gram1923_left : Option (Grid 12) := box27686_28_gram1923_leftRows.map Grid.ofRows
private theorem box27686_28_gram1923_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1922_left 0 0 1 7 (-132442163033479) false = box27686_28_gram1923_left := by decide +kernel

private def box27686_28_gram1923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1922_left 0 0 1 7 (-132442163033479) true).map Grid.toRows)
private def box27686_28_gram1923_right : Option (Grid 12) := box27686_28_gram1923_rightRows.map Grid.ofRows
private theorem box27686_28_gram1923_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1922_left 0 0 1 7 (-132442163033479) true = box27686_28_gram1923_right := by decide +kernel

private def box27686_28_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1923_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_28_gram1924_run0 : Option (Grid 12) := box27686_28_gram1924_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1924_run0_eq : (box27686_28_gram1923_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_28_gram1924_run0 := by decide +kernel

private theorem box27686_28_gram1924_run : box27686_28_gram1923_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_28_gram1924_run0 :=
  box27686_28_gram1924_run0_eq

def box27686_28_gram1924 : Tree 12 := .close 2 0x71a57531
private theorem box27686_28_gram1924_checked : box27686_28_gram1924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1923_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1924_run (by decide +kernel)

private def box27686_28_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1923_right.bind (run row27686Orientation.signs 15 0x984084a78793849390738073974098a387a3a3414031a940a47143717031))).map Grid.toRows)
private def box27686_28_gram1925_run0 : Option (Grid 12) := box27686_28_gram1925_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1925_run0_eq : (box27686_28_gram1923_right.bind (run row27686Orientation.signs 15 0x984084a78793849390738073974098a387a3a3414031a940a47143717031)) = box27686_28_gram1925_run0 := by decide +kernel

private theorem box27686_28_gram1925_run : box27686_28_gram1923_right.bind (run row27686Orientation.signs 15 0x984084a78793849390738073974098a387a3a3414031a940a47143717031) = box27686_28_gram1925_run0 :=
  box27686_28_gram1925_run0_eq

private def box27686_28_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1925_run0 0 0 1 10 (152780222060810) false).map Grid.toRows)
private def box27686_28_gram1925_left : Option (Grid 12) := box27686_28_gram1925_leftRows.map Grid.ofRows
private theorem box27686_28_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1925_run0 0 0 1 10 (152780222060810) false = box27686_28_gram1925_left := by decide +kernel

private def box27686_28_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1925_run0 0 0 1 10 (152780222060810) true).map Grid.toRows)
private def box27686_28_gram1925_right : Option (Grid 12) := box27686_28_gram1925_rightRows.map Grid.ofRows
private theorem box27686_28_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1925_run0 0 0 1 10 (152780222060810) true = box27686_28_gram1925_right := by decide +kernel

private def box27686_28_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1925_left.bind (run row27686Orientation.signs 14 0x8793974087a375a370a39073a34140319740435170a354a1a471a051))).map Grid.toRows)
private def box27686_28_gram1926_run0 : Option (Grid 12) := box27686_28_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1926_run0_eq : (box27686_28_gram1925_left.bind (run row27686Orientation.signs 14 0x8793974087a375a370a39073a34140319740435170a354a1a471a051)) = box27686_28_gram1926_run0 := by decide +kernel

private theorem box27686_28_gram1926_run : box27686_28_gram1925_left.bind (run row27686Orientation.signs 14 0x8793974087a375a370a39073a34140319740435170a354a1a471a051) = box27686_28_gram1926_run0 :=
  box27686_28_gram1926_run0_eq

private def box27686_28_gram1926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1926_run0 0 0 3 7 (30089748907468) false).map Grid.toRows)
private def box27686_28_gram1926_left : Option (Grid 12) := box27686_28_gram1926_leftRows.map Grid.ofRows
private theorem box27686_28_gram1926_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1926_run0 0 0 3 7 (30089748907468) false = box27686_28_gram1926_left := by decide +kernel

private def box27686_28_gram1926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1926_run0 0 0 3 7 (30089748907468) true).map Grid.toRows)
private def box27686_28_gram1926_right : Option (Grid 12) := box27686_28_gram1926_rightRows.map Grid.ofRows
private theorem box27686_28_gram1926_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1926_run0 0 0 3 7 (30089748907468) true = box27686_28_gram1926_right := by decide +kernel

private def box27686_28_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1926_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732537132a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a27352735371a34132a0a490a9409740b3a9b7a887a3ba83b783a273a07332a0a940b3a9b3988793a9839873a2739073a3414031a940974087a3a073907343717031))).map Grid.toRows)
private def box27686_28_gram1927_run0 : Option (Grid 12) := box27686_28_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1927_run0_eq : (box27686_28_gram1926_left.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b732537132a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a27352735371a34132a0a490a9409740b3a9b7a887a3ba83b783a273a07332a0a940b3a9b3988793a9839873a2739073a3414031a940974087a3a073907343717031)) = box27686_28_gram1927_run0 := by decide +kernel

private def box27686_28_gram1927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1927_run0.bind (run row27686Orientation.signs 20 0xb265b573b2735273b753b732537132a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a273))).map Grid.toRows)
private def box27686_28_gram1927_run32 : Option (Grid 12) := box27686_28_gram1927_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1927_run32_eq : (box27686_28_gram1927_run0.bind (run row27686Orientation.signs 20 0xb265b573b2735273b753b732537132a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a273)) = box27686_28_gram1927_run32 := by decide +kernel

private theorem box27686_28_gram1927_run : box27686_28_gram1926_left.bind (run row27686Orientation.signs 52 0xb265b573b2735273b753b732537132a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a27352735371a34132a0a490a9409740b3a9b7a887a3ba83b783a273a07332a0a940b3a9b3988793a9839873a2739073a3414031a940974087a3a073907343717031) = box27686_28_gram1927_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb265b573b2735273b753b732537132a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a27352735371a34132a0a490a9409740b3a9b7a887a3ba83b783a273a07332a0a940b3a9b3988793a9839873a2739073a3414031a940974087a3a073907343717031 box27686_28_gram1927_run0_eq (box27686_28_gram1927_run32_eq)

def box27686_28_gram1927 : Tree 12 := .close 52 0xb265b573b2735273b753b732537132a0b3a9a9b852b6b375b26575a3b2a3b783ba739873b573a27352735371a34132a0a490a9409740b3a9b7a887a3ba83b783a273a07332a0a940b3a9b3988793a9839873a2739073a3414031a940974087a3a073907343717031
private theorem box27686_28_gram1927_checked : box27686_28_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1926_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1927_run (by decide +kernel)

private def box27686_28_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1926_right.bind (run row27686Orientation.signs 13 0xa573a341753173a871a5a375437575a387939873547153717531))).map Grid.toRows)
private def box27686_28_gram1928_run0 : Option (Grid 12) := box27686_28_gram1928_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1928_run0_eq : (box27686_28_gram1926_right.bind (run row27686Orientation.signs 13 0xa573a341753173a871a5a375437575a387939873547153717531)) = box27686_28_gram1928_run0 := by decide +kernel

private theorem box27686_28_gram1928_run : box27686_28_gram1926_right.bind (run row27686Orientation.signs 13 0xa573a341753173a871a5a375437575a387939873547153717531) = box27686_28_gram1928_run0 :=
  box27686_28_gram1928_run0_eq

def box27686_28_gram1928 : Tree 12 := .close 13 0xa573a341753173a871a5a375437575a387939873547153717531
private theorem box27686_28_gram1928_checked : box27686_28_gram1928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1926_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1928_run (by decide +kernel)

def box27686_28_gram1926 : Tree 12 := .split 14 0x8793974087a375a370a39073a34140319740435170a354a1a471a051 3 7 (30089748907468) box27686_28_gram1927 box27686_28_gram1928
private theorem box27686_28_gram1926_checked : box27686_28_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1925_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1926_run box27686_28_gram1926_left_eq box27686_28_gram1926_right_eq box27686_28_gram1927_checked box27686_28_gram1928_checked

private def box27686_28_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1925_right.bind (run row27686Orientation.signs 32 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a0739073547153717351543170314031602132a097402130437587a375a370a38793a273a0739073547153717351a341403132a09740437575a370a3a273a07354a1a471a051a341))).map Grid.toRows)
private def box27686_28_gram1929_run0 : Option (Grid 12) := box27686_28_gram1929_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1929_run0_eq : (box27686_28_gram1925_right.bind (run row27686Orientation.signs 32 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a0739073547153717351543170314031602132a097402130437587a375a370a38793a273a0739073547153717351a341403132a09740437575a370a3a273a07354a1a471a051a341)) = box27686_28_gram1929_run0 := by decide +kernel

private def box27686_28_gram1929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1929_run0.bind (run row27686Orientation.signs 32 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a073907354715371))).map Grid.toRows)
private def box27686_28_gram1929_run32 : Option (Grid 12) := box27686_28_gram1929_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1929_run32_eq : (box27686_28_gram1929_run0.bind (run row27686Orientation.signs 32 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a073907354715371)) = box27686_28_gram1929_run32 := by decide +kernel

private def box27686_28_gram1929_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1929_run32.bind (run row27686Orientation.signs 32 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b783))).map Grid.toRows)
private def box27686_28_gram1929_run64 : Option (Grid 12) := box27686_28_gram1929_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1929_run64_eq : (box27686_28_gram1929_run32.bind (run row27686Orientation.signs 32 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b783)) = box27686_28_gram1929_run64 := by decide +kernel

private def box27686_28_gram1929_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1929_run64.bind (run row27686Orientation.signs 2 0x98b69673))).map Grid.toRows)
private def box27686_28_gram1929_run96 : Option (Grid 12) := box27686_28_gram1929_run96Rows.map Grid.ofRows
private theorem box27686_28_gram1929_run96_eq : (box27686_28_gram1929_run64.bind (run row27686Orientation.signs 2 0x98b69673)) = box27686_28_gram1929_run96 := by decide +kernel

private theorem box27686_28_gram1929_run : box27686_28_gram1925_right.bind (run row27686Orientation.signs 98 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a0739073547153717351543170314031602132a097402130437587a375a370a38793a273a0739073547153717351a341403132a09740437575a370a3a273a07354a1a471a051a341) = box27686_28_gram1929_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a0739073547153717351543170314031602132a097402130437587a375a370a38793a273a0739073547153717351a341403132a09740437575a370a3a273a07354a1a471a051a341 box27686_28_gram1929_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a073907354715371 box27686_28_gram1929_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b783 box27686_28_gram1929_run64_eq (box27686_28_gram1929_run96_eq)))

def box27686_28_gram1929 : Tree 12 := .close 98 0x98b69673765376328621632186b963a9a9b896b861a5ba6598739673b573827376536352a6218621632132a0a9409740213086b9b7a8b39861a5a67587a38193ba83b78398739673a273827352739173a0739073a653765363525371735170314031632132a0974021306320b398437587a375a387939873a2735273a0739073547153717351543170314031602132a097402130437587a375a370a38793a273a0739073547153717351a341403132a09740437575a370a3a273a07354a1a471a051a341
private theorem box27686_28_gram1929_checked : box27686_28_gram1929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1925_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1929_run (by decide +kernel)

def box27686_28_gram1925 : Tree 12 := .split 15 0x984084a78793849390738073974098a387a3a3414031a940a47143717031 1 10 (152780222060810) box27686_28_gram1926 box27686_28_gram1929
private theorem box27686_28_gram1925_checked : box27686_28_gram1925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1923_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1925_run box27686_28_gram1925_left_eq box27686_28_gram1925_right_eq box27686_28_gram1926_checked box27686_28_gram1929_checked

def box27686_28_gram1923 : Tree 12 := .split 0 0x0 1 7 (-132442163033479) box27686_28_gram1924 box27686_28_gram1925
private theorem box27686_28_gram1923_checked : box27686_28_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1922_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1923_run box27686_28_gram1923_left_eq box27686_28_gram1923_right_eq box27686_28_gram1924_checked box27686_28_gram1925_checked

private def box27686_28_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1922_right.bind (run row27686Orientation.signs 7 0x70317321213071a570a332717531))).map Grid.toRows)
private def box27686_28_gram1930_run0 : Option (Grid 12) := box27686_28_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1930_run0_eq : (box27686_28_gram1922_right.bind (run row27686Orientation.signs 7 0x70317321213071a570a332717531)) = box27686_28_gram1930_run0 := by decide +kernel

private theorem box27686_28_gram1930_run : box27686_28_gram1922_right.bind (run row27686Orientation.signs 7 0x70317321213071a570a332717531) = box27686_28_gram1930_run0 :=
  box27686_28_gram1930_run0_eq

def box27686_28_gram1930 : Tree 12 := .close 7 0x70317321213071a570a332717531
private theorem box27686_28_gram1930_checked : box27686_28_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1922_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1930_run (by decide +kernel)

def box27686_28_gram1922 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (39223837253325) box27686_28_gram1923 box27686_28_gram1930
private theorem box27686_28_gram1922_checked : box27686_28_gram1922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1912_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1922_run box27686_28_gram1922_left_eq box27686_28_gram1922_right_eq box27686_28_gram1923_checked box27686_28_gram1930_checked

def box27686_28_gram1912 : Tree 12 := .split 7 0x43515471a97475a1437197417031 1 10 (141507325715165) box27686_28_gram1913 box27686_28_gram1922
private theorem box27686_28_gram1912_checked : box27686_28_gram1912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1910_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1912_run box27686_28_gram1912_left_eq box27686_28_gram1912_right_eq box27686_28_gram1913_checked box27686_28_gram1922_checked

def box27686_28_gram1910 : Tree 12 := .split 1 0x9173 1 7 (-147236402466005) box27686_28_gram1911 box27686_28_gram1912
private theorem box27686_28_gram1910_checked : box27686_28_gram1910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1909_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1910_run box27686_28_gram1910_left_eq box27686_28_gram1910_right_eq box27686_28_gram1911_checked box27686_28_gram1912_checked

private def box27686_28_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1909_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130))).map Grid.toRows)
private def box27686_28_gram1931_run0 : Option (Grid 12) := box27686_28_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1931_run0_eq : (box27686_28_gram1909_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130)) = box27686_28_gram1931_run0 := by decide +kernel

private theorem box27686_28_gram1931_run : box27686_28_gram1909_right.bind (run row27686Orientation.signs 6 0xa175713275a1327175317130) = box27686_28_gram1931_run0 :=
  box27686_28_gram1931_run0_eq

def box27686_28_gram1931 : Tree 12 := .close 6 0xa175713275a1327175317130
private theorem box27686_28_gram1931_checked : box27686_28_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1909_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1931_run (by decide +kernel)

def box27686_28_gram1909 : Tree 12 := .split 0 0x0 3 7 (61675185032520) box27686_28_gram1910 box27686_28_gram1931
private theorem box27686_28_gram1909_checked : box27686_28_gram1909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1908_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1909_run box27686_28_gram1909_left_eq box27686_28_gram1909_right_eq box27686_28_gram1910_checked box27686_28_gram1931_checked

private def box27686_28_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1908_right.bind (run row27686Orientation.signs 32 0x753171a5a17575a371535371a351753171a5a17575a37153a3815371753171a5a17575a381a37153a3815371735175a381a37153a381735175a381a375a1a351))).map Grid.toRows)
private def box27686_28_gram1932_run0 : Option (Grid 12) := box27686_28_gram1932_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1932_run0_eq : (box27686_28_gram1908_right.bind (run row27686Orientation.signs 32 0x753171a5a17575a371535371a351753171a5a17575a37153a3815371753171a5a17575a381a37153a3815371735175a381a37153a381735175a381a375a1a351)) = box27686_28_gram1932_run0 := by decide +kernel

private theorem box27686_28_gram1932_run : box27686_28_gram1908_right.bind (run row27686Orientation.signs 32 0x753171a5a17575a371535371a351753171a5a17575a37153a3815371753171a5a17575a381a37153a3815371735175a381a37153a381735175a381a375a1a351) = box27686_28_gram1932_run0 :=
  box27686_28_gram1932_run0_eq

def box27686_28_gram1932 : Tree 12 := .close 32 0x753171a5a17575a371535371a351753171a5a17575a37153a3815371753171a5a17575a381a37153a3815371735175a381a37153a381735175a381a375a1a351
private theorem box27686_28_gram1932_checked : box27686_28_gram1932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1908_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1932_run (by decide +kernel)

def box27686_28_gram1908 : Tree 12 := .split 12 0x732121303210213032102130321071302130327170417531 1 10 (164053118406456) box27686_28_gram1909 box27686_28_gram1932
theorem box27686_28_gram1908_checked : box27686_28_gram1908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1907_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1908_run box27686_28_gram1908_left_eq box27686_28_gram1908_right_eq box27686_28_gram1909_checked box27686_28_gram1932_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

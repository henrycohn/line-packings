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
private theorem box27686_28_gram1838_run : box27686_28_gram1837_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1837_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1837_left

private def box27686_28_gram1838_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1837_left 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1838_left : Option (Grid 12) := box27686_28_gram1838_leftRows.map Grid.ofRows
private theorem box27686_28_gram1838_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1837_left 0 0 1 7 (-39887057426491) false = box27686_28_gram1838_left := by decide +kernel

private def box27686_28_gram1838_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1837_left 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1838_right : Option (Grid 12) := box27686_28_gram1838_rightRows.map Grid.ofRows
private theorem box27686_28_gram1838_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1837_left 0 0 1 7 (-39887057426491) true = box27686_28_gram1838_right := by decide +kernel

private def box27686_28_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1838_left.bind (run row27686Orientation.signs 3 0x84a775a1a471))).map Grid.toRows)
private def box27686_28_gram1839_run0 : Option (Grid 12) := box27686_28_gram1839_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1839_run0_eq : (box27686_28_gram1838_left.bind (run row27686Orientation.signs 3 0x84a775a1a471)) = box27686_28_gram1839_run0 := by decide +kernel

private theorem box27686_28_gram1839_run : box27686_28_gram1838_left.bind (run row27686Orientation.signs 3 0x84a775a1a471) = box27686_28_gram1839_run0 :=
  box27686_28_gram1839_run0_eq

private def box27686_28_gram1839_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1839_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram1839_left : Option (Grid 12) := box27686_28_gram1839_leftRows.map Grid.ofRows
private theorem box27686_28_gram1839_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1839_run0 0 0 3 7 (97407459372753) false = box27686_28_gram1839_left := by decide +kernel

private def box27686_28_gram1839_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1839_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram1839_right : Option (Grid 12) := box27686_28_gram1839_rightRows.map Grid.ofRows
private theorem box27686_28_gram1839_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1839_run0 0 0 3 7 (97407459372753) true = box27686_28_gram1839_right := by decide +kernel

private def box27686_28_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1839_left.bind (run row27686Orientation.signs 15 0x63727653637276536372217380734031327043a787a3a072a37153717031))).map Grid.toRows)
private def box27686_28_gram1840_run0 : Option (Grid 12) := box27686_28_gram1840_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1840_run0_eq : (box27686_28_gram1839_left.bind (run row27686Orientation.signs 15 0x63727653637276536372217380734031327043a787a3a072a37153717031)) = box27686_28_gram1840_run0 := by decide +kernel

private theorem box27686_28_gram1840_run : box27686_28_gram1839_left.bind (run row27686Orientation.signs 15 0x63727653637276536372217380734031327043a787a3a072a37153717031) = box27686_28_gram1840_run0 :=
  box27686_28_gram1840_run0_eq

private def box27686_28_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1840_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1840_left : Option (Grid 12) := box27686_28_gram1840_leftRows.map Grid.ofRows
private theorem box27686_28_gram1840_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1840_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1840_left := by decide +kernel

private def box27686_28_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1840_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1840_right : Option (Grid 12) := box27686_28_gram1840_rightRows.map Grid.ofRows
private theorem box27686_28_gram1840_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1840_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1840_right := by decide +kernel

private def box27686_28_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1840_left.bind (run row27686Orientation.signs 14 0x984061a5a6537653635284a0527363725371a073765375a1a471a371))).map Grid.toRows)
private def box27686_28_gram1841_run0 : Option (Grid 12) := box27686_28_gram1841_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1841_run0_eq : (box27686_28_gram1840_left.bind (run row27686Orientation.signs 14 0x984061a5a6537653635284a0527363725371a073765375a1a471a371)) = box27686_28_gram1841_run0 := by decide +kernel

private theorem box27686_28_gram1841_run : box27686_28_gram1840_left.bind (run row27686Orientation.signs 14 0x984061a5a6537653635284a0527363725371a073765375a1a471a371) = box27686_28_gram1841_run0 :=
  box27686_28_gram1841_run0_eq

private def box27686_28_gram1841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1841_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram1841_left : Option (Grid 12) := box27686_28_gram1841_leftRows.map Grid.ofRows
private theorem box27686_28_gram1841_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1841_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram1841_left := by decide +kernel

private def box27686_28_gram1841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1841_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram1841_right : Option (Grid 12) := box27686_28_gram1841_rightRows.map Grid.ofRows
private theorem box27686_28_gram1841_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1841_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram1841_right := by decide +kernel

private def box27686_28_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1841_left.bind (run row27686Orientation.signs 29 0x98b69675867597838573984387a185a15371954185419731762161a5a675617584a38193817321739143763287a175a1a4715471a37163714371))).map Grid.toRows)
private def box27686_28_gram1842_run0 : Option (Grid 12) := box27686_28_gram1842_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1842_run0_eq : (box27686_28_gram1841_left.bind (run row27686Orientation.signs 29 0x98b69675867597838573984387a185a15371954185419731762161a5a675617584a38193817321739143763287a175a1a4715471a37163714371)) = box27686_28_gram1842_run0 := by decide +kernel

private theorem box27686_28_gram1842_run : box27686_28_gram1841_left.bind (run row27686Orientation.signs 29 0x98b69675867597838573984387a185a15371954185419731762161a5a675617584a38193817321739143763287a175a1a4715471a37163714371) = box27686_28_gram1842_run0 :=
  box27686_28_gram1842_run0_eq

def box27686_28_gram1842 : Tree 12 := .close 29 0x98b69675867597838573984387a185a15371954185419731762161a5a675617584a38193817321739143763287a175a1a4715471a37163714371
private theorem box27686_28_gram1842_checked : box27686_28_gram1842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1841_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1842_run (by decide +kernel)

private def box27686_28_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1841_right.bind (run row27686Orientation.signs 31 0x98b69675978397539843867153719541762184a096b843a7617587a381938673a073807398439143635287a175a154a1a471a37163715371437170317621))).map Grid.toRows)
private def box27686_28_gram1843_run0 : Option (Grid 12) := box27686_28_gram1843_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1843_run0_eq : (box27686_28_gram1841_right.bind (run row27686Orientation.signs 31 0x98b69675978397539843867153719541762184a096b843a7617587a381938673a073807398439143635287a175a154a1a471a37163715371437170317621)) = box27686_28_gram1843_run0 := by decide +kernel

private theorem box27686_28_gram1843_run : box27686_28_gram1841_right.bind (run row27686Orientation.signs 31 0x98b69675978397539843867153719541762184a096b843a7617587a381938673a073807398439143635287a175a154a1a471a37163715371437170317621) = box27686_28_gram1843_run0 :=
  box27686_28_gram1843_run0_eq

def box27686_28_gram1843 : Tree 12 := .close 31 0x98b69675978397539843867153719541762184a096b843a7617587a381938673a073807398439143635287a175a154a1a471a37163715371437170317621
private theorem box27686_28_gram1843_checked : box27686_28_gram1843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1841_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1843_run (by decide +kernel)

def box27686_28_gram1841 : Tree 12 := .split 14 0x984061a5a6537653635284a0527363725371a073765375a1a471a371 1 7 (-45441405010381) box27686_28_gram1842 box27686_28_gram1843
private theorem box27686_28_gram1841_checked : box27686_28_gram1841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1840_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1841_run box27686_28_gram1841_left_eq box27686_28_gram1841_right_eq box27686_28_gram1842_checked box27686_28_gram1843_checked

private def box27686_28_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1840_right.bind (run row27686Orientation.signs 21 0x61a59783a65376536352a9409840527363725371954184a021a087a3a273a073765375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1844_run0 : Option (Grid 12) := box27686_28_gram1844_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1844_run0_eq : (box27686_28_gram1840_right.bind (run row27686Orientation.signs 21 0x61a59783a65376536352a9409840527363725371954184a021a087a3a273a073765375a154a1a471a371)) = box27686_28_gram1844_run0 := by decide +kernel

private theorem box27686_28_gram1844_run : box27686_28_gram1840_right.bind (run row27686Orientation.signs 21 0x61a59783a65376536352a9409840527363725371954184a021a087a3a273a073765375a154a1a471a371) = box27686_28_gram1844_run0 :=
  box27686_28_gram1844_run0_eq

private def box27686_28_gram1844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1844_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram1844_left : Option (Grid 12) := box27686_28_gram1844_leftRows.map Grid.ofRows
private theorem box27686_28_gram1844_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1844_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram1844_left := by decide +kernel

private def box27686_28_gram1844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1844_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram1844_right : Option (Grid 12) := box27686_28_gram1844_rightRows.map Grid.ofRows
private theorem box27686_28_gram1844_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1844_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram1844_right := by decide +kernel

private def box27686_28_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1844_left.bind (run row27686Orientation.signs 31 0x98b696a586a5a67585739843a671762184a021a0a94096b843a7617598a387a3a9838673a273a07395436352763275a15471a37163715371437132717031))).map Grid.toRows)
private def box27686_28_gram1845_run0 : Option (Grid 12) := box27686_28_gram1845_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1845_run0_eq : (box27686_28_gram1844_left.bind (run row27686Orientation.signs 31 0x98b696a586a5a67585739843a671762184a021a0a94096b843a7617598a387a3a9838673a273a07395436352763275a15471a37163715371437132717031)) = box27686_28_gram1845_run0 := by decide +kernel

private theorem box27686_28_gram1845_run : box27686_28_gram1844_left.bind (run row27686Orientation.signs 31 0x98b696a586a5a67585739843a671762184a021a0a94096b843a7617598a387a3a9838673a273a07395436352763275a15471a37163715371437132717031) = box27686_28_gram1845_run0 :=
  box27686_28_gram1845_run0_eq

def box27686_28_gram1845 : Tree 12 := .close 31 0x98b696a586a5a67585739843a671762184a021a0a94096b843a7617598a387a3a9838673a273a07395436352763275a15471a37163715371437132717031
private theorem box27686_28_gram1845_checked : box27686_28_gram1845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1844_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1845_run (by decide +kernel)

private def box27686_28_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1844_right.bind (run row27686Orientation.signs 26 0x70627681608186b996b896758675617598a387a3819386738573807397539543914375a154a1a471a37163715371437170317621))).map Grid.toRows)
private def box27686_28_gram1846_run0 : Option (Grid 12) := box27686_28_gram1846_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1846_run0_eq : (box27686_28_gram1844_right.bind (run row27686Orientation.signs 26 0x70627681608186b996b896758675617598a387a3819386738573807397539543914375a154a1a471a37163715371437170317621)) = box27686_28_gram1846_run0 := by decide +kernel

private theorem box27686_28_gram1846_run : box27686_28_gram1844_right.bind (run row27686Orientation.signs 26 0x70627681608186b996b896758675617598a387a3819386738573807397539543914375a154a1a471a37163715371437170317621) = box27686_28_gram1846_run0 :=
  box27686_28_gram1846_run0_eq

def box27686_28_gram1846 : Tree 12 := .close 26 0x70627681608186b996b896758675617598a387a3819386738573807397539543914375a154a1a471a37163715371437170317621
private theorem box27686_28_gram1846_checked : box27686_28_gram1846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1844_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1846_run (by decide +kernel)

def box27686_28_gram1844 : Tree 12 := .split 21 0x61a59783a65376536352a9409840527363725371954184a021a087a3a273a073765375a154a1a471a371 1 7 (-45441405010381) box27686_28_gram1845 box27686_28_gram1846
private theorem box27686_28_gram1844_checked : box27686_28_gram1844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1840_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1844_run box27686_28_gram1844_left_eq box27686_28_gram1844_right_eq box27686_28_gram1845_checked box27686_28_gram1846_checked

def box27686_28_gram1840 : Tree 12 := .split 15 0x63727653637276536372217380734031327043a787a3a072a37153717031 1 10 (102052188505405) box27686_28_gram1841 box27686_28_gram1844
private theorem box27686_28_gram1840_checked : box27686_28_gram1840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1839_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1840_run box27686_28_gram1840_left_eq box27686_28_gram1840_right_eq box27686_28_gram1841_checked box27686_28_gram1844_checked

private def box27686_28_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1839_right.bind (run row27686Orientation.signs 4 0x2173327050737031))).map Grid.toRows)
private def box27686_28_gram1847_run0 : Option (Grid 12) := box27686_28_gram1847_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1847_run0_eq : (box27686_28_gram1839_right.bind (run row27686Orientation.signs 4 0x2173327050737031)) = box27686_28_gram1847_run0 := by decide +kernel

private theorem box27686_28_gram1847_run : box27686_28_gram1839_right.bind (run row27686Orientation.signs 4 0x2173327050737031) = box27686_28_gram1847_run0 :=
  box27686_28_gram1847_run0_eq

private def box27686_28_gram1847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1847_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1847_left : Option (Grid 12) := box27686_28_gram1847_leftRows.map Grid.ofRows
private theorem box27686_28_gram1847_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1847_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1847_left := by decide +kernel

private def box27686_28_gram1847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1847_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1847_right : Option (Grid 12) := box27686_28_gram1847_rightRows.map Grid.ofRows
private theorem box27686_28_gram1847_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1847_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1847_right := by decide +kernel

private def box27686_28_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1847_left.bind (run row27686Orientation.signs 20 0x765363727653637276536372765363729840503184a05371403143a7a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram1848_run0 : Option (Grid 12) := box27686_28_gram1848_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1848_run0_eq : (box27686_28_gram1847_left.bind (run row27686Orientation.signs 20 0x765363727653637276536372765363729840503184a05371403143a7a073807387a175a1a471a371)) = box27686_28_gram1848_run0 := by decide +kernel

private theorem box27686_28_gram1848_run : box27686_28_gram1847_left.bind (run row27686Orientation.signs 20 0x765363727653637276536372765363729840503184a05371403143a7a073807387a175a1a471a371) = box27686_28_gram1848_run0 :=
  box27686_28_gram1848_run0_eq

private def box27686_28_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1848_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram1848_left : Option (Grid 12) := box27686_28_gram1848_leftRows.map Grid.ofRows
private theorem box27686_28_gram1848_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1848_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram1848_left := by decide +kernel

private def box27686_28_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1848_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram1848_right : Option (Grid 12) := box27686_28_gram1848_rightRows.map Grid.ofRows
private theorem box27686_28_gram1848_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1848_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram1848_right := by decide +kernel

private def box27686_28_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1848_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b89675867597838673857380739753a653984390436352763287a185a1957185716371537195419731403184a063703270a94043a761a5a67560758193a98352738173a0738073914390435043607287a175a1a4715471a3715371437132717031))).map Grid.toRows)
private def box27686_28_gram1849_run0 : Option (Grid 12) := box27686_28_gram1849_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1849_run0_eq : (box27686_28_gram1848_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b89675867597838673857380739753a653984390436352763287a185a1957185716371537195419731403184a063703270a94043a761a5a67560758193a98352738173a0738073914390435043607287a175a1a4715471a3715371437132717031)) = box27686_28_gram1849_run0 := by decide +kernel

private def box27686_28_gram1849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1849_run0.bind (run row27686Orientation.signs 21 0x7680762086b960a996b89675867597838673857380739753a653984390436352763287a185a195718571))).map Grid.toRows)
private def box27686_28_gram1849_run32 : Option (Grid 12) := box27686_28_gram1849_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1849_run32_eq : (box27686_28_gram1849_run0.bind (run row27686Orientation.signs 21 0x7680762086b960a996b89675867597838673857380739753a653984390436352763287a185a195718571)) = box27686_28_gram1849_run32 := by decide +kernel

private theorem box27686_28_gram1849_run : box27686_28_gram1848_left.bind (run row27686Orientation.signs 53 0x7680762086b960a996b89675867597838673857380739753a653984390436352763287a185a1957185716371537195419731403184a063703270a94043a761a5a67560758193a98352738173a0738073914390435043607287a175a1a4715471a3715371437132717031) = box27686_28_gram1849_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x7680762086b960a996b89675867597838673857380739753a653984390436352763287a185a1957185716371537195419731403184a063703270a94043a761a5a67560758193a98352738173a0738073914390435043607287a175a1a4715471a3715371437132717031 box27686_28_gram1849_run0_eq (box27686_28_gram1849_run32_eq)

def box27686_28_gram1849 : Tree 12 := .close 53 0x7680762086b960a996b89675867597838673857380739753a653984390436352763287a185a1957185716371537195419731403184a063703270a94043a761a5a67560758193a98352738173a0738073914390435043607287a175a1a4715471a3715371437132717031
private theorem box27686_28_gram1849_checked : box27686_28_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1848_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1849_run (by decide +kernel)

private def box27686_28_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1848_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675867561759783867385738173807397539843763263715371954184a032a063703270a94043a761a5a675607587a38193a983a07380737653914390436372a072607275a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram1850_run0 : Option (Grid 12) := box27686_28_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1850_run0_eq : (box27686_28_gram1848_right.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b89675867561759783867385738173807397539843763263715371954184a032a063703270a94043a761a5a675607587a38193a983a07380737653914390436372a072607275a154a1a471a371537143717031)) = box27686_28_gram1850_run0 := by decide +kernel

private def box27686_28_gram1850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1850_run0.bind (run row27686Orientation.signs 15 0x76217680618086b960a996b8967586756175978386738573817380739753))).map Grid.toRows)
private def box27686_28_gram1850_run32 : Option (Grid 12) := box27686_28_gram1850_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1850_run32_eq : (box27686_28_gram1850_run0.bind (run row27686Orientation.signs 15 0x76217680618086b960a996b8967586756175978386738573817380739753)) = box27686_28_gram1850_run32 := by decide +kernel

private theorem box27686_28_gram1850_run : box27686_28_gram1848_right.bind (run row27686Orientation.signs 47 0x76217680618086b960a996b89675867561759783867385738173807397539843763263715371954184a032a063703270a94043a761a5a675607587a38193a983a07380737653914390436372a072607275a154a1a471a371537143717031) = box27686_28_gram1850_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x76217680618086b960a996b89675867561759783867385738173807397539843763263715371954184a032a063703270a94043a761a5a675607587a38193a983a07380737653914390436372a072607275a154a1a471a371537143717031 box27686_28_gram1850_run0_eq (box27686_28_gram1850_run32_eq)

def box27686_28_gram1850 : Tree 12 := .close 47 0x76217680618086b960a996b89675867561759783867385738173807397539843763263715371954184a032a063703270a94043a761a5a675607587a38193a983a07380737653914390436372a072607275a154a1a471a371537143717031
private theorem box27686_28_gram1850_checked : box27686_28_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1848_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1850_run (by decide +kernel)

def box27686_28_gram1848 : Tree 12 := .split 20 0x765363727653637276536372765363729840503184a05371403143a7a073807387a175a1a471a371 1 7 (-45441405010381) box27686_28_gram1849 box27686_28_gram1850
private theorem box27686_28_gram1848_checked : box27686_28_gram1848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1847_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1848_run box27686_28_gram1848_left_eq box27686_28_gram1848_right_eq box27686_28_gram1849_checked box27686_28_gram1850_checked

private def box27686_28_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1847_right.bind (run row27686Orientation.signs 17 0x7653637298407653637284a0403143a787a3a07380737653637287a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram1851_run0 : Option (Grid 12) := box27686_28_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1851_run0_eq : (box27686_28_gram1847_right.bind (run row27686Orientation.signs 17 0x7653637298407653637284a0403143a787a3a07380737653637287a175a1a471a371)) = box27686_28_gram1851_run0 := by decide +kernel

private theorem box27686_28_gram1851_run : box27686_28_gram1847_right.bind (run row27686Orientation.signs 17 0x7653637298407653637284a0403143a787a3a07380737653637287a175a1a471a371) = box27686_28_gram1851_run0 :=
  box27686_28_gram1851_run0_eq

private def box27686_28_gram1851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1851_run0 0 0 1 7 (-45441405010381) false).map Grid.toRows)
private def box27686_28_gram1851_left : Option (Grid 12) := box27686_28_gram1851_leftRows.map Grid.ofRows
private theorem box27686_28_gram1851_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1851_run0 0 0 1 7 (-45441405010381) false = box27686_28_gram1851_left := by decide +kernel

private def box27686_28_gram1851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1851_run0 0 0 1 7 (-45441405010381) true).map Grid.toRows)
private def box27686_28_gram1851_right : Option (Grid 12) := box27686_28_gram1851_rightRows.map Grid.ofRows
private theorem box27686_28_gram1851_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1851_run0 0 0 1 7 (-45441405010381) true = box27686_28_gram1851_right := by decide +kernel

private def box27686_28_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1851_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b8967586756175978386738573807398436152763287a15271954184a063703270a94043a7a675607587a381932173a0738073507376539143a072607275a1a4715471a37163715371437132717031))).map Grid.toRows)
private def box27686_28_gram1852_run0 : Option (Grid 12) := box27686_28_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1852_run0_eq : (box27686_28_gram1851_left.bind (run row27686Orientation.signs 32 0x76217680618086b960a996b8967586756175978386738573807398436152763287a15271954184a063703270a94043a7a675607587a381932173a0738073507376539143a072607275a1a4715471a37163715371437132717031)) = box27686_28_gram1852_run0 := by decide +kernel

private def box27686_28_gram1852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1852_run0.bind (run row27686Orientation.signs 13 0x76217680618086b960a996b89675867561759783867385738073))).map Grid.toRows)
private def box27686_28_gram1852_run32 : Option (Grid 12) := box27686_28_gram1852_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1852_run32_eq : (box27686_28_gram1852_run0.bind (run row27686Orientation.signs 13 0x76217680618086b960a996b89675867561759783867385738073)) = box27686_28_gram1852_run32 := by decide +kernel

private theorem box27686_28_gram1852_run : box27686_28_gram1851_left.bind (run row27686Orientation.signs 45 0x76217680618086b960a996b8967586756175978386738573807398436152763287a15271954184a063703270a94043a7a675607587a381932173a0738073507376539143a072607275a1a4715471a37163715371437132717031) = box27686_28_gram1852_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x76217680618086b960a996b8967586756175978386738573807398436152763287a15271954184a063703270a94043a7a675607587a381932173a0738073507376539143a072607275a1a4715471a37163715371437132717031 box27686_28_gram1852_run0_eq (box27686_28_gram1852_run32_eq)

def box27686_28_gram1852 : Tree 12 := .close 45 0x76217680618086b960a996b8967586756175978386738573807398436152763287a15271954184a063703270a94043a7a675607587a381932173a0738073507376539143a072607275a1a4715471a37163715371437132717031
private theorem box27686_28_gram1852_checked : box27686_28_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1851_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1852_run (by decide +kernel)

private def box27686_28_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1851_right.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b896758675617581939783867385738273807397539843914376325371954184a063703270a94043a732a7a67587a3a983a0738073765391436372a072607275a154a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram1853_run0 : Option (Grid 12) := box27686_28_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1853_run0_eq : (box27686_28_gram1851_right.bind (run row27686Orientation.signs 32 0x862182a0618086b960a996b896758675617581939783867385738273807397539843914376325371954184a063703270a94043a732a7a67587a3a983a0738073765391436372a072607275a154a1a471a3716371537143717031)) = box27686_28_gram1853_run0 := by decide +kernel

private def box27686_28_gram1853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1853_run0.bind (run row27686Orientation.signs 13 0x862182a0618086b960a996b89675867561758193978386738573))).map Grid.toRows)
private def box27686_28_gram1853_run32 : Option (Grid 12) := box27686_28_gram1853_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1853_run32_eq : (box27686_28_gram1853_run0.bind (run row27686Orientation.signs 13 0x862182a0618086b960a996b89675867561758193978386738573)) = box27686_28_gram1853_run32 := by decide +kernel

private theorem box27686_28_gram1853_run : box27686_28_gram1851_right.bind (run row27686Orientation.signs 45 0x862182a0618086b960a996b896758675617581939783867385738273807397539843914376325371954184a063703270a94043a732a7a67587a3a983a0738073765391436372a072607275a154a1a471a3716371537143717031) = box27686_28_gram1853_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862182a0618086b960a996b896758675617581939783867385738273807397539843914376325371954184a063703270a94043a732a7a67587a3a983a0738073765391436372a072607275a154a1a471a3716371537143717031 box27686_28_gram1853_run0_eq (box27686_28_gram1853_run32_eq)

def box27686_28_gram1853 : Tree 12 := .close 45 0x862182a0618086b960a996b896758675617581939783867385738273807397539843914376325371954184a063703270a94043a732a7a67587a3a983a0738073765391436372a072607275a154a1a471a3716371537143717031
private theorem box27686_28_gram1853_checked : box27686_28_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1851_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1853_run (by decide +kernel)

def box27686_28_gram1851 : Tree 12 := .split 17 0x7653637298407653637284a0403143a787a3a07380737653637287a175a1a471a371 1 7 (-45441405010381) box27686_28_gram1852 box27686_28_gram1853
private theorem box27686_28_gram1851_checked : box27686_28_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1847_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1851_run box27686_28_gram1851_left_eq box27686_28_gram1851_right_eq box27686_28_gram1852_checked box27686_28_gram1853_checked

def box27686_28_gram1847 : Tree 12 := .split 4 0x2173327050737031 1 10 (102052188505405) box27686_28_gram1848 box27686_28_gram1851
private theorem box27686_28_gram1847_checked : box27686_28_gram1847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1839_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1847_run box27686_28_gram1847_left_eq box27686_28_gram1847_right_eq box27686_28_gram1848_checked box27686_28_gram1851_checked

def box27686_28_gram1839 : Tree 12 := .split 3 0x84a775a1a471 3 7 (97407459372753) box27686_28_gram1840 box27686_28_gram1847
private theorem box27686_28_gram1839_checked : box27686_28_gram1839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1838_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1839_run box27686_28_gram1839_left_eq box27686_28_gram1839_right_eq box27686_28_gram1840_checked box27686_28_gram1847_checked

private def box27686_28_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1838_right.bind (run row27686Orientation.signs 2 0x75a18471))).map Grid.toRows)
private def box27686_28_gram1854_run0 : Option (Grid 12) := box27686_28_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1854_run0_eq : (box27686_28_gram1838_right.bind (run row27686Orientation.signs 2 0x75a18471)) = box27686_28_gram1854_run0 := by decide +kernel

private theorem box27686_28_gram1854_run : box27686_28_gram1838_right.bind (run row27686Orientation.signs 2 0x75a18471) = box27686_28_gram1854_run0 :=
  box27686_28_gram1854_run0_eq

private def box27686_28_gram1854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1854_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram1854_left : Option (Grid 12) := box27686_28_gram1854_leftRows.map Grid.ofRows
private theorem box27686_28_gram1854_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1854_run0 0 0 3 7 (97407459372753) false = box27686_28_gram1854_left := by decide +kernel

private def box27686_28_gram1854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1854_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram1854_right : Option (Grid 12) := box27686_28_gram1854_rightRows.map Grid.ofRows
private theorem box27686_28_gram1854_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1854_run0 0 0 3 7 (97407459372753) true = box27686_28_gram1854_right := by decide +kernel

private def box27686_28_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1854_left.bind (run row27686Orientation.signs 8 0x63727653217363723270a07253717031))).map Grid.toRows)
private def box27686_28_gram1855_run0 : Option (Grid 12) := box27686_28_gram1855_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1855_run0_eq : (box27686_28_gram1854_left.bind (run row27686Orientation.signs 8 0x63727653217363723270a07253717031)) = box27686_28_gram1855_run0 := by decide +kernel

private theorem box27686_28_gram1855_run : box27686_28_gram1854_left.bind (run row27686Orientation.signs 8 0x63727653217363723270a07253717031) = box27686_28_gram1855_run0 :=
  box27686_28_gram1855_run0_eq

private def box27686_28_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1855_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1855_left : Option (Grid 12) := box27686_28_gram1855_leftRows.map Grid.ofRows
private theorem box27686_28_gram1855_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1855_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1855_left := by decide +kernel

private def box27686_28_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1855_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1855_right : Option (Grid 12) := box27686_28_gram1855_rightRows.map Grid.ofRows
private theorem box27686_28_gram1855_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1855_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1855_right := by decide +kernel

private def box27686_28_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1855_left.bind (run row27686Orientation.signs 32 0xa08660828072607276816081a671826186b996b898b6617596718671762196b8617586717621617582738173975395417621983061a597838073a6537653914363525371983043a787a35273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1856_run0 : Option (Grid 12) := box27686_28_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1856_run0_eq : (box27686_28_gram1855_left.bind (run row27686Orientation.signs 32 0xa08660828072607276816081a671826186b996b898b6617596718671762196b8617586717621617582738173975395417621983061a597838073a6537653914363525371983043a787a35273a073807387a175a154a1a471a371)) = box27686_28_gram1856_run0 := by decide +kernel

private def box27686_28_gram1856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1856_run0.bind (run row27686Orientation.signs 13 0xa08660828072607276816081a671826186b996b898b661759671))).map Grid.toRows)
private def box27686_28_gram1856_run32 : Option (Grid 12) := box27686_28_gram1856_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1856_run32_eq : (box27686_28_gram1856_run0.bind (run row27686Orientation.signs 13 0xa08660828072607276816081a671826186b996b898b661759671)) = box27686_28_gram1856_run32 := by decide +kernel

private theorem box27686_28_gram1856_run : box27686_28_gram1855_left.bind (run row27686Orientation.signs 45 0xa08660828072607276816081a671826186b996b898b6617596718671762196b8617586717621617582738173975395417621983061a597838073a6537653914363525371983043a787a35273a073807387a175a154a1a471a371) = box27686_28_gram1856_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa08660828072607276816081a671826186b996b898b6617596718671762196b8617586717621617582738173975395417621983061a597838073a6537653914363525371983043a787a35273a073807387a175a154a1a471a371 box27686_28_gram1856_run0_eq (box27686_28_gram1856_run32_eq)

def box27686_28_gram1856 : Tree 12 := .close 45 0xa08660828072607276816081a671826186b996b898b6617596718671762196b8617586717621617582738173975395417621983061a597838073a6537653914363525371983043a787a35273a073807387a175a154a1a471a371
private theorem box27686_28_gram1856_checked : box27686_28_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1855_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1856_run (by decide +kernel)

private def box27686_28_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1855_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861758173807387a18671762184a0617597838173975387a195417621983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_28_gram1857_run0 : Option (Grid 12) := box27686_28_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1857_run0_eq : (box27686_28_gram1855_right.bind (run row27686Orientation.signs 32 0x826186b996b898b66175967186717621984096b861758173807387a18671762184a0617597838173975387a195417621983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371)) = box27686_28_gram1857_run0 := by decide +kernel

private def box27686_28_gram1857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1857_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b66175967186717621984096b861758173))).map Grid.toRows)
private def box27686_28_gram1857_run32 : Option (Grid 12) := box27686_28_gram1857_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1857_run32_eq : (box27686_28_gram1857_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b66175967186717621984096b861758173)) = box27686_28_gram1857_run32 := by decide +kernel

private theorem box27686_28_gram1857_run : box27686_28_gram1855_right.bind (run row27686Orientation.signs 44 0x826186b996b898b66175967186717621984096b861758173807387a18671762184a0617597838173975387a195417621983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371) = box27686_28_gram1857_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b66175967186717621984096b861758173807387a18671762184a0617597838173975387a195417621983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371 box27686_28_gram1857_run0_eq (box27686_28_gram1857_run32_eq)

def box27686_28_gram1857 : Tree 12 := .close 44 0x826186b996b898b66175967186717621984096b861758173807387a18671762184a0617597838173975387a195417621983061a582738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371
private theorem box27686_28_gram1857_checked : box27686_28_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1855_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1857_run (by decide +kernel)

def box27686_28_gram1855 : Tree 12 := .split 8 0x63727653217363723270a07253717031 1 10 (102052188505405) box27686_28_gram1856 box27686_28_gram1857
private theorem box27686_28_gram1855_checked : box27686_28_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1854_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1855_run box27686_28_gram1855_left_eq box27686_28_gram1855_right_eq box27686_28_gram1856_checked box27686_28_gram1857_checked

private def box27686_28_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1854_right.bind (run row27686Orientation.signs 8 0x76536372765363722173327053717031))).map Grid.toRows)
private def box27686_28_gram1858_run0 : Option (Grid 12) := box27686_28_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1858_run0_eq : (box27686_28_gram1854_right.bind (run row27686Orientation.signs 8 0x76536372765363722173327053717031)) = box27686_28_gram1858_run0 := by decide +kernel

private theorem box27686_28_gram1858_run : box27686_28_gram1854_right.bind (run row27686Orientation.signs 8 0x76536372765363722173327053717031) = box27686_28_gram1858_run0 :=
  box27686_28_gram1858_run0_eq

private def box27686_28_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1858_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1858_left : Option (Grid 12) := box27686_28_gram1858_leftRows.map Grid.ofRows
private theorem box27686_28_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1858_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1858_left := by decide +kernel

private def box27686_28_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1858_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1858_right : Option (Grid 12) := box27686_28_gram1858_rightRows.map Grid.ofRows
private theorem box27686_28_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1858_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1858_right := by decide +kernel

private def box27686_28_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1858_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954198309783827352738073914363725371983043a787a380737653637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1859_run0 : Option (Grid 12) := box27686_28_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1859_run0_eq : (box27686_28_gram1858_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954198309783827352738073914363725371983043a787a380737653637287a175a154a1a471a371)) = box27686_28_gram1859_run0 := by decide +kernel

private def box27686_28_gram1859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1859_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6617596718671))).map Grid.toRows)
private def box27686_28_gram1859_run32 : Option (Grid 12) := box27686_28_gram1859_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1859_run32_eq : (box27686_28_gram1859_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6617596718671)) = box27686_28_gram1859_run32 := by decide +kernel

private theorem box27686_28_gram1859_run : box27686_28_gram1858_left.bind (run row27686Orientation.signs 39 0x826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954198309783827352738073914363725371983043a787a380737653637287a175a154a1a471a371) = box27686_28_gram1859_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954198309783827352738073914363725371983043a787a380737653637287a175a154a1a471a371 box27686_28_gram1859_run0_eq (box27686_28_gram1859_run32_eq)

def box27686_28_gram1859 : Tree 12 := .close 39 0x826186b996b898b6617596718671762196b86175867176216175762161a59753a65376536352954198309783827352738073914363725371983043a787a380737653637287a175a154a1a471a371
private theorem box27686_28_gram1859_checked : box27686_28_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1858_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1859_run (by decide +kernel)

private def box27686_28_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1858_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954198305273807391436372537143a732a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram1860_run0 : Option (Grid 12) := box27686_28_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1860_run0_eq : (box27686_28_gram1858_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954198305273807391436372537143a732a787a375a154a1a471a371)) = box27686_28_gram1860_run0 := by decide +kernel

private def box27686_28_gram1860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1860_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_28_gram1860_run32 : Option (Grid 12) := box27686_28_gram1860_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1860_run32_eq : (box27686_28_gram1860_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_28_gram1860_run32 := by decide +kernel

private theorem box27686_28_gram1860_run : box27686_28_gram1858_right.bind (run row27686Orientation.signs 33 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954198305273807391436372537143a732a787a375a154a1a471a371) = box27686_28_gram1860_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954198305273807391436372537143a732a787a375a154a1a471a371 box27686_28_gram1860_run0_eq (box27686_28_gram1860_run32_eq)

def box27686_28_gram1860 : Tree 12 := .close 33 0x86b996b898b696718671762186b996b896756175867176216175762161a59753a65376536352954198305273807391436372537143a732a787a375a154a1a471a371
private theorem box27686_28_gram1860_checked : box27686_28_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1858_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1860_run (by decide +kernel)

def box27686_28_gram1858 : Tree 12 := .split 8 0x76536372765363722173327053717031 1 10 (102052188505405) box27686_28_gram1859 box27686_28_gram1860
private theorem box27686_28_gram1858_checked : box27686_28_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1854_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1858_run box27686_28_gram1858_left_eq box27686_28_gram1858_right_eq box27686_28_gram1859_checked box27686_28_gram1860_checked

def box27686_28_gram1854 : Tree 12 := .split 2 0x75a18471 3 7 (97407459372753) box27686_28_gram1855 box27686_28_gram1858
private theorem box27686_28_gram1854_checked : box27686_28_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1838_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1854_run box27686_28_gram1854_left_eq box27686_28_gram1854_right_eq box27686_28_gram1855_checked box27686_28_gram1858_checked

def box27686_28_gram1838 : Tree 12 := .split 0 0x0 1 7 (-39887057426491) box27686_28_gram1839 box27686_28_gram1854
theorem box27686_28_gram1838_checked : box27686_28_gram1838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1837_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1838_run box27686_28_gram1838_left_eq box27686_28_gram1838_right_eq box27686_28_gram1839_checked box27686_28_gram1854_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

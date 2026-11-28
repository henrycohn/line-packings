module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1874_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram1886_run0 : Option (Grid 12) := box27686_29_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1886_run0_eq : (box27686_29_gram1874_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram1886_run0 := by decide +kernel

private theorem box27686_29_gram1886_run : box27686_29_gram1874_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram1886_run0 :=
  box27686_29_gram1886_run0_eq

private def box27686_29_gram1886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1886_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1886_left : Option (Grid 12) := box27686_29_gram1886_leftRows.map Grid.ofRows
private theorem box27686_29_gram1886_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1886_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1886_left := by decide +kernel

private def box27686_29_gram1886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1886_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1886_right : Option (Grid 12) := box27686_29_gram1886_rightRows.map Grid.ofRows
private theorem box27686_29_gram1886_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1886_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1886_right := by decide +kernel

private def box27686_29_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1886_left.bind (run row27686Orientation.signs 8 0x63722173765363723270607253717031))).map Grid.toRows)
private def box27686_29_gram1887_run0 : Option (Grid 12) := box27686_29_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1887_run0_eq : (box27686_29_gram1886_left.bind (run row27686Orientation.signs 8 0x63722173765363723270607253717031)) = box27686_29_gram1887_run0 := by decide +kernel

private theorem box27686_29_gram1887_run : box27686_29_gram1886_left.bind (run row27686Orientation.signs 8 0x63722173765363723270607253717031) = box27686_29_gram1887_run0 :=
  box27686_29_gram1887_run0_eq

private def box27686_29_gram1887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1887_run0 0 0 1 10 (91202914284630) false).map Grid.toRows)
private def box27686_29_gram1887_left : Option (Grid 12) := box27686_29_gram1887_leftRows.map Grid.ofRows
private theorem box27686_29_gram1887_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1887_run0 0 0 1 10 (91202914284630) false = box27686_29_gram1887_left := by decide +kernel

private def box27686_29_gram1887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1887_run0 0 0 1 10 (91202914284630) true).map Grid.toRows)
private def box27686_29_gram1887_right : Option (Grid 12) := box27686_29_gram1887_rightRows.map Grid.ofRows
private theorem box27686_29_gram1887_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1887_run0 0 0 1 10 (91202914284630) true = box27686_29_gram1887_right := by decide +kernel

private def box27686_29_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1887_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b898b66175967186717621983096b861759783857382738173807387a186717621983061758173807387a176216175817387a176216175762161a552738173a65376539143635287a15371637043a7617552738173765387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram1888_run0 : Option (Grid 12) := box27686_29_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1888_run0_eq : (box27686_29_gram1887_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b898b66175967186717621983096b861759783857382738173807387a186717621983061758173807387a176216175817387a176216175762161a552738173a65376539143635287a15371637043a7617552738173765387a175a1a471a371)) = box27686_29_gram1888_run0 := by decide +kernel

private def box27686_29_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1888_run0.bind (run row27686Orientation.signs 21 0x856286718261762186b996b898b66175967186717621983096b861759783857382738173807387a18671))).map Grid.toRows)
private def box27686_29_gram1888_run32 : Option (Grid 12) := box27686_29_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1888_run32_eq : (box27686_29_gram1888_run0.bind (run row27686Orientation.signs 21 0x856286718261762186b996b898b66175967186717621983096b861759783857382738173807387a18671)) = box27686_29_gram1888_run32 := by decide +kernel

private theorem box27686_29_gram1888_run : box27686_29_gram1887_left.bind (run row27686Orientation.signs 53 0x856286718261762186b996b898b66175967186717621983096b861759783857382738173807387a186717621983061758173807387a176216175817387a176216175762161a552738173a65376539143635287a15371637043a7617552738173765387a175a1a471a371) = box27686_29_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x856286718261762186b996b898b66175967186717621983096b861759783857382738173807387a186717621983061758173807387a176216175817387a176216175762161a552738173a65376539143635287a15371637043a7617552738173765387a175a1a471a371 box27686_29_gram1888_run0_eq (box27686_29_gram1888_run32_eq)

def box27686_29_gram1888 : Tree 12 := .close 53 0x856286718261762186b996b898b66175967186717621983096b861759783857382738173807387a186717621983061758173807387a176216175817387a176216175762161a552738173a65376539143635287a15371637043a7617552738173765387a175a1a471a371
private theorem box27686_29_gram1888_checked : box27686_29_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1887_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1888_run (by decide +kernel)

private def box27686_29_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1887_right.bind (run row27686Orientation.signs 32 0x60828072607287a17681608186718261762186b996b898b661758273967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram1889_run0 : Option (Grid 12) := box27686_29_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1889_run0_eq : (box27686_29_gram1887_right.bind (run row27686Orientation.signs 32 0x60828072607287a17681608186718261762186b996b898b661758273967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371)) = box27686_29_gram1889_run0 := by decide +kernel

private def box27686_29_gram1889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1889_run0.bind (run row27686Orientation.signs 20 0x60828072607287a17681608186718261762186b996b898b661758273967186717621983096b86175))).map Grid.toRows)
private def box27686_29_gram1889_run32 : Option (Grid 12) := box27686_29_gram1889_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1889_run32_eq : (box27686_29_gram1889_run0.bind (run row27686Orientation.signs 20 0x60828072607287a17681608186718261762186b996b898b661758273967186717621983096b86175)) = box27686_29_gram1889_run32 := by decide +kernel

private theorem box27686_29_gram1889_run : box27686_29_gram1887_right.bind (run row27686Orientation.signs 52 0x60828072607287a17681608186718261762186b996b898b661758273967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371) = box27686_29_gram1889_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x60828072607287a17681608186718261762186b996b898b661758273967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371 box27686_29_gram1889_run0_eq (box27686_29_gram1889_run32_eq)

def box27686_29_gram1889 : Tree 12 := .close 52 0x60828072607287a17681608186718261762186b996b898b661758273967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371
private theorem box27686_29_gram1889_checked : box27686_29_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1887_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1889_run (by decide +kernel)

def box27686_29_gram1887 : Tree 12 := .split 8 0x63722173765363723270607253717031 1 10 (91202914284630) box27686_29_gram1888 box27686_29_gram1889
private theorem box27686_29_gram1887_checked : box27686_29_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1886_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1887_run box27686_29_gram1887_left_eq box27686_29_gram1887_right_eq box27686_29_gram1888_checked box27686_29_gram1889_checked

private def box27686_29_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1886_right.bind (run row27686Orientation.signs 14 0x765363727653637276533270a273217350736372a072607253717031))).map Grid.toRows)
private def box27686_29_gram1890_run0 : Option (Grid 12) := box27686_29_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1890_run0_eq : (box27686_29_gram1886_right.bind (run row27686Orientation.signs 14 0x765363727653637276533270a273217350736372a072607253717031)) = box27686_29_gram1890_run0 := by decide +kernel

private theorem box27686_29_gram1890_run : box27686_29_gram1886_right.bind (run row27686Orientation.signs 14 0x765363727653637276533270a273217350736372a072607253717031) = box27686_29_gram1890_run0 :=
  box27686_29_gram1890_run0_eq

private def box27686_29_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1890_run0 0 0 1 10 (91202914284630) false).map Grid.toRows)
private def box27686_29_gram1890_left : Option (Grid 12) := box27686_29_gram1890_leftRows.map Grid.ofRows
private theorem box27686_29_gram1890_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1890_run0 0 0 1 10 (91202914284630) false = box27686_29_gram1890_left := by decide +kernel

private def box27686_29_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1890_run0 0 0 1 10 (91202914284630) true).map Grid.toRows)
private def box27686_29_gram1890_right : Option (Grid 12) := box27686_29_gram1890_rightRows.map Grid.ofRows
private theorem box27686_29_gram1890_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1890_run0 0 0 1 10 (91202914284630) true = box27686_29_gram1890_right := by decide +kernel

private def box27686_29_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1890_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b898b6617596718671762196b86175978382738671762121a098306175a271762121a061759143763287a185a161a5857381738073a65376536352a27121a063705273765363715371a27121a0637043a76175a073765387a175a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram1891_run0 : Option (Grid 12) := box27686_29_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1891_run0_eq : (box27686_29_gram1890_left.bind (run row27686Orientation.signs 32 0x856286718261762186b996b898b6617596718671762196b86175978382738671762121a098306175a271762121a061759143763287a185a161a5857381738073a65376536352a27121a063705273765363715371a27121a0637043a76175a073765387a175a1a471a371a271)) = box27686_29_gram1891_run0 := by decide +kernel

private def box27686_29_gram1891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1891_run0.bind (run row27686Orientation.signs 22 0x856286718261762186b996b898b6617596718671762196b86175978382738671762121a098306175a2717621))).map Grid.toRows)
private def box27686_29_gram1891_run32 : Option (Grid 12) := box27686_29_gram1891_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1891_run32_eq : (box27686_29_gram1891_run0.bind (run row27686Orientation.signs 22 0x856286718261762186b996b898b6617596718671762196b86175978382738671762121a098306175a2717621)) = box27686_29_gram1891_run32 := by decide +kernel

private theorem box27686_29_gram1891_run : box27686_29_gram1890_left.bind (run row27686Orientation.signs 54 0x856286718261762186b996b898b6617596718671762196b86175978382738671762121a098306175a271762121a061759143763287a185a161a5857381738073a65376536352a27121a063705273765363715371a27121a0637043a76175a073765387a175a1a471a371a271) = box27686_29_gram1891_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x856286718261762186b996b898b6617596718671762196b86175978382738671762121a098306175a271762121a061759143763287a185a161a5857381738073a65376536352a27121a063705273765363715371a27121a0637043a76175a073765387a175a1a471a371a271 box27686_29_gram1891_run0_eq (box27686_29_gram1891_run32_eq)

def box27686_29_gram1891 : Tree 12 := .close 54 0x856286718261762186b996b898b6617596718671762196b86175978382738671762121a098306175a271762121a061759143763287a185a161a5857381738073a65376536352a27121a063705273765363715371a27121a0637043a76175a073765387a175a1a471a371a271
private theorem box27686_29_gram1891_checked : box27686_29_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1890_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1891_run (by decide +kernel)

private def box27686_29_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1890_right.bind (run row27686Orientation.signs 23 0x21a0a27121a0a27121a061a56175a65376536352527363725371a2714051a0737653637275a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1892_run0 : Option (Grid 12) := box27686_29_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1892_run0_eq : (box27686_29_gram1890_right.bind (run row27686Orientation.signs 23 0x21a0a27121a0a27121a061a56175a65376536352527363725371a2714051a0737653637275a154a150a1a471a371)) = box27686_29_gram1892_run0 := by decide +kernel

private theorem box27686_29_gram1892_run : box27686_29_gram1890_right.bind (run row27686Orientation.signs 23 0x21a0a27121a0a27121a061a56175a65376536352527363725371a2714051a0737653637275a154a150a1a471a371) = box27686_29_gram1892_run0 :=
  box27686_29_gram1892_run0_eq

private def box27686_29_gram1892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1892_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1892_left : Option (Grid 12) := box27686_29_gram1892_leftRows.map Grid.ofRows
private theorem box27686_29_gram1892_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1892_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1892_left := by decide +kernel

private def box27686_29_gram1892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1892_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1892_right : Option (Grid 12) := box27686_29_gram1892_rightRows.map Grid.ofRows
private theorem box27686_29_gram1892_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1892_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1892_right := by decide +kernel

private def box27686_29_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1892_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857397539843537143719541762184a021a0983043a7617587a3a07380739143a072763287a175a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_29_gram1893_run0 : Option (Grid 12) := box27686_29_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1893_run0_eq : (box27686_29_gram1892_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563759783857397539843537143719541762184a021a0983043a7617587a3a07380739143a072763287a175a1a4715471a37163714371a2717031)) = box27686_29_gram1893_run0 := by decide +kernel

private def box27686_29_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1893_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_29_gram1893_run32 : Option (Grid 12) := box27686_29_gram1893_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1893_run32_eq : (box27686_29_gram1893_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_29_gram1893_run32 := by decide +kernel

private theorem box27686_29_gram1893_run : box27686_29_gram1892_left.bind (run row27686Orientation.signs 35 0x63b996b8b39898b69675867563759783857397539843537143719541762184a021a0983043a7617587a3a07380739143a072763287a175a1a4715471a37163714371a2717031) = box27686_29_gram1893_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b69675867563759783857397539843537143719541762184a021a0983043a7617587a3a07380739143a072763287a175a1a4715471a37163714371a2717031 box27686_29_gram1893_run0_eq (box27686_29_gram1893_run32_eq)

def box27686_29_gram1893 : Tree 12 := .close 35 0x63b996b8b39898b69675867563759783857397539843537143719541762184a021a0983043a7617587a3a07380739143a072763287a175a1a4715471a37163714371a2717031
private theorem box27686_29_gram1893_checked : box27686_29_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1892_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1893_run (by decide +kernel)

private def box27686_29_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1892_right.bind (run row27686Orientation.signs 32 0x8621618086b996b860a898b686a5a6759675617597838573827381738073a6719541762182a021a032709830617587a3a073807391439043a072607287a175a15471a37153714371a27170317621))).map Grid.toRows)
private def box27686_29_gram1894_run0 : Option (Grid 12) := box27686_29_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1894_run0_eq : (box27686_29_gram1892_right.bind (run row27686Orientation.signs 32 0x8621618086b996b860a898b686a5a6759675617597838573827381738073a6719541762182a021a032709830617587a3a073807391439043a072607287a175a15471a37153714371a27170317621)) = box27686_29_gram1894_run0 := by decide +kernel

private def box27686_29_gram1894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1894_run0.bind (run row27686Orientation.signs 7 0x8621618086b996b860a898b686a5))).map Grid.toRows)
private def box27686_29_gram1894_run32 : Option (Grid 12) := box27686_29_gram1894_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1894_run32_eq : (box27686_29_gram1894_run0.bind (run row27686Orientation.signs 7 0x8621618086b996b860a898b686a5)) = box27686_29_gram1894_run32 := by decide +kernel

private theorem box27686_29_gram1894_run : box27686_29_gram1892_right.bind (run row27686Orientation.signs 39 0x8621618086b996b860a898b686a5a6759675617597838573827381738073a6719541762182a021a032709830617587a3a073807391439043a072607287a175a15471a37153714371a27170317621) = box27686_29_gram1894_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x8621618086b996b860a898b686a5a6759675617597838573827381738073a6719541762182a021a032709830617587a3a073807391439043a072607287a175a15471a37153714371a27170317621 box27686_29_gram1894_run0_eq (box27686_29_gram1894_run32_eq)

def box27686_29_gram1894 : Tree 12 := .close 39 0x8621618086b996b860a898b686a5a6759675617597838573827381738073a6719541762182a021a032709830617587a3a073807391439043a072607287a175a15471a37153714371a27170317621
private theorem box27686_29_gram1894_checked : box27686_29_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1892_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1894_run (by decide +kernel)

def box27686_29_gram1892 : Tree 12 := .split 23 0x21a0a27121a0a27121a061a56175a65376536352527363725371a2714051a0737653637275a154a150a1a471a371 1 7 (-34842497851675) box27686_29_gram1893 box27686_29_gram1894
private theorem box27686_29_gram1892_checked : box27686_29_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1890_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1892_run box27686_29_gram1892_left_eq box27686_29_gram1892_right_eq box27686_29_gram1893_checked box27686_29_gram1894_checked

def box27686_29_gram1890 : Tree 12 := .split 14 0x765363727653637276533270a273217350736372a072607253717031 1 10 (91202914284630) box27686_29_gram1891 box27686_29_gram1892
private theorem box27686_29_gram1890_checked : box27686_29_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1886_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1890_run box27686_29_gram1890_left_eq box27686_29_gram1890_right_eq box27686_29_gram1891_checked box27686_29_gram1892_checked

def box27686_29_gram1886 : Tree 12 := .split 1 0x75a1 3 7 (97735383607242) box27686_29_gram1887 box27686_29_gram1890
theorem box27686_29_gram1886_checked : box27686_29_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1874_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1886_run box27686_29_gram1886_left_eq box27686_29_gram1886_right_eq box27686_29_gram1887_checked box27686_29_gram1890_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

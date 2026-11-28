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
private def box27686_28_gram1823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1805_right.bind (run row27686Orientation.signs 9 0x321021303210213032102130807332717031))).map Grid.toRows)
private def box27686_28_gram1823_run0 : Option (Grid 12) := box27686_28_gram1823_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1823_run0_eq : (box27686_28_gram1805_right.bind (run row27686Orientation.signs 9 0x321021303210213032102130807332717031)) = box27686_28_gram1823_run0 := by decide +kernel

private theorem box27686_28_gram1823_run : box27686_28_gram1805_right.bind (run row27686Orientation.signs 9 0x321021303210213032102130807332717031) = box27686_28_gram1823_run0 :=
  box27686_28_gram1823_run0_eq

private def box27686_28_gram1823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1823_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram1823_left : Option (Grid 12) := box27686_28_gram1823_leftRows.map Grid.ofRows
private theorem box27686_28_gram1823_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1823_run0 0 0 1 10 (107688636678228) false = box27686_28_gram1823_left := by decide +kernel

private def box27686_28_gram1823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1823_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram1823_right : Option (Grid 12) := box27686_28_gram1823_rightRows.map Grid.ofRows
private theorem box27686_28_gram1823_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1823_run0 0 0 1 10 (107688636678228) true = box27686_28_gram1823_right := by decide +kernel

private def box27686_28_gram1824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1823_left.bind (run row27686Orientation.signs 9 0x87a282a1a94182a0a073a471a371a271a051))).map Grid.toRows)
private def box27686_28_gram1824_run0 : Option (Grid 12) := box27686_28_gram1824_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1824_run0_eq : (box27686_28_gram1823_left.bind (run row27686Orientation.signs 9 0x87a282a1a94182a0a073a471a371a271a051)) = box27686_28_gram1824_run0 := by decide +kernel

private theorem box27686_28_gram1824_run : box27686_28_gram1823_left.bind (run row27686Orientation.signs 9 0x87a282a1a94182a0a073a471a371a271a051) = box27686_28_gram1824_run0 :=
  box27686_28_gram1824_run0_eq

private def box27686_28_gram1824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1824_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram1824_left : Option (Grid 12) := box27686_28_gram1824_leftRows.map Grid.ofRows
private theorem box27686_28_gram1824_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1824_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram1824_left := by decide +kernel

private def box27686_28_gram1824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1824_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram1824_right : Option (Grid 12) := box27686_28_gram1824_rightRows.map Grid.ofRows
private theorem box27686_28_gram1824_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1824_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram1824_right := by decide +kernel

private def box27686_28_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1824_left.bind (run row27686Orientation.signs 32 0x862086b996b89675978380736073984387a19571435197318621762184a082a0849021303210917497839183817380739143615287a152a15471a2715271403198a087a0a94082302130a0738073637275a1a471a3716371437132717651705175317031))).map Grid.toRows)
private def box27686_28_gram1825_run0 : Option (Grid 12) := box27686_28_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1825_run0_eq : (box27686_28_gram1824_left.bind (run row27686Orientation.signs 32 0x862086b996b89675978380736073984387a19571435197318621762184a082a0849021303210917497839183817380739143615287a152a15471a2715271403198a087a0a94082302130a0738073637275a1a471a3716371437132717651705175317031)) = box27686_28_gram1825_run0 := by decide +kernel

private def box27686_28_gram1825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1825_run0.bind (run row27686Orientation.signs 18 0x862086b996b89675978380736073984387a19571435197318621762184a082a084902130))).map Grid.toRows)
private def box27686_28_gram1825_run32 : Option (Grid 12) := box27686_28_gram1825_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1825_run32_eq : (box27686_28_gram1825_run0.bind (run row27686Orientation.signs 18 0x862086b996b89675978380736073984387a19571435197318621762184a082a084902130)) = box27686_28_gram1825_run32 := by decide +kernel

private theorem box27686_28_gram1825_run : box27686_28_gram1824_left.bind (run row27686Orientation.signs 50 0x862086b996b89675978380736073984387a19571435197318621762184a082a0849021303210917497839183817380739143615287a152a15471a2715271403198a087a0a94082302130a0738073637275a1a471a3716371437132717651705175317031) = box27686_28_gram1825_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x862086b996b89675978380736073984387a19571435197318621762184a082a0849021303210917497839183817380739143615287a152a15471a2715271403198a087a0a94082302130a0738073637275a1a471a3716371437132717651705175317031 box27686_28_gram1825_run0_eq (box27686_28_gram1825_run32_eq)

def box27686_28_gram1825 : Tree 12 := .close 50 0x862086b996b89675978380736073984387a19571435197318621762184a082a0849021303210917497839183817380739143615287a152a15471a2715271403198a087a0a94082302130a0738073637275a1a471a3716371437132717651705175317031
private theorem box27686_28_gram1825_checked : box27686_28_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1824_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1825_run (by decide +kernel)

private def box27686_28_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1824_right.bind (run row27686Orientation.signs 21 0x7653408184a084909840817387a15471403184a084908173a0738073637287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram1826_run0 : Option (Grid 12) := box27686_28_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1826_run0_eq : (box27686_28_gram1824_right.bind (run row27686Orientation.signs 21 0x7653408184a084909840817387a15471403184a084908173a0738073637287a175a1a471a37143717031)) = box27686_28_gram1826_run0 := by decide +kernel

private theorem box27686_28_gram1826_run : box27686_28_gram1824_right.bind (run row27686Orientation.signs 21 0x7653408184a084909840817387a15471403184a084908173a0738073637287a175a1a471a37143717031) = box27686_28_gram1826_run0 :=
  box27686_28_gram1826_run0_eq

private def box27686_28_gram1826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1826_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1826_left : Option (Grid 12) := box27686_28_gram1826_leftRows.map Grid.ofRows
private theorem box27686_28_gram1826_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1826_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1826_left := by decide +kernel

private def box27686_28_gram1826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1826_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1826_right : Option (Grid 12) := box27686_28_gram1826_rightRows.map Grid.ofRows
private theorem box27686_28_gram1826_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1826_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1826_right := by decide +kernel

private def box27686_28_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1826_left.bind (run row27686Orientation.signs 3 0x213032707031))).map Grid.toRows)
private def box27686_28_gram1827_run0 : Option (Grid 12) := box27686_28_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1827_run0_eq : (box27686_28_gram1826_left.bind (run row27686Orientation.signs 3 0x213032707031)) = box27686_28_gram1827_run0 := by decide +kernel

private theorem box27686_28_gram1827_run : box27686_28_gram1826_left.bind (run row27686Orientation.signs 3 0x213032707031) = box27686_28_gram1827_run0 :=
  box27686_28_gram1827_run0_eq

private def box27686_28_gram1827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1827_run0 0 0 1 10 (102052188505405) false).map Grid.toRows)
private def box27686_28_gram1827_left : Option (Grid 12) := box27686_28_gram1827_leftRows.map Grid.ofRows
private theorem box27686_28_gram1827_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1827_run0 0 0 1 10 (102052188505405) false = box27686_28_gram1827_left := by decide +kernel

private def box27686_28_gram1827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1827_run0 0 0 1 10 (102052188505405) true).map Grid.toRows)
private def box27686_28_gram1827_right : Option (Grid 12) := box27686_28_gram1827_rightRows.map Grid.ofRows
private theorem box27686_28_gram1827_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1827_run0 0 0 1 10 (102052188505405) true = box27686_28_gram1827_right := by decide +kernel

private def box27686_28_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1827_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a185a154a19571857197317621984096b861a5819391738173765340815371a621862184a082a0984091749783a0738073615287a175a152a1a471a371a271))).map Grid.toRows)
private def box27686_28_gram1828_run0 : Option (Grid 12) := box27686_28_gram1828_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1828_run0_eq : (box27686_28_gram1827_left.bind (run row27686Orientation.signs 32 0x98b69675867595749783857387a185a154a19571857197317621984096b861a5819391738173765340815371a621862184a082a0984091749783a0738073615287a175a152a1a471a371a271)) = box27686_28_gram1828_run0 := by decide +kernel

private def box27686_28_gram1828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1828_run0.bind (run row27686Orientation.signs 6 0x98b696758675957497838573))).map Grid.toRows)
private def box27686_28_gram1828_run32 : Option (Grid 12) := box27686_28_gram1828_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1828_run32_eq : (box27686_28_gram1828_run0.bind (run row27686Orientation.signs 6 0x98b696758675957497838573)) = box27686_28_gram1828_run32 := by decide +kernel

private theorem box27686_28_gram1828_run : box27686_28_gram1827_left.bind (run row27686Orientation.signs 38 0x98b69675867595749783857387a185a154a19571857197317621984096b861a5819391738173765340815371a621862184a082a0984091749783a0738073615287a175a152a1a471a371a271) = box27686_28_gram1828_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b69675867595749783857387a185a154a19571857197317621984096b861a5819391738173765340815371a621862184a082a0984091749783a0738073615287a175a152a1a471a371a271 box27686_28_gram1828_run0_eq (box27686_28_gram1828_run32_eq)

def box27686_28_gram1828 : Tree 12 := .close 38 0x98b69675867595749783857387a185a154a19571857197317621984096b861a5819391738173765340815371a621862184a082a0984091749783a0738073615287a175a152a1a471a371a271
private theorem box27686_28_gram1828_checked : box27686_28_gram1828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1827_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1828_run (by decide +kernel)

private def box27686_28_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1827_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896758675617581939783857382739571873186217621984061a5917497837653954391439043954153414031a62184a043a7615287a175a154a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_28_gram1829_run0 : Option (Grid 12) := box27686_28_gram1829_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1829_run0_eq : (box27686_28_gram1827_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896758675617581939783857382739571873186217621984061a5917497837653954391439043954153414031a62184a043a7615287a175a154a152a1a471a371a271a051)) = box27686_28_gram1829_run0 := by decide +kernel

private def box27686_28_gram1829_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1829_run0.bind (run row27686Orientation.signs 6 0x862182a086b996b896758675))).map Grid.toRows)
private def box27686_28_gram1829_run32 : Option (Grid 12) := box27686_28_gram1829_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1829_run32_eq : (box27686_28_gram1829_run0.bind (run row27686Orientation.signs 6 0x862182a086b996b896758675)) = box27686_28_gram1829_run32 := by decide +kernel

private theorem box27686_28_gram1829_run : box27686_28_gram1827_right.bind (run row27686Orientation.signs 38 0x862182a086b996b896758675617581939783857382739571873186217621984061a5917497837653954391439043954153414031a62184a043a7615287a175a154a152a1a471a371a271a051) = box27686_28_gram1829_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x862182a086b996b896758675617581939783857382739571873186217621984061a5917497837653954391439043954153414031a62184a043a7615287a175a154a152a1a471a371a271a051 box27686_28_gram1829_run0_eq (box27686_28_gram1829_run32_eq)

def box27686_28_gram1829 : Tree 12 := .close 38 0x862182a086b996b896758675617581939783857382739571873186217621984061a5917497837653954391439043954153414031a62184a043a7615287a175a154a152a1a471a371a271a051
private theorem box27686_28_gram1829_checked : box27686_28_gram1829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1827_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1829_run (by decide +kernel)

def box27686_28_gram1827 : Tree 12 := .split 3 0x213032707031 1 10 (102052188505405) box27686_28_gram1828 box27686_28_gram1829
private theorem box27686_28_gram1827_checked : box27686_28_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1826_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1827_run box27686_28_gram1827_left_eq box27686_28_gram1827_right_eq box27686_28_gram1828_checked box27686_28_gram1829_checked

private def box27686_28_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1826_right.bind (run row27686Orientation.signs 32 0x856285a1527182618541862182a02130321086b996b8967561759783867381738073635287a152a19571a2715271762198402130632032109783917381738073765390436372615287a152a14081527195415431602184a084909840213043a7978391738173a0738073765390436372a371637153714371327187317031))).map Grid.toRows)
private def box27686_28_gram1830_run0 : Option (Grid 12) := box27686_28_gram1830_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1830_run0_eq : (box27686_28_gram1826_right.bind (run row27686Orientation.signs 32 0x856285a1527182618541862182a02130321086b996b8967561759783867381738073635287a152a19571a2715271762198402130632032109783917381738073765390436372615287a152a14081527195415431602184a084909840213043a7978391738173a0738073765390436372a371637153714371327187317031)) = box27686_28_gram1830_run0 := by decide +kernel

private def box27686_28_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1830_run0.bind (run row27686Orientation.signs 31 0x856285a1527182618541862182a02130321086b996b8967561759783867381738073635287a152a19571a271527176219840213063203210978391738173))).map Grid.toRows)
private def box27686_28_gram1830_run32 : Option (Grid 12) := box27686_28_gram1830_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1830_run32_eq : (box27686_28_gram1830_run0.bind (run row27686Orientation.signs 31 0x856285a1527182618541862182a02130321086b996b8967561759783867381738073635287a152a19571a271527176219840213063203210978391738173)) = box27686_28_gram1830_run32 := by decide +kernel

private theorem box27686_28_gram1830_run : box27686_28_gram1826_right.bind (run row27686Orientation.signs 63 0x856285a1527182618541862182a02130321086b996b8967561759783867381738073635287a152a19571a2715271762198402130632032109783917381738073765390436372615287a152a14081527195415431602184a084909840213043a7978391738173a0738073765390436372a371637153714371327187317031) = box27686_28_gram1830_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x856285a1527182618541862182a02130321086b996b8967561759783867381738073635287a152a19571a2715271762198402130632032109783917381738073765390436372615287a152a14081527195415431602184a084909840213043a7978391738173a0738073765390436372a371637153714371327187317031 box27686_28_gram1830_run0_eq (box27686_28_gram1830_run32_eq)

def box27686_28_gram1830 : Tree 12 := .close 63 0x856285a1527182618541862182a02130321086b996b8967561759783867381738073635287a152a19571a2715271762198402130632032109783917381738073765390436372615287a152a14081527195415431602184a084909840213043a7978391738173a0738073765390436372a371637153714371327187317031
private theorem box27686_28_gram1830_checked : box27686_28_gram1830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1826_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1830_run (by decide +kernel)

def box27686_28_gram1826 : Tree 12 := .split 21 0x7653408184a084909840817387a15471403184a084908173a0738073637287a175a1a471a37143717031 3 7 (109169274574467) box27686_28_gram1827 box27686_28_gram1830
private theorem box27686_28_gram1826_checked : box27686_28_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1824_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1826_run box27686_28_gram1826_left_eq box27686_28_gram1826_right_eq box27686_28_gram1827_checked box27686_28_gram1830_checked

def box27686_28_gram1824 : Tree 12 := .split 9 0x87a282a1a94182a0a073a471a371a271a051 1 7 (-62104447762052) box27686_28_gram1825 box27686_28_gram1826
private theorem box27686_28_gram1824_checked : box27686_28_gram1824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1823_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1824_run box27686_28_gram1824_left_eq box27686_28_gram1824_right_eq box27686_28_gram1825_checked box27686_28_gram1826_checked

private def box27686_28_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1823_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_28_gram1831_run0 : Option (Grid 12) := box27686_28_gram1831_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1831_run0_eq : (box27686_28_gram1823_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_28_gram1831_run0 := by decide +kernel

private theorem box27686_28_gram1831_run : box27686_28_gram1823_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_28_gram1831_run0 :=
  box27686_28_gram1831_run0_eq

private def box27686_28_gram1831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1831_run0 0 0 1 7 (-62104447762052) false).map Grid.toRows)
private def box27686_28_gram1831_left : Option (Grid 12) := box27686_28_gram1831_leftRows.map Grid.ofRows
private theorem box27686_28_gram1831_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1831_run0 0 0 1 7 (-62104447762052) false = box27686_28_gram1831_left := by decide +kernel

private def box27686_28_gram1831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1831_run0 0 0 1 7 (-62104447762052) true).map Grid.toRows)
private def box27686_28_gram1831_right : Option (Grid 12) := box27686_28_gram1831_rightRows.map Grid.ofRows
private theorem box27686_28_gram1831_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1831_run0 0 0 1 7 (-62104447762052) true = box27686_28_gram1831_right := by decide +kernel

private def box27686_28_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1831_left.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617580739753984387a143518621762187a084a082a0954021303210849380736152957154715371a2715271403198a087a0a94082302130a07380735073914375a1a471a371437132717651973175317031))).map Grid.toRows)
private def box27686_28_gram1832_run0 : Option (Grid 12) := box27686_28_gram1832_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1832_run0_eq : (box27686_28_gram1831_left.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617580739753984387a143518621762187a084a082a0954021303210849380736152957154715371a2715271403198a087a0a94082302130a07380735073914375a1a471a371437132717651973175317031)) = box27686_28_gram1832_run0 := by decide +kernel

private def box27686_28_gram1832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1832_run0.bind (run row27686Orientation.signs 14 0x862182a086b996b89675617580739753984387a143518621762187a0))).map Grid.toRows)
private def box27686_28_gram1832_run32 : Option (Grid 12) := box27686_28_gram1832_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1832_run32_eq : (box27686_28_gram1832_run0.bind (run row27686Orientation.signs 14 0x862182a086b996b89675617580739753984387a143518621762187a0)) = box27686_28_gram1832_run32 := by decide +kernel

private theorem box27686_28_gram1832_run : box27686_28_gram1831_left.bind (run row27686Orientation.signs 46 0x862182a086b996b89675617580739753984387a143518621762187a084a082a0954021303210849380736152957154715371a2715271403198a087a0a94082302130a07380735073914375a1a471a371437132717651973175317031) = box27686_28_gram1832_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a086b996b89675617580739753984387a143518621762187a084a082a0954021303210849380736152957154715371a2715271403198a087a0a94082302130a07380735073914375a1a471a371437132717651973175317031 box27686_28_gram1832_run0_eq (box27686_28_gram1832_run32_eq)

def box27686_28_gram1832 : Tree 12 := .close 46 0x862182a086b996b89675617580739753984387a143518621762187a084a082a0954021303210849380736152957154715371a2715271403198a087a0a94082302130a07380735073914375a1a471a371437132717651973175317031
private theorem box27686_28_gram1832_checked : box27686_28_gram1832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1831_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1832_run (by decide +kernel)

private def box27686_28_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1831_right.bind (run row27686Orientation.signs 13 0x32709830807387a154717051403143a787a375a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram1833_run0 : Option (Grid 12) := box27686_28_gram1833_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1833_run0_eq : (box27686_28_gram1831_right.bind (run row27686Orientation.signs 13 0x32709830807387a154717051403143a787a375a1a471a3717031)) = box27686_28_gram1833_run0 := by decide +kernel

private theorem box27686_28_gram1833_run : box27686_28_gram1831_right.bind (run row27686Orientation.signs 13 0x32709830807387a154717051403143a787a375a1a471a3717031) = box27686_28_gram1833_run0 :=
  box27686_28_gram1833_run0_eq

private def box27686_28_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1833_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1833_left : Option (Grid 12) := box27686_28_gram1833_leftRows.map Grid.ofRows
private theorem box27686_28_gram1833_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1833_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1833_left := by decide +kernel

private def box27686_28_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1833_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1833_right : Option (Grid 12) := box27686_28_gram1833_rightRows.map Grid.ofRows
private theorem box27686_28_gram1833_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1833_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1833_right := by decide +kernel

private def box27686_28_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1833_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b89675617598438621762184a082a061a58073a62161a5a62161a59571a271a621213097537653954391436372615252a1a27195413270213043a784935273a073a371537170313270))).map Grid.toRows)
private def box27686_28_gram1834_run0 : Option (Grid 12) := box27686_28_gram1834_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1834_run0_eq : (box27686_28_gram1833_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b89675617598438621762184a082a061a58073a62161a5a62161a59571a271a621213097537653954391436372615252a1a27195413270213043a784935273a073a371537170313270)) = box27686_28_gram1834_run0 := by decide +kernel

private def box27686_28_gram1834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1834_run0.bind (run row27686Orientation.signs 10 0x108381a280a2826186b996b89675617598438621))).map Grid.toRows)
private def box27686_28_gram1834_run32 : Option (Grid 12) := box27686_28_gram1834_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1834_run32_eq : (box27686_28_gram1834_run0.bind (run row27686Orientation.signs 10 0x108381a280a2826186b996b89675617598438621)) = box27686_28_gram1834_run32 := by decide +kernel

private theorem box27686_28_gram1834_run : box27686_28_gram1833_left.bind (run row27686Orientation.signs 42 0x108381a280a2826186b996b89675617598438621762184a082a061a58073a62161a5a62161a59571a271a621213097537653954391436372615252a1a27195413270213043a784935273a073a371537170313270) = box27686_28_gram1834_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x108381a280a2826186b996b89675617598438621762184a082a061a58073a62161a5a62161a59571a271a621213097537653954391436372615252a1a27195413270213043a784935273a073a371537170313270 box27686_28_gram1834_run0_eq (box27686_28_gram1834_run32_eq)

def box27686_28_gram1834 : Tree 12 := .close 42 0x108381a280a2826186b996b89675617598438621762184a082a061a58073a62161a5a62161a59571a271a621213097537653954391436372615252a1a27195413270213043a784935273a073a371537170313270
private theorem box27686_28_gram1834_checked : box27686_28_gram1834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1833_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1834_run (by decide +kernel)

private def box27686_28_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1833_right.bind (run row27686Orientation.signs 32 0x5182856281628261862182a086b996b89675617585938193975398439571a271527195418621762184a082a08490213043a7765391438043615252a1a2715271a4515431403184a084903270213043a7a07380736372a3715371327175317031))).map Grid.toRows)
private def box27686_28_gram1835_run0 : Option (Grid 12) := box27686_28_gram1835_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1835_run0_eq : (box27686_28_gram1833_right.bind (run row27686Orientation.signs 32 0x5182856281628261862182a086b996b89675617585938193975398439571a271527195418621762184a082a08490213043a7765391438043615252a1a2715271a4515431403184a084903270213043a7a07380736372a3715371327175317031)) = box27686_28_gram1835_run0 := by decide +kernel

private def box27686_28_gram1835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1835_run0.bind (run row27686Orientation.signs 16 0x5182856281628261862182a086b996b89675617585938193975398439571a271))).map Grid.toRows)
private def box27686_28_gram1835_run32 : Option (Grid 12) := box27686_28_gram1835_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1835_run32_eq : (box27686_28_gram1835_run0.bind (run row27686Orientation.signs 16 0x5182856281628261862182a086b996b89675617585938193975398439571a271)) = box27686_28_gram1835_run32 := by decide +kernel

private theorem box27686_28_gram1835_run : box27686_28_gram1833_right.bind (run row27686Orientation.signs 48 0x5182856281628261862182a086b996b89675617585938193975398439571a271527195418621762184a082a08490213043a7765391438043615252a1a2715271a4515431403184a084903270213043a7a07380736372a3715371327175317031) = box27686_28_gram1835_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x5182856281628261862182a086b996b89675617585938193975398439571a271527195418621762184a082a08490213043a7765391438043615252a1a2715271a4515431403184a084903270213043a7a07380736372a3715371327175317031 box27686_28_gram1835_run0_eq (box27686_28_gram1835_run32_eq)

def box27686_28_gram1835 : Tree 12 := .close 48 0x5182856281628261862182a086b996b89675617585938193975398439571a271527195418621762184a082a08490213043a7765391438043615252a1a2715271a4515431403184a084903270213043a7a07380736372a3715371327175317031
private theorem box27686_28_gram1835_checked : box27686_28_gram1835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1833_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1835_run (by decide +kernel)

def box27686_28_gram1833 : Tree 12 := .split 13 0x32709830807387a154717051403143a787a375a1a471a3717031 3 7 (109169274574467) box27686_28_gram1834 box27686_28_gram1835
private theorem box27686_28_gram1833_checked : box27686_28_gram1833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1831_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1833_run box27686_28_gram1833_left_eq box27686_28_gram1833_right_eq box27686_28_gram1834_checked box27686_28_gram1835_checked

def box27686_28_gram1831 : Tree 12 := .split 1 0xa051 1 7 (-62104447762052) box27686_28_gram1832 box27686_28_gram1833
private theorem box27686_28_gram1831_checked : box27686_28_gram1831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1823_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1831_run box27686_28_gram1831_left_eq box27686_28_gram1831_right_eq box27686_28_gram1832_checked box27686_28_gram1833_checked

def box27686_28_gram1823 : Tree 12 := .split 9 0x321021303210213032102130807332717031 1 10 (107688636678228) box27686_28_gram1824 box27686_28_gram1831
theorem box27686_28_gram1823_checked : box27686_28_gram1823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1805_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1823_run box27686_28_gram1823_left_eq box27686_28_gram1823_right_eq box27686_28_gram1824_checked box27686_28_gram1831_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

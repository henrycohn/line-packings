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
private theorem box27686_29_gram1835_run : box27686_29_gram1819_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1819_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1819_right

private def box27686_29_gram1835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1819_right 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1835_left : Option (Grid 12) := box27686_29_gram1835_leftRows.map Grid.ofRows
private theorem box27686_29_gram1835_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1819_right 0 0 1 7 (-40357871039510) false = box27686_29_gram1835_left := by decide +kernel

private def box27686_29_gram1835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1819_right 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1835_right : Option (Grid 12) := box27686_29_gram1835_rightRows.map Grid.ofRows
private theorem box27686_29_gram1835_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1819_right 0 0 1 7 (-40357871039510) true = box27686_29_gram1835_right := by decide +kernel

private def box27686_29_gram1836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1835_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651))).map Grid.toRows)
private def box27686_29_gram1836_run0 : Option (Grid 12) := box27686_29_gram1836_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1836_run0_eq : (box27686_29_gram1835_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651)) = box27686_29_gram1836_run0 := by decide +kernel

private theorem box27686_29_gram1836_run : box27686_29_gram1835_left.bind (run row27686Orientation.signs 5 0x43a775a1a471a3717651) = box27686_29_gram1836_run0 :=
  box27686_29_gram1836_run0_eq

private def box27686_29_gram1836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1836_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1836_left : Option (Grid 12) := box27686_29_gram1836_leftRows.map Grid.ofRows
private theorem box27686_29_gram1836_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1836_run0 0 0 3 7 (85988642750899) false = box27686_29_gram1836_left := by decide +kernel

private def box27686_29_gram1836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1836_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1836_right : Option (Grid 12) := box27686_29_gram1836_rightRows.map Grid.ofRows
private theorem box27686_29_gram1836_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1836_run0 0 0 3 7 (85988642750899) true = box27686_29_gram1836_right := by decide +kernel

private def box27686_29_gram1837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1836_left.bind (run row27686Orientation.signs 15 0x984084a084932173807363724031327087a3a073a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram1837_run0 : Option (Grid 12) := box27686_29_gram1837_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1837_run0_eq : (box27686_29_gram1836_left.bind (run row27686Orientation.signs 15 0x984084a084932173807363724031327087a3a073a072a371537143717031)) = box27686_29_gram1837_run0 := by decide +kernel

private theorem box27686_29_gram1837_run : box27686_29_gram1836_left.bind (run row27686Orientation.signs 15 0x984084a084932173807363724031327087a3a073a072a371537143717031) = box27686_29_gram1837_run0 :=
  box27686_29_gram1837_run0_eq

private def box27686_29_gram1837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1837_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1837_left : Option (Grid 12) := box27686_29_gram1837_leftRows.map Grid.ofRows
private theorem box27686_29_gram1837_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1837_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1837_left := by decide +kernel

private def box27686_29_gram1837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1837_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1837_right : Option (Grid 12) := box27686_29_gram1837_rightRows.map Grid.ofRows
private theorem box27686_29_gram1837_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1837_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1837_right := by decide +kernel

private def box27686_29_gram1838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1837_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617596718671762196b8617598a39753954186217621a94061a5819397838273a65376539143635287a3527375a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram1838_run0 : Option (Grid 12) := box27686_29_gram1838_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1838_run0_eq : (box27686_29_gram1837_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617596718671762196b8617598a39753954186217621a94061a5819397838273a65376539143635287a3527375a154a182a1a471a371)) = box27686_29_gram1838_run0 := by decide +kernel

private theorem box27686_29_gram1838_run : box27686_29_gram1837_left.bind (run row27686Orientation.signs 32 0x826186b996b898b69675617596718671762196b8617598a39753954186217621a94061a5819397838273a65376539143635287a3527375a154a182a1a471a371) = box27686_29_gram1838_run0 :=
  box27686_29_gram1838_run0_eq

def box27686_29_gram1838 : Tree 12 := .close 32 0x826186b996b898b69675617596718671762196b8617598a39753954186217621a94061a5819397838273a65376539143635287a3527375a154a182a1a471a371
private theorem box27686_29_gram1838_checked : box27686_29_gram1838.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1837_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1838_run (by decide +kernel)

private def box27686_29_gram1839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1837_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758621762196b8617598a39753954186217621a94061a5819397838273a6537653914363525371403143a75273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram1839_run0 : Option (Grid 12) := box27686_29_gram1839_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1839_run0_eq : (box27686_29_gram1837_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758621762196b8617598a39753954186217621a94061a5819397838273a6537653914363525371403143a75273a07375a154a182a1a471a371)) = box27686_29_gram1839_run0 := by decide +kernel

private def box27686_29_gram1839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1839_run0.bind (run row27686Orientation.signs 2 0x826186b9))).map Grid.toRows)
private def box27686_29_gram1839_run32 : Option (Grid 12) := box27686_29_gram1839_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1839_run32_eq : (box27686_29_gram1839_run0.bind (run row27686Orientation.signs 2 0x826186b9)) = box27686_29_gram1839_run32 := by decide +kernel

private theorem box27686_29_gram1839_run : box27686_29_gram1837_right.bind (run row27686Orientation.signs 34 0x826186b996b898b6967561758621762196b8617598a39753954186217621a94061a5819397838273a6537653914363525371403143a75273a07375a154a182a1a471a371) = box27686_29_gram1839_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x826186b996b898b6967561758621762196b8617598a39753954186217621a94061a5819397838273a6537653914363525371403143a75273a07375a154a182a1a471a371 box27686_29_gram1839_run0_eq (box27686_29_gram1839_run32_eq)

def box27686_29_gram1839 : Tree 12 := .close 34 0x826186b996b898b6967561758621762196b8617598a39753954186217621a94061a5819397838273a6537653914363525371403143a75273a07375a154a182a1a471a371
private theorem box27686_29_gram1839_checked : box27686_29_gram1839.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1837_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1839_run (by decide +kernel)

def box27686_29_gram1837 : Tree 12 := .split 15 0x984084a084932173807363724031327087a3a073a072a371537143717031 1 10 (113703201419464) box27686_29_gram1838 box27686_29_gram1839
private theorem box27686_29_gram1837_checked : box27686_29_gram1837.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1836_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1837_run box27686_29_gram1837_left_eq box27686_29_gram1837_right_eq box27686_29_gram1838_checked box27686_29_gram1839_checked

private def box27686_29_gram1840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1836_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram1840_run0 : Option (Grid 12) := box27686_29_gram1840_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1840_run0_eq : (box27686_29_gram1836_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031)) = box27686_29_gram1840_run0 := by decide +kernel

private theorem box27686_29_gram1840_run : box27686_29_gram1836_right.bind (run row27686Orientation.signs 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031) = box27686_29_gram1840_run0 :=
  box27686_29_gram1840_run0_eq

private def box27686_29_gram1840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1840_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1840_left : Option (Grid 12) := box27686_29_gram1840_leftRows.map Grid.ofRows
private theorem box27686_29_gram1840_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1840_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1840_left := by decide +kernel

private def box27686_29_gram1840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1840_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1840_right : Option (Grid 12) := box27686_29_gram1840_rightRows.map Grid.ofRows
private theorem box27686_29_gram1840_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1840_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1840_right := by decide +kernel

private def box27686_29_gram1841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1840_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617586717621617598a39753957195417621a94061a5819397838273a653765391436352537143a787a3527375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1841_run0 : Option (Grid 12) := box27686_29_gram1841_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1841_run0_eq : (box27686_29_gram1840_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617586717621617598a39753957195417621a94061a5819397838273a653765391436352537143a787a3527375a154a1a471a371)) = box27686_29_gram1841_run0 := by decide +kernel

private theorem box27686_29_gram1841_run : box27686_29_gram1840_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617586717621617598a39753957195417621a94061a5819397838273a653765391436352537143a787a3527375a154a1a471a371) = box27686_29_gram1841_run0 :=
  box27686_29_gram1841_run0_eq

def box27686_29_gram1841 : Tree 12 := .close 32 0x81628132826186b996b89675617586717621617598a39753957195417621a94061a5819397838273a653765391436352537143a787a3527375a154a1a471a371
private theorem box27686_29_gram1841_checked : box27686_29_gram1841.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1840_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1841_run (by decide +kernel)

private def box27686_29_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1840_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617595718621762121a0617598a39753a051954150317621a94061a58193978382735073a653765391436352537143a787a3a2735273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram1842_run0 : Option (Grid 12) := box27686_29_gram1842_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1842_run0_eq : (box27686_29_gram1840_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b89675617595718621762121a0617598a39753a051954150317621a94061a58193978382735073a653765391436352537143a787a3a2735273a07375a154a182a1a471a371)) = box27686_29_gram1842_run0 := by decide +kernel

private def box27686_29_gram1842_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1842_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b896756175))).map Grid.toRows)
private def box27686_29_gram1842_run32 : Option (Grid 12) := box27686_29_gram1842_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1842_run32_eq : (box27686_29_gram1842_run0.bind (run row27686Orientation.signs 7 0x81628132826186b996b896756175)) = box27686_29_gram1842_run32 := by decide +kernel

private theorem box27686_29_gram1842_run : box27686_29_gram1840_right.bind (run row27686Orientation.signs 39 0x81628132826186b996b89675617595718621762121a0617598a39753a051954150317621a94061a58193978382735073a653765391436352537143a787a3a2735273a07375a154a182a1a471a371) = box27686_29_gram1842_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x81628132826186b996b89675617595718621762121a0617598a39753a051954150317621a94061a58193978382735073a653765391436352537143a787a3a2735273a07375a154a182a1a471a371 box27686_29_gram1842_run0_eq (box27686_29_gram1842_run32_eq)

def box27686_29_gram1842 : Tree 12 := .close 39 0x81628132826186b996b89675617595718621762121a0617598a39753a051954150317621a94061a58193978382735073a653765391436352537143a787a3a2735273a07375a154a182a1a471a371
private theorem box27686_29_gram1842_checked : box27686_29_gram1842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1840_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1842_run (by decide +kernel)

def box27686_29_gram1840 : Tree 12 := .split 17 0x637276536372984084a0217380734031327087a38493a073a072a371537143717031 1 10 (113703201419464) box27686_29_gram1841 box27686_29_gram1842
private theorem box27686_29_gram1840_checked : box27686_29_gram1840.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1836_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1840_run box27686_29_gram1840_left_eq box27686_29_gram1840_right_eq box27686_29_gram1841_checked box27686_29_gram1842_checked

def box27686_29_gram1836 : Tree 12 := .split 5 0x43a775a1a471a3717651 3 7 (85988642750899) box27686_29_gram1837 box27686_29_gram1840
private theorem box27686_29_gram1836_checked : box27686_29_gram1836.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1835_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1836_run box27686_29_gram1836_left_eq box27686_29_gram1836_right_eq box27686_29_gram1837_checked box27686_29_gram1840_checked

private def box27686_29_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1835_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_29_gram1843_run0 : Option (Grid 12) := box27686_29_gram1843_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1843_run0_eq : (box27686_29_gram1835_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_29_gram1843_run0 := by decide +kernel

private theorem box27686_29_gram1843_run : box27686_29_gram1835_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_29_gram1843_run0 :=
  box27686_29_gram1843_run0_eq

private def box27686_29_gram1843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1843_run0 0 0 3 7 (85988642750899) false).map Grid.toRows)
private def box27686_29_gram1843_left : Option (Grid 12) := box27686_29_gram1843_leftRows.map Grid.ofRows
private theorem box27686_29_gram1843_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1843_run0 0 0 3 7 (85988642750899) false = box27686_29_gram1843_left := by decide +kernel

private def box27686_29_gram1843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1843_run0 0 0 3 7 (85988642750899) true).map Grid.toRows)
private def box27686_29_gram1843_right : Option (Grid 12) := box27686_29_gram1843_rightRows.map Grid.ofRows
private theorem box27686_29_gram1843_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1843_run0 0 0 3 7 (85988642750899) true = box27686_29_gram1843_right := by decide +kernel

private def box27686_29_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1843_left.bind (run row27686Orientation.signs 15 0x8173635287a15273817321733270632087a3a0726072a371537170313270))).map Grid.toRows)
private def box27686_29_gram1844_run0 : Option (Grid 12) := box27686_29_gram1844_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1844_run0_eq : (box27686_29_gram1843_left.bind (run row27686Orientation.signs 15 0x8173635287a15273817321733270632087a3a0726072a371537170313270)) = box27686_29_gram1844_run0 := by decide +kernel

private theorem box27686_29_gram1844_run : box27686_29_gram1843_left.bind (run row27686Orientation.signs 15 0x8173635287a15273817321733270632087a3a0726072a371537170313270) = box27686_29_gram1844_run0 :=
  box27686_29_gram1844_run0_eq

private def box27686_29_gram1844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1844_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1844_left : Option (Grid 12) := box27686_29_gram1844_leftRows.map Grid.ofRows
private theorem box27686_29_gram1844_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1844_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1844_left := by decide +kernel

private def box27686_29_gram1844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1844_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1844_right : Option (Grid 12) := box27686_29_gram1844_rightRows.map Grid.ofRows
private theorem box27686_29_gram1844_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1844_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1844_right := by decide +kernel

private def box27686_29_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1844_left.bind (run row27686Orientation.signs 32 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a743a761a587a381735073a653765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1845_run0 : Option (Grid 12) := box27686_29_gram1845_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1845_run0_eq : (box27686_29_gram1844_left.bind (run row27686Orientation.signs 32 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a743a761a587a381735073a653765387a175a154a150a1a471a371)) = box27686_29_gram1845_run0 := by decide +kernel

private def box27686_29_gram1845_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1845_run0.bind (run row27686Orientation.signs 32 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b86175817380739753))).map Grid.toRows)
private def box27686_29_gram1845_run32 : Option (Grid 12) := box27686_29_gram1845_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1845_run32_eq : (box27686_29_gram1845_run0.bind (run row27686Orientation.signs 32 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b86175817380739753)) = box27686_29_gram1845_run32 := by decide +kernel

private def box27686_29_gram1845_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1845_run32.bind (run row27686Orientation.signs 1 0x8064))).map Grid.toRows)
private def box27686_29_gram1845_run64 : Option (Grid 12) := box27686_29_gram1845_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1845_run64_eq : (box27686_29_gram1845_run32.bind (run row27686Orientation.signs 1 0x8064)) = box27686_29_gram1845_run64 := by decide +kernel

private theorem box27686_29_gram1845_run : box27686_29_gram1844_left.bind (run row27686Orientation.signs 65 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a743a761a587a381735073a653765387a175a154a150a1a471a371) = box27686_29_gram1845_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a743a761a587a381735073a653765387a175a154a150a1a471a371 box27686_29_gram1845_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b86175817380739753 box27686_29_gram1845_run32_eq (box27686_29_gram1845_run64_eq))

def box27686_29_gram1845 : Tree 12 := .close 65 0x806464939683807370826082637280726072768164818261762186b996b898b696756175978382738173807387a18671647163717621984096b8617581738073975387a184a18671405195415031762198406175817380735073914387a184a153714051762184a743a761a587a381735073a653765387a175a154a150a1a471a371
private theorem box27686_29_gram1845_checked : box27686_29_gram1845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1844_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1845_run (by decide +kernel)

private def box27686_29_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1844_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175867176219840974096b8617521738073975384a18671405195415031762132a098406175a27381732173914384a153714031762132a084a743a761a587a3a2738173a07380735073a653765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1846_run0 : Option (Grid 12) := box27686_29_gram1846_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1846_run0_eq : (box27686_29_gram1844_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175867176219840974096b8617521738073975384a18671405195415031762132a098406175a27381732173914384a153714031762132a084a743a761a587a3a2738173a07380735073a653765387a175a154a1a471a371)) = box27686_29_gram1846_run0 := by decide +kernel

private def box27686_29_gram1846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1846_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b898b696756175867176219840974096b8617521738073975384a18671))).map Grid.toRows)
private def box27686_29_gram1846_run32 : Option (Grid 12) := box27686_29_gram1846_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1846_run32_eq : (box27686_29_gram1846_run0.bind (run row27686Orientation.signs 19 0x70627681608186b996b898b696756175867176219840974096b8617521738073975384a18671)) = box27686_29_gram1846_run32 := by decide +kernel

private theorem box27686_29_gram1846_run : box27686_29_gram1844_right.bind (run row27686Orientation.signs 51 0x70627681608186b996b898b696756175867176219840974096b8617521738073975384a18671405195415031762132a098406175a27381732173914384a153714031762132a084a743a761a587a3a2738173a07380735073a653765387a175a154a1a471a371) = box27686_29_gram1846_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x70627681608186b996b898b696756175867176219840974096b8617521738073975384a18671405195415031762132a098406175a27381732173914384a153714031762132a084a743a761a587a3a2738173a07380735073a653765387a175a154a1a471a371 box27686_29_gram1846_run0_eq (box27686_29_gram1846_run32_eq)

def box27686_29_gram1846 : Tree 12 := .close 51 0x70627681608186b996b898b696756175867176219840974096b8617521738073975384a18671405195415031762132a098406175a27381732173914384a153714031762132a084a743a761a587a3a2738173a07380735073a653765387a175a154a1a471a371
private theorem box27686_29_gram1846_checked : box27686_29_gram1846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1844_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1846_run (by decide +kernel)

def box27686_29_gram1844 : Tree 12 := .split 15 0x8173635287a15273817321733270632087a3a0726072a371537170313270 1 10 (113703201419464) box27686_29_gram1845 box27686_29_gram1846
private theorem box27686_29_gram1844_checked : box27686_29_gram1844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1843_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1844_run box27686_29_gram1844_left_eq box27686_29_gram1844_right_eq box27686_29_gram1845_checked box27686_29_gram1846_checked

private def box27686_29_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1843_right.bind (run row27686Orientation.signs 11 0x21733270632084a787a3a0726072a371537170313270))).map Grid.toRows)
private def box27686_29_gram1847_run0 : Option (Grid 12) := box27686_29_gram1847_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1847_run0_eq : (box27686_29_gram1843_right.bind (run row27686Orientation.signs 11 0x21733270632084a787a3a0726072a371537170313270)) = box27686_29_gram1847_run0 := by decide +kernel

private theorem box27686_29_gram1847_run : box27686_29_gram1843_right.bind (run row27686Orientation.signs 11 0x21733270632084a787a3a0726072a371537170313270) = box27686_29_gram1847_run0 :=
  box27686_29_gram1847_run0_eq

private def box27686_29_gram1847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1847_run0 0 0 1 10 (113703201419464) false).map Grid.toRows)
private def box27686_29_gram1847_left : Option (Grid 12) := box27686_29_gram1847_leftRows.map Grid.ofRows
private theorem box27686_29_gram1847_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1847_run0 0 0 1 10 (113703201419464) false = box27686_29_gram1847_left := by decide +kernel

private def box27686_29_gram1847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1847_run0 0 0 1 10 (113703201419464) true).map Grid.toRows)
private def box27686_29_gram1847_right : Option (Grid 12) := box27686_29_gram1847_rightRows.map Grid.ofRows
private theorem box27686_29_gram1847_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1847_run0 0 0 1 10 (113703201419464) true = box27686_29_gram1847_right := by decide +kernel

private def box27686_29_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1847_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b8617584a1867176219840974061758173975387a1405195415031762184a061a581738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1848_run0 : Option (Grid 12) := box27686_29_gram1848_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1848_run0_eq : (box27686_29_gram1847_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621984096b8617584a1867176219840974061758173975387a1405195415031762184a061a581738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371)) = box27686_29_gram1848_run0 := by decide +kernel

private def box27686_29_gram1848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1848_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b66175967186717621984096b8617584a1))).map Grid.toRows)
private def box27686_29_gram1848_run32 : Option (Grid 12) := box27686_29_gram1848_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1848_run32_eq : (box27686_29_gram1848_run0.bind (run row27686Orientation.signs 14 0x70627681608186b996b898b66175967186717621984096b8617584a1)) = box27686_29_gram1848_run32 := by decide +kernel

private theorem box27686_29_gram1848_run : box27686_29_gram1847_left.bind (run row27686Orientation.signs 46 0x70627681608186b996b898b66175967186717621984096b8617584a1867176219840974061758173975387a1405195415031762184a061a581738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371) = box27686_29_gram1848_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x70627681608186b996b898b66175967186717621984096b8617584a1867176219840974061758173975387a1405195415031762184a061a581738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371 box27686_29_gram1848_run0_eq (box27686_29_gram1848_run32_eq)

def box27686_29_gram1848 : Tree 12 := .close 46 0x70627681608186b996b898b66175967186717621984096b8617584a1867176219840974061758173975387a1405195415031762184a061a581738073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371
private theorem box27686_29_gram1848_checked : box27686_29_gram1848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1847_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1848_run (by decide +kernel)

private def box27686_29_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1847_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984086b996b898b6967561758671762184a0984097406175817321738073975387a1405195415031762184a032a021a761a5a6537653914363525371405143a787a3a27352738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1849_run0 : Option (Grid 12) := box27686_29_gram1849_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1849_run0_eq : (box27686_29_gram1847_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984086b996b898b6967561758671762184a0984097406175817321738073975387a1405195415031762184a032a021a761a5a6537653914363525371405143a787a3a27352738173a0738073507387a175a154a150a1a471a371)) = box27686_29_gram1849_run0 := by decide +kernel

private def box27686_29_gram1849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1849_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967186717621984086b996b898b6967561758671762184a09840974061758173))).map Grid.toRows)
private def box27686_29_gram1849_run32 : Option (Grid 12) := box27686_29_gram1849_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1849_run32_eq : (box27686_29_gram1849_run0.bind (run row27686Orientation.signs 19 0x86b996b898b6967186717621984086b996b898b6967561758671762184a09840974061758173)) = box27686_29_gram1849_run32 := by decide +kernel

private theorem box27686_29_gram1849_run : box27686_29_gram1847_right.bind (run row27686Orientation.signs 51 0x86b996b898b6967186717621984086b996b898b6967561758671762184a0984097406175817321738073975387a1405195415031762184a032a021a761a5a6537653914363525371405143a787a3a27352738173a0738073507387a175a154a150a1a471a371) = box27686_29_gram1849_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x86b996b898b6967186717621984086b996b898b6967561758671762184a0984097406175817321738073975387a1405195415031762184a032a021a761a5a6537653914363525371405143a787a3a27352738173a0738073507387a175a154a150a1a471a371 box27686_29_gram1849_run0_eq (box27686_29_gram1849_run32_eq)

def box27686_29_gram1849 : Tree 12 := .close 51 0x86b996b898b6967186717621984086b996b898b6967561758671762184a0984097406175817321738073975387a1405195415031762184a032a021a761a5a6537653914363525371405143a787a3a27352738173a0738073507387a175a154a150a1a471a371
private theorem box27686_29_gram1849_checked : box27686_29_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1847_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1849_run (by decide +kernel)

def box27686_29_gram1847 : Tree 12 := .split 11 0x21733270632084a787a3a0726072a371537170313270 1 10 (113703201419464) box27686_29_gram1848 box27686_29_gram1849
private theorem box27686_29_gram1847_checked : box27686_29_gram1847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1843_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1847_run box27686_29_gram1847_left_eq box27686_29_gram1847_right_eq box27686_29_gram1848_checked box27686_29_gram1849_checked

def box27686_29_gram1843 : Tree 12 := .split 2 0x75a17031 3 7 (85988642750899) box27686_29_gram1844 box27686_29_gram1847
private theorem box27686_29_gram1843_checked : box27686_29_gram1843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1835_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1843_run box27686_29_gram1843_left_eq box27686_29_gram1843_right_eq box27686_29_gram1844_checked box27686_29_gram1847_checked

def box27686_29_gram1835 : Tree 12 := .split 0 0x0 1 7 (-40357871039510) box27686_29_gram1836 box27686_29_gram1843
theorem box27686_29_gram1835_checked : box27686_29_gram1835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1819_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1835_run box27686_29_gram1835_left_eq box27686_29_gram1835_right_eq box27686_29_gram1836_checked box27686_29_gram1843_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

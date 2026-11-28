module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1841_left.bind (run row27686Orientation.signs 5 0xa941954175a154a1a471))).map Grid.toRows)
private def box27686_26_gram1842_run0 : Option (Grid 12) := box27686_26_gram1842_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1842_run0_eq : (box27686_26_gram1841_left.bind (run row27686Orientation.signs 5 0xa941954175a154a1a471)) = box27686_26_gram1842_run0 := by decide +kernel

private theorem box27686_26_gram1842_run : box27686_26_gram1841_left.bind (run row27686Orientation.signs 5 0xa941954175a154a1a471) = box27686_26_gram1842_run0 :=
  box27686_26_gram1842_run0_eq

private def box27686_26_gram1842_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1842_run0 0 0 3 7 (55482367131839) false).map Grid.toRows)
private def box27686_26_gram1842_left : Option (Grid 12) := box27686_26_gram1842_leftRows.map Grid.ofRows
private theorem box27686_26_gram1842_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1842_run0 0 0 3 7 (55482367131839) false = box27686_26_gram1842_left := by decide +kernel

private def box27686_26_gram1842_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1842_run0 0 0 3 7 (55482367131839) true).map Grid.toRows)
private def box27686_26_gram1842_right : Option (Grid 12) := box27686_26_gram1842_rightRows.map Grid.ofRows
private theorem box27686_26_gram1842_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1842_run0 0 0 3 7 (55482367131839) true = box27686_26_gram1842_right := by decide +kernel

private def box27686_26_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1842_left.bind (run row27686Orientation.signs 4 0x4031507343717031))).map Grid.toRows)
private def box27686_26_gram1843_run0 : Option (Grid 12) := box27686_26_gram1843_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1843_run0_eq : (box27686_26_gram1842_left.bind (run row27686Orientation.signs 4 0x4031507343717031)) = box27686_26_gram1843_run0 := by decide +kernel

private theorem box27686_26_gram1843_run : box27686_26_gram1842_left.bind (run row27686Orientation.signs 4 0x4031507343717031) = box27686_26_gram1843_run0 :=
  box27686_26_gram1843_run0_eq

private def box27686_26_gram1843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1843_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1843_left : Option (Grid 12) := box27686_26_gram1843_leftRows.map Grid.ofRows
private theorem box27686_26_gram1843_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1843_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1843_left := by decide +kernel

private def box27686_26_gram1843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1843_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1843_right : Option (Grid 12) := box27686_26_gram1843_rightRows.map Grid.ofRows
private theorem box27686_26_gram1843_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1843_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1843_right := by decide +kernel

private def box27686_26_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1843_left.bind (run row27686Orientation.signs 27 0x981091749783807387a181939173917497a3a983a341a49098408493a98398a084a098408493807384a787a3a073a341a940a471a051))).map Grid.toRows)
private def box27686_26_gram1844_run0 : Option (Grid 12) := box27686_26_gram1844_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1844_run0_eq : (box27686_26_gram1843_left.bind (run row27686Orientation.signs 27 0x981091749783807387a181939173917497a3a983a341a49098408493a98398a084a098408493807384a787a3a073a341a940a471a051)) = box27686_26_gram1844_run0 := by decide +kernel

private theorem box27686_26_gram1844_run : box27686_26_gram1843_left.bind (run row27686Orientation.signs 27 0x981091749783807387a181939173917497a3a983a341a49098408493a98398a084a098408493807384a787a3a073a341a940a471a051) = box27686_26_gram1844_run0 :=
  box27686_26_gram1844_run0_eq

def box27686_26_gram1844 : Tree 12 := .close 27 0x981091749783807387a181939173917497a3a983a341a49098408493a98398a084a098408493807384a787a3a073a341a940a471a051
private theorem box27686_26_gram1844_checked : box27686_26_gram1844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1843_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1844_run (by decide +kernel)

private def box27686_26_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1843_right.bind (run row27686Orientation.signs 7 0x98a387a39173a341a940a471a051))).map Grid.toRows)
private def box27686_26_gram1845_run0 : Option (Grid 12) := box27686_26_gram1845_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1845_run0_eq : (box27686_26_gram1843_right.bind (run row27686Orientation.signs 7 0x98a387a39173a341a940a471a051)) = box27686_26_gram1845_run0 := by decide +kernel

private theorem box27686_26_gram1845_run : box27686_26_gram1843_right.bind (run row27686Orientation.signs 7 0x98a387a39173a341a940a471a051) = box27686_26_gram1845_run0 :=
  box27686_26_gram1845_run0_eq

private def box27686_26_gram1845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1845_run0 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1845_left : Option (Grid 12) := box27686_26_gram1845_leftRows.map Grid.ofRows
private theorem box27686_26_gram1845_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1845_run0 0 0 1 7 (-106530594058021) false = box27686_26_gram1845_left := by decide +kernel

private def box27686_26_gram1845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1845_run0 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1845_right : Option (Grid 12) := box27686_26_gram1845_rightRows.map Grid.ofRows
private theorem box27686_26_gram1845_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1845_run0 0 0 1 7 (-106530594058021) true = box27686_26_gram1845_right := by decide +kernel

private def box27686_26_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1845_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031))).map Grid.toRows)
private def box27686_26_gram1846_run0 : Option (Grid 12) := box27686_26_gram1846_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1846_run0_eq : (box27686_26_gram1845_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031)) = box27686_26_gram1846_run0 := by decide +kernel

private theorem box27686_26_gram1846_run : box27686_26_gram1845_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031) = box27686_26_gram1846_run0 :=
  box27686_26_gram1846_run0_eq

def box27686_26_gram1846 : Tree 12 := .close 14 0xa09490a3a983a34198a0a940984084a78493a0738073a47143717031
private theorem box27686_26_gram1846_checked : box27686_26_gram1846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1845_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1846_run (by decide +kernel)

private def box27686_26_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1845_right.bind (run row27686Orientation.signs 22 0x917497a1913090a4917497a390a3a493a983a341403198a0a940984084a78493a983a0738073a47143717031))).map Grid.toRows)
private def box27686_26_gram1847_run0 : Option (Grid 12) := box27686_26_gram1847_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1847_run0_eq : (box27686_26_gram1845_right.bind (run row27686Orientation.signs 22 0x917497a1913090a4917497a390a3a493a983a341403198a0a940984084a78493a983a0738073a47143717031)) = box27686_26_gram1847_run0 := by decide +kernel

private theorem box27686_26_gram1847_run : box27686_26_gram1845_right.bind (run row27686Orientation.signs 22 0x917497a1913090a4917497a390a3a493a983a341403198a0a940984084a78493a983a0738073a47143717031) = box27686_26_gram1847_run0 :=
  box27686_26_gram1847_run0_eq

def box27686_26_gram1847 : Tree 12 := .close 22 0x917497a1913090a4917497a390a3a493a983a341403198a0a940984084a78493a983a0738073a47143717031
private theorem box27686_26_gram1847_checked : box27686_26_gram1847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1845_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1847_run (by decide +kernel)

def box27686_26_gram1845 : Tree 12 := .split 7 0x98a387a39173a341a940a471a051 1 7 (-106530594058021) box27686_26_gram1846 box27686_26_gram1847
private theorem box27686_26_gram1845_checked : box27686_26_gram1845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1843_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1845_run box27686_26_gram1845_left_eq box27686_26_gram1845_right_eq box27686_26_gram1846_checked box27686_26_gram1847_checked

def box27686_26_gram1843 : Tree 12 := .split 4 0x4031507343717031 1 10 (129547090978453) box27686_26_gram1844 box27686_26_gram1845
private theorem box27686_26_gram1843_checked : box27686_26_gram1843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1842_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1843_run box27686_26_gram1843_left_eq box27686_26_gram1843_right_eq box27686_26_gram1844_checked box27686_26_gram1845_checked

private def box27686_26_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1842_right.bind (run row27686Orientation.signs 8 0x40314351507354715371437175317031))).map Grid.toRows)
private def box27686_26_gram1848_run0 : Option (Grid 12) := box27686_26_gram1848_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1848_run0_eq : (box27686_26_gram1842_right.bind (run row27686Orientation.signs 8 0x40314351507354715371437175317031)) = box27686_26_gram1848_run0 := by decide +kernel

private theorem box27686_26_gram1848_run : box27686_26_gram1842_right.bind (run row27686Orientation.signs 8 0x40314351507354715371437175317031) = box27686_26_gram1848_run0 :=
  box27686_26_gram1848_run0_eq

private def box27686_26_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1848_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1848_left : Option (Grid 12) := box27686_26_gram1848_leftRows.map Grid.ofRows
private theorem box27686_26_gram1848_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1848_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1848_left := by decide +kernel

private def box27686_26_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1848_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1848_right : Option (Grid 12) := box27686_26_gram1848_rightRows.map Grid.ofRows
private theorem box27686_26_gram1848_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1848_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1848_right := by decide +kernel

private def box27686_26_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1848_left.bind (run row27686Orientation.signs 32 0xa980a91090a8a08491749783807387a184a08490819391738073917497a387a3a983a34198a0a490a9838073a341a490a98398a0a940984084a787a380a38493a983a073a3414031984084a787a384938073985353714351a341954087a375a154a1a471a051a341))).map Grid.toRows)
private def box27686_26_gram1849_run0 : Option (Grid 12) := box27686_26_gram1849_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1849_run0_eq : (box27686_26_gram1848_left.bind (run row27686Orientation.signs 32 0xa980a91090a8a08491749783807387a184a08490819391738073917497a387a3a983a34198a0a490a9838073a341a490a98398a0a940984084a787a380a38493a983a073a3414031984084a787a384938073985353714351a341954087a375a154a1a471a051a341)) = box27686_26_gram1849_run0 := by decide +kernel

private def box27686_26_gram1849_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1849_run0.bind (run row27686Orientation.signs 20 0xa980a91090a8a08491749783807387a184a08490819391738073917497a387a3a983a34198a0a490))).map Grid.toRows)
private def box27686_26_gram1849_run32 : Option (Grid 12) := box27686_26_gram1849_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1849_run32_eq : (box27686_26_gram1849_run0.bind (run row27686Orientation.signs 20 0xa980a91090a8a08491749783807387a184a08490819391738073917497a387a3a983a34198a0a490)) = box27686_26_gram1849_run32 := by decide +kernel

private theorem box27686_26_gram1849_run : box27686_26_gram1848_left.bind (run row27686Orientation.signs 52 0xa980a91090a8a08491749783807387a184a08490819391738073917497a387a3a983a34198a0a490a9838073a341a490a98398a0a940984084a787a380a38493a983a073a3414031984084a787a384938073985353714351a341954087a375a154a1a471a051a341) = box27686_26_gram1849_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xa980a91090a8a08491749783807387a184a08490819391738073917497a387a3a983a34198a0a490a9838073a341a490a98398a0a940984084a787a380a38493a983a073a3414031984084a787a384938073985353714351a341954087a375a154a1a471a051a341 box27686_26_gram1849_run0_eq (box27686_26_gram1849_run32_eq)

def box27686_26_gram1849 : Tree 12 := .close 52 0xa980a91090a8a08491749783807387a184a08490819391738073917497a387a3a983a34198a0a490a9838073a341a490a98398a0a940984084a787a380a38493a983a073a3414031984084a787a384938073985353714351a341954087a375a154a1a471a051a341
private theorem box27686_26_gram1849_checked : box27686_26_gram1849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1848_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1849_run (by decide +kernel)

private def box27686_26_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1848_right.bind (run row27686Orientation.signs 6 0x87a3a37575a184a1a051a341))).map Grid.toRows)
private def box27686_26_gram1850_run0 : Option (Grid 12) := box27686_26_gram1850_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1850_run0_eq : (box27686_26_gram1848_right.bind (run row27686Orientation.signs 6 0x87a3a37575a184a1a051a341)) = box27686_26_gram1850_run0 := by decide +kernel

private theorem box27686_26_gram1850_run : box27686_26_gram1848_right.bind (run row27686Orientation.signs 6 0x87a3a37575a184a1a051a341) = box27686_26_gram1850_run0 :=
  box27686_26_gram1850_run0_eq

private def box27686_26_gram1850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1850_run0 0 0 1 7 (-106530594058021) false).map Grid.toRows)
private def box27686_26_gram1850_left : Option (Grid 12) := box27686_26_gram1850_leftRows.map Grid.ofRows
private theorem box27686_26_gram1850_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1850_run0 0 0 1 7 (-106530594058021) false = box27686_26_gram1850_left := by decide +kernel

private def box27686_26_gram1850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1850_run0 0 0 1 7 (-106530594058021) true).map Grid.toRows)
private def box27686_26_gram1850_right : Option (Grid 12) := box27686_26_gram1850_rightRows.map Grid.ofRows
private theorem box27686_26_gram1850_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1850_run0 0 0 1 7 (-106530594058021) true = box27686_26_gram1850_right := by decide +kernel

private def box27686_26_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1850_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_26_gram1851_run0 : Option (Grid 12) := box27686_26_gram1851_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1851_run0_eq : (box27686_26_gram1850_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_26_gram1851_run0 := by decide +kernel

private theorem box27686_26_gram1851_run : box27686_26_gram1850_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_26_gram1851_run0 :=
  box27686_26_gram1851_run0_eq

def box27686_26_gram1851 : Tree 12 := .close 2 0xa1757531
private theorem box27686_26_gram1851_checked : box27686_26_gram1851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1850_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1851_run (by decide +kernel)

private def box27686_26_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1850_right.bind (run row27686Orientation.signs 27 0x93a898a3a983a34198a0a490a94090a3a983a07380734351a34187a0a940984080735471435187a084a0a073807375a154a1a4717031))).map Grid.toRows)
private def box27686_26_gram1852_run0 : Option (Grid 12) := box27686_26_gram1852_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1852_run0_eq : (box27686_26_gram1850_right.bind (run row27686Orientation.signs 27 0x93a898a3a983a34198a0a490a94090a3a983a07380734351a34187a0a940984080735471435187a084a0a073807375a154a1a4717031)) = box27686_26_gram1852_run0 := by decide +kernel

private theorem box27686_26_gram1852_run : box27686_26_gram1850_right.bind (run row27686Orientation.signs 27 0x93a898a3a983a34198a0a490a94090a3a983a07380734351a34187a0a940984080735471435187a084a0a073807375a154a1a4717031) = box27686_26_gram1852_run0 :=
  box27686_26_gram1852_run0_eq

def box27686_26_gram1852 : Tree 12 := .close 27 0x93a898a3a983a34198a0a490a94090a3a983a07380734351a34187a0a940984080735471435187a084a0a073807375a154a1a4717031
private theorem box27686_26_gram1852_checked : box27686_26_gram1852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1850_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1852_run (by decide +kernel)

def box27686_26_gram1850 : Tree 12 := .split 6 0x87a3a37575a184a1a051a341 1 7 (-106530594058021) box27686_26_gram1851 box27686_26_gram1852
private theorem box27686_26_gram1850_checked : box27686_26_gram1850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1848_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1850_run box27686_26_gram1850_left_eq box27686_26_gram1850_right_eq box27686_26_gram1851_checked box27686_26_gram1852_checked

def box27686_26_gram1848 : Tree 12 := .split 8 0x40314351507354715371437175317031 1 10 (129547090978453) box27686_26_gram1849 box27686_26_gram1850
private theorem box27686_26_gram1848_checked : box27686_26_gram1848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1842_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1848_run box27686_26_gram1848_left_eq box27686_26_gram1848_right_eq box27686_26_gram1849_checked box27686_26_gram1850_checked

def box27686_26_gram1842 : Tree 12 := .split 5 0xa941954175a154a1a471 3 7 (55482367131839) box27686_26_gram1843 box27686_26_gram1848
theorem box27686_26_gram1842_checked : box27686_26_gram1842.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1841_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1842_run box27686_26_gram1842_left_eq box27686_26_gram1842_right_eq box27686_26_gram1843_checked box27686_26_gram1848_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

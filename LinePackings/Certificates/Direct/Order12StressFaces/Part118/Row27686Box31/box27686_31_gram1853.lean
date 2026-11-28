module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1852_left.bind (run row27686Orientation.signs 5 0x32102130321021733271))).map Grid.toRows)
private def box27686_31_gram1853_run0 : Option (Grid 12) := box27686_31_gram1853_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1853_run0_eq : (box27686_31_gram1852_left.bind (run row27686Orientation.signs 5 0x32102130321021733271)) = box27686_31_gram1853_run0 := by decide +kernel

private theorem box27686_31_gram1853_run : box27686_31_gram1852_left.bind (run row27686Orientation.signs 5 0x32102130321021733271) = box27686_31_gram1853_run0 :=
  box27686_31_gram1853_run0_eq

private def box27686_31_gram1853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1853_run0 0 0 3 7 (92534961938684) false).map Grid.toRows)
private def box27686_31_gram1853_left : Option (Grid 12) := box27686_31_gram1853_leftRows.map Grid.ofRows
private theorem box27686_31_gram1853_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1853_run0 0 0 3 7 (92534961938684) false = box27686_31_gram1853_left := by decide +kernel

private def box27686_31_gram1853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1853_run0 0 0 3 7 (92534961938684) true).map Grid.toRows)
private def box27686_31_gram1853_right : Option (Grid 12) := box27686_31_gram1853_rightRows.map Grid.ofRows
private theorem box27686_31_gram1853_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1853_run0 0 0 3 7 (92534961938684) true = box27686_31_gram1853_right := by decide +kernel

private theorem box27686_31_gram1854_run : box27686_31_gram1853_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1853_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1853_left

private def box27686_31_gram1854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1853_left 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram1854_left : Option (Grid 12) := box27686_31_gram1854_leftRows.map Grid.ofRows
private theorem box27686_31_gram1854_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1853_left 0 0 1 10 (97653386698533) false = box27686_31_gram1854_left := by decide +kernel

private def box27686_31_gram1854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1853_left 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram1854_right : Option (Grid 12) := box27686_31_gram1854_rightRows.map Grid.ofRows
private theorem box27686_31_gram1854_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1853_left 0 0 1 10 (97653386698533) true = box27686_31_gram1854_right := by decide +kernel

private theorem box27686_31_gram1855_run : box27686_31_gram1854_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1854_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1854_left

private def box27686_31_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1854_left 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1855_left : Option (Grid 12) := box27686_31_gram1855_leftRows.map Grid.ofRows
private theorem box27686_31_gram1855_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1854_left 0 0 1 7 (-95671894793167) false = box27686_31_gram1855_left := by decide +kernel

private def box27686_31_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1854_left 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1855_right : Option (Grid 12) := box27686_31_gram1855_rightRows.map Grid.ofRows
private theorem box27686_31_gram1855_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1854_left 0 0 1 7 (-95671894793167) true = box27686_31_gram1855_right := by decide +kernel

private def box27686_31_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1855_left.bind (run row27686Orientation.signs 32 0x9174978387a1872198a0a9409830a983a07380738732703282a1a271a321983021303210827380737032a27187a3a3212130321021303210a2714031213032104351a051a941823021303210a27391732173504354a1a47143713271))).map Grid.toRows)
private def box27686_31_gram1856_run0 : Option (Grid 12) := box27686_31_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1856_run0_eq : (box27686_31_gram1855_left.bind (run row27686Orientation.signs 32 0x9174978387a1872198a0a9409830a983a07380738732703282a1a271a321983021303210827380737032a27187a3a3212130321021303210a2714031213032104351a051a941823021303210a27391732173504354a1a47143713271)) = box27686_31_gram1856_run0 := by decide +kernel

private def box27686_31_gram1856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1856_run0.bind (run row27686Orientation.signs 14 0x9174978387a1872198a0a9409830a983a07380738732703282a1a271))).map Grid.toRows)
private def box27686_31_gram1856_run32 : Option (Grid 12) := box27686_31_gram1856_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1856_run32_eq : (box27686_31_gram1856_run0.bind (run row27686Orientation.signs 14 0x9174978387a1872198a0a9409830a983a07380738732703282a1a271)) = box27686_31_gram1856_run32 := by decide +kernel

private theorem box27686_31_gram1856_run : box27686_31_gram1855_left.bind (run row27686Orientation.signs 46 0x9174978387a1872198a0a9409830a983a07380738732703282a1a271a321983021303210827380737032a27187a3a3212130321021303210a2714031213032104351a051a941823021303210a27391732173504354a1a47143713271) = box27686_31_gram1856_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x9174978387a1872198a0a9409830a983a07380738732703282a1a271a321983021303210827380737032a27187a3a3212130321021303210a2714031213032104351a051a941823021303210a27391732173504354a1a47143713271 box27686_31_gram1856_run0_eq (box27686_31_gram1856_run32_eq)

def box27686_31_gram1856 : Tree 12 := .close 46 0x9174978387a1872198a0a9409830a983a07380738732703282a1a271a321983021303210827380737032a27187a3a3212130321021303210a2714031213032104351a051a941823021303210a27391732173504354a1a47143713271
private theorem box27686_31_gram1856_checked : box27686_31_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1855_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1856_run (by decide +kernel)

private def box27686_31_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1855_right.bind (run row27686Orientation.signs 5 0x435175a154a1a4718471))).map Grid.toRows)
private def box27686_31_gram1857_run0 : Option (Grid 12) := box27686_31_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1857_run0_eq : (box27686_31_gram1855_right.bind (run row27686Orientation.signs 5 0x435175a154a1a4718471)) = box27686_31_gram1857_run0 := by decide +kernel

private theorem box27686_31_gram1857_run : box27686_31_gram1855_right.bind (run row27686Orientation.signs 5 0x435175a154a1a4718471) = box27686_31_gram1857_run0 :=
  box27686_31_gram1857_run0_eq

private def box27686_31_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1857_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
private def box27686_31_gram1857_left : Option (Grid 12) := box27686_31_gram1857_leftRows.map Grid.ofRows
private theorem box27686_31_gram1857_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1857_run0 0 0 3 7 (80818572367608) false = box27686_31_gram1857_left := by decide +kernel

private def box27686_31_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1857_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
private def box27686_31_gram1857_right : Option (Grid 12) := box27686_31_gram1857_rightRows.map Grid.ofRows
private theorem box27686_31_gram1857_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1857_run0 0 0 3 7 (80818572367608) true = box27686_31_gram1857_right := by decide +kernel

private def box27686_31_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1857_left.bind (run row27686Orientation.signs 3 0x403143717031))).map Grid.toRows)
private def box27686_31_gram1858_run0 : Option (Grid 12) := box27686_31_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1858_run0_eq : (box27686_31_gram1857_left.bind (run row27686Orientation.signs 3 0x403143717031)) = box27686_31_gram1858_run0 := by decide +kernel

private theorem box27686_31_gram1858_run : box27686_31_gram1857_left.bind (run row27686Orientation.signs 3 0x403143717031) = box27686_31_gram1858_run0 :=
  box27686_31_gram1858_run0_eq

private def box27686_31_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1858_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
private def box27686_31_gram1858_left : Option (Grid 12) := box27686_31_gram1858_leftRows.map Grid.ofRows
private theorem box27686_31_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1858_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1858_left := by decide +kernel

private def box27686_31_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1858_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
private def box27686_31_gram1858_right : Option (Grid 12) := box27686_31_gram1858_rightRows.map Grid.ofRows
private theorem box27686_31_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1858_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1858_right := by decide +kernel

private def box27686_31_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1858_left.bind (run row27686Orientation.signs 10 0x8174817384908470983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_31_gram1859_run0 : Option (Grid 12) := box27686_31_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1859_run0_eq : (box27686_31_gram1858_left.bind (run row27686Orientation.signs 10 0x8174817384908470983084a7807387a187a3a371)) = box27686_31_gram1859_run0 := by decide +kernel

private theorem box27686_31_gram1859_run : box27686_31_gram1858_left.bind (run row27686Orientation.signs 10 0x8174817384908470983084a7807387a187a3a371) = box27686_31_gram1859_run0 :=
  box27686_31_gram1859_run0_eq

def box27686_31_gram1859 : Tree 12 := .close 10 0x8174817384908470983084a7807387a187a3a371
private theorem box27686_31_gram1859_checked : box27686_31_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1858_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1859_run (by decide +kernel)

private def box27686_31_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1858_right.bind (run row27686Orientation.signs 13 0x87a187919731819091809810917497839830807387a187a3a371))).map Grid.toRows)
private def box27686_31_gram1860_run0 : Option (Grid 12) := box27686_31_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1860_run0_eq : (box27686_31_gram1858_right.bind (run row27686Orientation.signs 13 0x87a187919731819091809810917497839830807387a187a3a371)) = box27686_31_gram1860_run0 := by decide +kernel

private theorem box27686_31_gram1860_run : box27686_31_gram1858_right.bind (run row27686Orientation.signs 13 0x87a187919731819091809810917497839830807387a187a3a371) = box27686_31_gram1860_run0 :=
  box27686_31_gram1860_run0_eq

def box27686_31_gram1860 : Tree 12 := .close 13 0x87a187919731819091809810917497839830807387a187a3a371
private theorem box27686_31_gram1860_checked : box27686_31_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1858_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1860_run (by decide +kernel)

def box27686_31_gram1858 : Tree 12 := .split 3 0x403143717031 1 10 (86448839603442) box27686_31_gram1859 box27686_31_gram1860
private theorem box27686_31_gram1858_checked : box27686_31_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1857_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1858_run box27686_31_gram1858_left_eq box27686_31_gram1858_right_eq box27686_31_gram1859_checked box27686_31_gram1860_checked

private def box27686_31_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1857_right.bind (run row27686Orientation.signs 3 0x507343717031))).map Grid.toRows)
private def box27686_31_gram1861_run0 : Option (Grid 12) := box27686_31_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1861_run0_eq : (box27686_31_gram1857_right.bind (run row27686Orientation.signs 3 0x507343717031)) = box27686_31_gram1861_run0 := by decide +kernel

private theorem box27686_31_gram1861_run : box27686_31_gram1857_right.bind (run row27686Orientation.signs 3 0x507343717031) = box27686_31_gram1861_run0 :=
  box27686_31_gram1861_run0_eq

private def box27686_31_gram1861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1861_run0 0 0 1 10 (86448839603442) false).map Grid.toRows)
private def box27686_31_gram1861_left : Option (Grid 12) := box27686_31_gram1861_leftRows.map Grid.ofRows
private theorem box27686_31_gram1861_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1861_run0 0 0 1 10 (86448839603442) false = box27686_31_gram1861_left := by decide +kernel

private def box27686_31_gram1861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1861_run0 0 0 1 10 (86448839603442) true).map Grid.toRows)
private def box27686_31_gram1861_right : Option (Grid 12) := box27686_31_gram1861_rightRows.map Grid.ofRows
private theorem box27686_31_gram1861_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1861_run0 0 0 1 10 (86448839603442) true = box27686_31_gram1861_right := by decide +kernel

private theorem box27686_31_gram1862_run : box27686_31_gram1861_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1861_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1861_left

private def box27686_31_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1861_left 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1862_left : Option (Grid 12) := box27686_31_gram1862_leftRows.map Grid.ofRows
private theorem box27686_31_gram1862_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1861_left 0 0 1 7 (-84797596348971) false = box27686_31_gram1862_left := by decide +kernel

private def box27686_31_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1861_left 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1862_right : Option (Grid 12) := box27686_31_gram1862_rightRows.map Grid.ofRows
private theorem box27686_31_gram1862_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1861_left 0 0 1 7 (-84797596348971) true = box27686_31_gram1862_right := by decide +kernel

private def box27686_31_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1862_left.bind (run row27686Orientation.signs 17 0x907497839083807387a19841403184a781a787a384939173a471a371437187317031))).map Grid.toRows)
private def box27686_31_gram1863_run0 : Option (Grid 12) := box27686_31_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1863_run0_eq : (box27686_31_gram1862_left.bind (run row27686Orientation.signs 17 0x907497839083807387a19841403184a781a787a384939173a471a371437187317031)) = box27686_31_gram1863_run0 := by decide +kernel

private theorem box27686_31_gram1863_run : box27686_31_gram1862_left.bind (run row27686Orientation.signs 17 0x907497839083807387a19841403184a781a787a384939173a471a371437187317031) = box27686_31_gram1863_run0 :=
  box27686_31_gram1863_run0_eq

def box27686_31_gram1863 : Tree 12 := .close 17 0x907497839083807387a19841403184a781a787a384939173a471a371437187317031
private theorem box27686_31_gram1863_checked : box27686_31_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1862_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1863_run (by decide +kernel)

private def box27686_31_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1862_right.bind (run row27686Orientation.signs 13 0x81748493817387a1984084a787a384938073a471a37143718731))).map Grid.toRows)
private def box27686_31_gram1864_run0 : Option (Grid 12) := box27686_31_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1864_run0_eq : (box27686_31_gram1862_right.bind (run row27686Orientation.signs 13 0x81748493817387a1984084a787a384938073a471a37143718731)) = box27686_31_gram1864_run0 := by decide +kernel

private theorem box27686_31_gram1864_run : box27686_31_gram1862_right.bind (run row27686Orientation.signs 13 0x81748493817387a1984084a787a384938073a471a37143718731) = box27686_31_gram1864_run0 :=
  box27686_31_gram1864_run0_eq

def box27686_31_gram1864 : Tree 12 := .close 13 0x81748493817387a1984084a787a384938073a471a37143718731
private theorem box27686_31_gram1864_checked : box27686_31_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1862_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1864_run (by decide +kernel)

def box27686_31_gram1862 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram1863 box27686_31_gram1864
private theorem box27686_31_gram1862_checked : box27686_31_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1861_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1862_run box27686_31_gram1862_left_eq box27686_31_gram1862_right_eq box27686_31_gram1863_checked box27686_31_gram1864_checked

private def box27686_31_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1861_right.bind (run row27686Orientation.signs 3 0x4031a051a941))).map Grid.toRows)
private def box27686_31_gram1865_run0 : Option (Grid 12) := box27686_31_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1865_run0_eq : (box27686_31_gram1861_right.bind (run row27686Orientation.signs 3 0x4031a051a941)) = box27686_31_gram1865_run0 := by decide +kernel

private theorem box27686_31_gram1865_run : box27686_31_gram1861_right.bind (run row27686Orientation.signs 3 0x4031a051a941) = box27686_31_gram1865_run0 :=
  box27686_31_gram1865_run0_eq

private def box27686_31_gram1865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1865_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1865_left : Option (Grid 12) := box27686_31_gram1865_leftRows.map Grid.ofRows
private theorem box27686_31_gram1865_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1865_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1865_left := by decide +kernel

private def box27686_31_gram1865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1865_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1865_right : Option (Grid 12) := box27686_31_gram1865_rightRows.map Grid.ofRows
private theorem box27686_31_gram1865_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1865_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1865_right := by decide +kernel

private def box27686_31_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1865_left.bind (run row27686Orientation.signs 16 0x81748493817387a198a0a940984084a787a38073a043a471a371437187317031))).map Grid.toRows)
private def box27686_31_gram1866_run0 : Option (Grid 12) := box27686_31_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1866_run0_eq : (box27686_31_gram1865_left.bind (run row27686Orientation.signs 16 0x81748493817387a198a0a940984084a787a38073a043a471a371437187317031)) = box27686_31_gram1866_run0 := by decide +kernel

private theorem box27686_31_gram1866_run : box27686_31_gram1865_left.bind (run row27686Orientation.signs 16 0x81748493817387a198a0a940984084a787a38073a043a471a371437187317031) = box27686_31_gram1866_run0 :=
  box27686_31_gram1866_run0_eq

def box27686_31_gram1866 : Tree 12 := .close 16 0x81748493817387a198a0a940984084a787a38073a043a471a371437187317031
private theorem box27686_31_gram1866_checked : box27686_31_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1865_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1866_run (by decide +kernel)

private def box27686_31_gram1867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1865_right.bind (run row27686Orientation.signs 21 0x10a880a4a08481748493807387a184a1847198a0a940984084a787a380a3a073a471a371437187317031))).map Grid.toRows)
private def box27686_31_gram1867_run0 : Option (Grid 12) := box27686_31_gram1867_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1867_run0_eq : (box27686_31_gram1865_right.bind (run row27686Orientation.signs 21 0x10a880a4a08481748493807387a184a1847198a0a940984084a787a380a3a073a471a371437187317031)) = box27686_31_gram1867_run0 := by decide +kernel

private theorem box27686_31_gram1867_run : box27686_31_gram1865_right.bind (run row27686Orientation.signs 21 0x10a880a4a08481748493807387a184a1847198a0a940984084a787a380a3a073a471a371437187317031) = box27686_31_gram1867_run0 :=
  box27686_31_gram1867_run0_eq

def box27686_31_gram1867 : Tree 12 := .close 21 0x10a880a4a08481748493807387a184a1847198a0a940984084a787a380a3a073a471a371437187317031
private theorem box27686_31_gram1867_checked : box27686_31_gram1867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1865_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1867_run (by decide +kernel)

def box27686_31_gram1865 : Tree 12 := .split 3 0x4031a051a941 1 7 (-84797596348971) box27686_31_gram1866 box27686_31_gram1867
private theorem box27686_31_gram1865_checked : box27686_31_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1861_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1865_run box27686_31_gram1865_left_eq box27686_31_gram1865_right_eq box27686_31_gram1866_checked box27686_31_gram1867_checked

def box27686_31_gram1861 : Tree 12 := .split 3 0x507343717031 1 10 (86448839603442) box27686_31_gram1862 box27686_31_gram1865
private theorem box27686_31_gram1861_checked : box27686_31_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1857_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1861_run box27686_31_gram1861_left_eq box27686_31_gram1861_right_eq box27686_31_gram1862_checked box27686_31_gram1865_checked

def box27686_31_gram1857 : Tree 12 := .split 5 0x435175a154a1a4718471 3 7 (80818572367608) box27686_31_gram1858 box27686_31_gram1861
private theorem box27686_31_gram1857_checked : box27686_31_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1855_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1857_run box27686_31_gram1857_left_eq box27686_31_gram1857_right_eq box27686_31_gram1858_checked box27686_31_gram1861_checked

def box27686_31_gram1855 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1856 box27686_31_gram1857
private theorem box27686_31_gram1855_checked : box27686_31_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1854_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1855_run box27686_31_gram1855_left_eq box27686_31_gram1855_right_eq box27686_31_gram1856_checked box27686_31_gram1857_checked

private theorem box27686_31_gram1868_run : box27686_31_gram1854_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram1854_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram1854_right

private def box27686_31_gram1868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1854_right 0 0 1 7 (-95671894793167) false).map Grid.toRows)
private def box27686_31_gram1868_left : Option (Grid 12) := box27686_31_gram1868_leftRows.map Grid.ofRows
private theorem box27686_31_gram1868_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1854_right 0 0 1 7 (-95671894793167) false = box27686_31_gram1868_left := by decide +kernel

private def box27686_31_gram1868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1854_right 0 0 1 7 (-95671894793167) true).map Grid.toRows)
private def box27686_31_gram1868_right : Option (Grid 12) := box27686_31_gram1868_rightRows.map Grid.ofRows
private theorem box27686_31_gram1868_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1854_right 0 0 1 7 (-95671894793167) true = box27686_31_gram1868_right := by decide +kernel

private def box27686_31_gram1869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1868_left.bind (run row27686Orientation.signs 12 0x3210213032102130a051a341507375a1a471327187317031))).map Grid.toRows)
private def box27686_31_gram1869_run0 : Option (Grid 12) := box27686_31_gram1869_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1869_run0_eq : (box27686_31_gram1868_left.bind (run row27686Orientation.signs 12 0x3210213032102130a051a341507375a1a471327187317031)) = box27686_31_gram1869_run0 := by decide +kernel

private theorem box27686_31_gram1869_run : box27686_31_gram1868_left.bind (run row27686Orientation.signs 12 0x3210213032102130a051a341507375a1a471327187317031) = box27686_31_gram1869_run0 :=
  box27686_31_gram1869_run0_eq

private def box27686_31_gram1869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1869_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
private def box27686_31_gram1869_left : Option (Grid 12) := box27686_31_gram1869_leftRows.map Grid.ofRows
private theorem box27686_31_gram1869_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1869_run0 0 0 3 7 (80818572367608) false = box27686_31_gram1869_left := by decide +kernel

private def box27686_31_gram1869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1869_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
private def box27686_31_gram1869_right : Option (Grid 12) := box27686_31_gram1869_rightRows.map Grid.ofRows
private theorem box27686_31_gram1869_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1869_run0 0 0 3 7 (80818572367608) true = box27686_31_gram1869_right := by decide +kernel

private def box27686_31_gram1870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1869_left.bind (run row27686Orientation.signs 26 0x7193978387a1917481939783974187a091749783807387a09840807387a084a0807387a084a7807387a098309173a07380737031))).map Grid.toRows)
private def box27686_31_gram1870_run0 : Option (Grid 12) := box27686_31_gram1870_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1870_run0_eq : (box27686_31_gram1869_left.bind (run row27686Orientation.signs 26 0x7193978387a1917481939783974187a091749783807387a09840807387a084a0807387a084a7807387a098309173a07380737031)) = box27686_31_gram1870_run0 := by decide +kernel

private theorem box27686_31_gram1870_run : box27686_31_gram1869_left.bind (run row27686Orientation.signs 26 0x7193978387a1917481939783974187a091749783807387a09840807387a084a0807387a084a7807387a098309173a07380737031) = box27686_31_gram1870_run0 :=
  box27686_31_gram1870_run0_eq

def box27686_31_gram1870 : Tree 12 := .close 26 0x7193978387a1917481939783974187a091749783807387a09840807387a084a0807387a084a7807387a098309173a07380737031
private theorem box27686_31_gram1870_checked : box27686_31_gram1870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1869_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1870_run (by decide +kernel)

private def box27686_31_gram1871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1869_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_31_gram1871_run0 : Option (Grid 12) := box27686_31_gram1871_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1871_run0_eq : (box27686_31_gram1869_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_31_gram1871_run0 := by decide +kernel

private theorem box27686_31_gram1871_run : box27686_31_gram1869_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_31_gram1871_run0 :=
  box27686_31_gram1871_run0_eq

def box27686_31_gram1871 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_31_gram1871_checked : box27686_31_gram1871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1869_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1871_run (by decide +kernel)

def box27686_31_gram1869 : Tree 12 := .split 12 0x3210213032102130a051a341507375a1a471327187317031 3 7 (80818572367608) box27686_31_gram1870 box27686_31_gram1871
private theorem box27686_31_gram1869_checked : box27686_31_gram1869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1868_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1869_run box27686_31_gram1869_left_eq box27686_31_gram1869_right_eq box27686_31_gram1870_checked box27686_31_gram1871_checked

private def box27686_31_gram1872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1868_right.bind (run row27686Orientation.signs 7 0x43519541507375a154a1a4717031))).map Grid.toRows)
private def box27686_31_gram1872_run0 : Option (Grid 12) := box27686_31_gram1872_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1872_run0_eq : (box27686_31_gram1868_right.bind (run row27686Orientation.signs 7 0x43519541507375a154a1a4717031)) = box27686_31_gram1872_run0 := by decide +kernel

private theorem box27686_31_gram1872_run : box27686_31_gram1868_right.bind (run row27686Orientation.signs 7 0x43519541507375a154a1a4717031) = box27686_31_gram1872_run0 :=
  box27686_31_gram1872_run0_eq

private def box27686_31_gram1872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1872_run0 0 0 3 7 (80818572367608) false).map Grid.toRows)
private def box27686_31_gram1872_left : Option (Grid 12) := box27686_31_gram1872_leftRows.map Grid.ofRows
private theorem box27686_31_gram1872_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1872_run0 0 0 3 7 (80818572367608) false = box27686_31_gram1872_left := by decide +kernel

private def box27686_31_gram1872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1872_run0 0 0 3 7 (80818572367608) true).map Grid.toRows)
private def box27686_31_gram1872_right : Option (Grid 12) := box27686_31_gram1872_rightRows.map Grid.ofRows
private theorem box27686_31_gram1872_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1872_run0 0 0 3 7 (80818572367608) true = box27686_31_gram1872_right := by decide +kernel

private def box27686_31_gram1873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1872_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_31_gram1873_run0 : Option (Grid 12) := box27686_31_gram1873_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1873_run0_eq : (box27686_31_gram1872_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_31_gram1873_run0 := by decide +kernel

private theorem box27686_31_gram1873_run : box27686_31_gram1872_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_31_gram1873_run0 :=
  box27686_31_gram1873_run0_eq

private def box27686_31_gram1873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1873_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1873_left : Option (Grid 12) := box27686_31_gram1873_leftRows.map Grid.ofRows
private theorem box27686_31_gram1873_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1873_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1873_left := by decide +kernel

private def box27686_31_gram1873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1873_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1873_right : Option (Grid 12) := box27686_31_gram1873_rightRows.map Grid.ofRows
private theorem box27686_31_gram1873_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1873_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1873_right := by decide +kernel

private def box27686_31_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1873_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_31_gram1874_run0 : Option (Grid 12) := box27686_31_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1874_run0_eq : (box27686_31_gram1873_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_31_gram1874_run0 := by decide +kernel

private theorem box27686_31_gram1874_run : box27686_31_gram1873_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_31_gram1874_run0 :=
  box27686_31_gram1874_run0_eq

private def box27686_31_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1874_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1874_left : Option (Grid 12) := box27686_31_gram1874_leftRows.map Grid.ofRows
private theorem box27686_31_gram1874_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1874_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1874_left := by decide +kernel

private def box27686_31_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1874_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1874_right : Option (Grid 12) := box27686_31_gram1874_rightRows.map Grid.ofRows
private theorem box27686_31_gram1874_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1874_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1874_right := by decide +kernel

private def box27686_31_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1874_left.bind (run row27686Orientation.signs 17 0x40a88493807387a198a0a940984084a787a380a38493a073a471a371437187317031))).map Grid.toRows)
private def box27686_31_gram1875_run0 : Option (Grid 12) := box27686_31_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1875_run0_eq : (box27686_31_gram1874_left.bind (run row27686Orientation.signs 17 0x40a88493807387a198a0a940984084a787a380a38493a073a471a371437187317031)) = box27686_31_gram1875_run0 := by decide +kernel

private theorem box27686_31_gram1875_run : box27686_31_gram1874_left.bind (run row27686Orientation.signs 17 0x40a88493807387a198a0a940984084a787a380a38493a073a471a371437187317031) = box27686_31_gram1875_run0 :=
  box27686_31_gram1875_run0_eq

def box27686_31_gram1875 : Tree 12 := .close 17 0x40a88493807387a198a0a940984084a787a380a38493a073a471a371437187317031
private theorem box27686_31_gram1875_checked : box27686_31_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1874_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1875_run (by decide +kernel)

private def box27686_31_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1874_right.bind (run row27686Orientation.signs 32 0x91a891748193978398739173817387a187419731a940a084917484938193a9839783917398a084a08490a94091749783807387a198719741403187a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1876_run0 : Option (Grid 12) := box27686_31_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1876_run0_eq : (box27686_31_gram1874_right.bind (run row27686Orientation.signs 32 0x91a891748193978398739173817387a187419731a940a084917484938193a9839783917398a084a08490a94091749783807387a198719741403187a3a0739143a471a37143717031)) = box27686_31_gram1876_run0 := by decide +kernel

private def box27686_31_gram1876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1876_run0.bind (run row27686Orientation.signs 4 0x91a8917481939783))).map Grid.toRows)
private def box27686_31_gram1876_run32 : Option (Grid 12) := box27686_31_gram1876_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1876_run32_eq : (box27686_31_gram1876_run0.bind (run row27686Orientation.signs 4 0x91a8917481939783)) = box27686_31_gram1876_run32 := by decide +kernel

private theorem box27686_31_gram1876_run : box27686_31_gram1874_right.bind (run row27686Orientation.signs 36 0x91a891748193978398739173817387a187419731a940a084917484938193a9839783917398a084a08490a94091749783807387a198719741403187a3a0739143a471a37143717031) = box27686_31_gram1876_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x91a891748193978398739173817387a187419731a940a084917484938193a9839783917398a084a08490a94091749783807387a198719741403187a3a0739143a471a37143717031 box27686_31_gram1876_run0_eq (box27686_31_gram1876_run32_eq)

def box27686_31_gram1876 : Tree 12 := .close 36 0x91a891748193978398739173817387a187419731a940a084917484938193a9839783917398a084a08490a94091749783807387a198719741403187a3a0739143a471a37143717031
private theorem box27686_31_gram1876_checked : box27686_31_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1874_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1876_run (by decide +kernel)

def box27686_31_gram1874 : Tree 12 := .split 2 0xa051a941 1 7 (-84797596348971) box27686_31_gram1875 box27686_31_gram1876
private theorem box27686_31_gram1874_checked : box27686_31_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1873_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1874_run box27686_31_gram1874_left_eq box27686_31_gram1874_right_eq box27686_31_gram1875_checked box27686_31_gram1876_checked

private def box27686_31_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1873_right.bind (run row27686Orientation.signs 3 0x75a1a051a941))).map Grid.toRows)
private def box27686_31_gram1877_run0 : Option (Grid 12) := box27686_31_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1877_run0_eq : (box27686_31_gram1873_right.bind (run row27686Orientation.signs 3 0x75a1a051a941)) = box27686_31_gram1877_run0 := by decide +kernel

private theorem box27686_31_gram1877_run : box27686_31_gram1873_right.bind (run row27686Orientation.signs 3 0x75a1a051a941) = box27686_31_gram1877_run0 :=
  box27686_31_gram1877_run0_eq

private def box27686_31_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1877_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1877_left : Option (Grid 12) := box27686_31_gram1877_leftRows.map Grid.ofRows
private theorem box27686_31_gram1877_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1877_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1877_left := by decide +kernel

private def box27686_31_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1877_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1877_right : Option (Grid 12) := box27686_31_gram1877_rightRows.map Grid.ofRows
private theorem box27686_31_gram1877_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1877_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1877_right := by decide +kernel

private def box27686_31_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1877_left.bind (run row27686Orientation.signs 32 0x9174917397a191a0a98090a8a084917497838073984387a1874184938193a983403198a084a0a940984084a787a380a38493a073985395439143a4715471a371537143717031))).map Grid.toRows)
private def box27686_31_gram1878_run0 : Option (Grid 12) := box27686_31_gram1878_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1878_run0_eq : (box27686_31_gram1877_left.bind (run row27686Orientation.signs 32 0x9174917397a191a0a98090a8a084917497838073984387a1874184938193a983403198a084a0a940984084a787a380a38493a073985395439143a4715471a371537143717031)) = box27686_31_gram1878_run0 := by decide +kernel

private def box27686_31_gram1878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1878_run0.bind (run row27686Orientation.signs 3 0x9174917397a1))).map Grid.toRows)
private def box27686_31_gram1878_run32 : Option (Grid 12) := box27686_31_gram1878_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1878_run32_eq : (box27686_31_gram1878_run0.bind (run row27686Orientation.signs 3 0x9174917397a1)) = box27686_31_gram1878_run32 := by decide +kernel

private theorem box27686_31_gram1878_run : box27686_31_gram1877_left.bind (run row27686Orientation.signs 35 0x9174917397a191a0a98090a8a084917497838073984387a1874184938193a983403198a084a0a940984084a787a380a38493a073985395439143a4715471a371537143717031) = box27686_31_gram1878_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9174917397a191a0a98090a8a084917497838073984387a1874184938193a983403198a084a0a940984084a787a380a38493a073985395439143a4715471a371537143717031 box27686_31_gram1878_run0_eq (box27686_31_gram1878_run32_eq)

def box27686_31_gram1878 : Tree 12 := .close 35 0x9174917397a191a0a98090a8a084917497838073984387a1874184938193a983403198a084a0a940984084a787a380a38493a073985395439143a4715471a371537143717031
private theorem box27686_31_gram1878_checked : box27686_31_gram1878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1877_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1878_run (by decide +kernel)

private def box27686_31_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1877_right.bind (run row27686Orientation.signs 32 0x91749783917387a18731819397839873917387a187419731917481939783917387a1874184a09174849381939783807387a1874198a084938193807398a084a0a9409840983084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1879_run0 : Option (Grid 12) := box27686_31_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1879_run0_eq : (box27686_31_gram1877_right.bind (run row27686Orientation.signs 32 0x91749783917387a18731819397839873917387a187419731917481939783917387a1874184a09174849381939783807387a1874198a084938193807398a084a0a9409840983084a787a380a3a0739143a471a37143717031)) = box27686_31_gram1879_run0 := by decide +kernel

private def box27686_31_gram1879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1879_run0.bind (run row27686Orientation.signs 12 0x91749783917387a18731819397839873917387a187419731))).map Grid.toRows)
private def box27686_31_gram1879_run32 : Option (Grid 12) := box27686_31_gram1879_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1879_run32_eq : (box27686_31_gram1879_run0.bind (run row27686Orientation.signs 12 0x91749783917387a18731819397839873917387a187419731)) = box27686_31_gram1879_run32 := by decide +kernel

private theorem box27686_31_gram1879_run : box27686_31_gram1877_right.bind (run row27686Orientation.signs 44 0x91749783917387a18731819397839873917387a187419731917481939783917387a1874184a09174849381939783807387a1874198a084938193807398a084a0a9409840983084a787a380a3a0739143a471a37143717031) = box27686_31_gram1879_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x91749783917387a18731819397839873917387a187419731917481939783917387a1874184a09174849381939783807387a1874198a084938193807398a084a0a9409840983084a787a380a3a0739143a471a37143717031 box27686_31_gram1879_run0_eq (box27686_31_gram1879_run32_eq)

def box27686_31_gram1879 : Tree 12 := .close 44 0x91749783917387a18731819397839873917387a187419731917481939783917387a1874184a09174849381939783807387a1874198a084938193807398a084a0a9409840983084a787a380a3a0739143a471a37143717031
private theorem box27686_31_gram1879_checked : box27686_31_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1877_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1879_run (by decide +kernel)

def box27686_31_gram1877 : Tree 12 := .split 3 0x75a1a051a941 1 7 (-84797596348971) box27686_31_gram1878 box27686_31_gram1879
private theorem box27686_31_gram1877_checked : box27686_31_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1873_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1877_run box27686_31_gram1877_left_eq box27686_31_gram1877_right_eq box27686_31_gram1878_checked box27686_31_gram1879_checked

def box27686_31_gram1873 : Tree 12 := .split 2 0x40314371 1 10 (108857933793623) box27686_31_gram1874 box27686_31_gram1877
private theorem box27686_31_gram1873_checked : box27686_31_gram1873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1872_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1873_run box27686_31_gram1873_left_eq box27686_31_gram1873_right_eq box27686_31_gram1874_checked box27686_31_gram1877_checked

private def box27686_31_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1872_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130437132718731))).map Grid.toRows)
private def box27686_31_gram1880_run0 : Option (Grid 12) := box27686_31_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1880_run0_eq : (box27686_31_gram1872_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130437132718731)) = box27686_31_gram1880_run0 := by decide +kernel

private theorem box27686_31_gram1880_run : box27686_31_gram1872_right.bind (run row27686Orientation.signs 11 0x32102130321021303210213032102130437132718731) = box27686_31_gram1880_run0 :=
  box27686_31_gram1880_run0_eq

private def box27686_31_gram1880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1880_run0 0 0 1 10 (108857933793623) false).map Grid.toRows)
private def box27686_31_gram1880_left : Option (Grid 12) := box27686_31_gram1880_leftRows.map Grid.ofRows
private theorem box27686_31_gram1880_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1880_run0 0 0 1 10 (108857933793623) false = box27686_31_gram1880_left := by decide +kernel

private def box27686_31_gram1880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1880_run0 0 0 1 10 (108857933793623) true).map Grid.toRows)
private def box27686_31_gram1880_right : Option (Grid 12) := box27686_31_gram1880_rightRows.map Grid.ofRows
private theorem box27686_31_gram1880_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1880_run0 0 0 1 10 (108857933793623) true = box27686_31_gram1880_right := by decide +kernel

private def box27686_31_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1880_left.bind (run row27686Orientation.signs 2 0xa051a941))).map Grid.toRows)
private def box27686_31_gram1881_run0 : Option (Grid 12) := box27686_31_gram1881_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1881_run0_eq : (box27686_31_gram1880_left.bind (run row27686Orientation.signs 2 0xa051a941)) = box27686_31_gram1881_run0 := by decide +kernel

private theorem box27686_31_gram1881_run : box27686_31_gram1880_left.bind (run row27686Orientation.signs 2 0xa051a941) = box27686_31_gram1881_run0 :=
  box27686_31_gram1881_run0_eq

private def box27686_31_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1881_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1881_left : Option (Grid 12) := box27686_31_gram1881_leftRows.map Grid.ofRows
private theorem box27686_31_gram1881_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1881_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1881_left := by decide +kernel

private def box27686_31_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1881_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1881_right : Option (Grid 12) := box27686_31_gram1881_rightRows.map Grid.ofRows
private theorem box27686_31_gram1881_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1881_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1881_right := by decide +kernel

private def box27686_31_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1881_left.bind (run row27686Orientation.signs 20 0xa0848493807387a1435198a087a084a0a940984084a787a3a073807354a1a471a371437187317031))).map Grid.toRows)
private def box27686_31_gram1882_run0 : Option (Grid 12) := box27686_31_gram1882_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1882_run0_eq : (box27686_31_gram1881_left.bind (run row27686Orientation.signs 20 0xa0848493807387a1435198a087a084a0a940984084a787a3a073807354a1a471a371437187317031)) = box27686_31_gram1882_run0 := by decide +kernel

private theorem box27686_31_gram1882_run : box27686_31_gram1881_left.bind (run row27686Orientation.signs 20 0xa0848493807387a1435198a087a084a0a940984084a787a3a073807354a1a471a371437187317031) = box27686_31_gram1882_run0 :=
  box27686_31_gram1882_run0_eq

def box27686_31_gram1882 : Tree 12 := .close 20 0xa0848493807387a1435198a087a084a0a940984084a787a3a073807354a1a471a371437187317031
private theorem box27686_31_gram1882_checked : box27686_31_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1881_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1882_run (by decide +kernel)

private def box27686_31_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1881_right.bind (run row27686Orientation.signs 23 0x81948193917384a0a084917484939783807387a1403198a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1883_run0 : Option (Grid 12) := box27686_31_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1883_run0_eq : (box27686_31_gram1881_right.bind (run row27686Orientation.signs 23 0x81948193917384a0a084917484939783807387a1403198a0a940984084a787a380a38493a073a471a37143717031)) = box27686_31_gram1883_run0 := by decide +kernel

private theorem box27686_31_gram1883_run : box27686_31_gram1881_right.bind (run row27686Orientation.signs 23 0x81948193917384a0a084917484939783807387a1403198a0a940984084a787a380a38493a073a471a37143717031) = box27686_31_gram1883_run0 :=
  box27686_31_gram1883_run0_eq

def box27686_31_gram1883 : Tree 12 := .close 23 0x81948193917384a0a084917484939783807387a1403198a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_31_gram1883_checked : box27686_31_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1881_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1883_run (by decide +kernel)

def box27686_31_gram1881 : Tree 12 := .split 2 0xa051a941 1 7 (-84797596348971) box27686_31_gram1882 box27686_31_gram1883
private theorem box27686_31_gram1881_checked : box27686_31_gram1881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1880_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1881_run box27686_31_gram1881_left_eq box27686_31_gram1881_right_eq box27686_31_gram1882_checked box27686_31_gram1883_checked

private def box27686_31_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1880_right.bind (run row27686Orientation.signs 7 0x4031435184a775a154a1a471a051))).map Grid.toRows)
private def box27686_31_gram1884_run0 : Option (Grid 12) := box27686_31_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1884_run0_eq : (box27686_31_gram1880_right.bind (run row27686Orientation.signs 7 0x4031435184a775a154a1a471a051)) = box27686_31_gram1884_run0 := by decide +kernel

private theorem box27686_31_gram1884_run : box27686_31_gram1880_right.bind (run row27686Orientation.signs 7 0x4031435184a775a154a1a471a051) = box27686_31_gram1884_run0 :=
  box27686_31_gram1884_run0_eq

private def box27686_31_gram1884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1884_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram1884_left : Option (Grid 12) := box27686_31_gram1884_leftRows.map Grid.ofRows
private theorem box27686_31_gram1884_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1884_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram1884_left := by decide +kernel

private def box27686_31_gram1884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1884_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram1884_right : Option (Grid 12) := box27686_31_gram1884_rightRows.map Grid.ofRows
private theorem box27686_31_gram1884_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1884_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram1884_right := by decide +kernel

private def box27686_31_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1884_left.bind (run row27686Orientation.signs 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031))).map Grid.toRows)
private def box27686_31_gram1885_run0 : Option (Grid 12) := box27686_31_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1885_run0_eq : (box27686_31_gram1884_left.bind (run row27686Orientation.signs 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031)) = box27686_31_gram1885_run0 := by decide +kernel

private theorem box27686_31_gram1885_run : box27686_31_gram1884_left.bind (run row27686Orientation.signs 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031) = box27686_31_gram1885_run0 :=
  box27686_31_gram1885_run0_eq

def box27686_31_gram1885 : Tree 12 := .close 18 0x93a8a39898a3a98398a0a9409840a3758493a073807375a1a471a3715371437175317031
private theorem box27686_31_gram1885_checked : box27686_31_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1884_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1885_run (by decide +kernel)

private def box27686_31_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1884_right.bind (run row27686Orientation.signs 25 0x807387a084a0807387a08073765387a063208073a051503160216152537152717051403187a375a152a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram1886_run0 : Option (Grid 12) := box27686_31_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1886_run0_eq : (box27686_31_gram1884_right.bind (run row27686Orientation.signs 25 0x807387a084a0807387a08073765387a063208073a051503160216152537152717051403187a375a152a1a471a37143717031)) = box27686_31_gram1886_run0 := by decide +kernel

private theorem box27686_31_gram1886_run : box27686_31_gram1884_right.bind (run row27686Orientation.signs 25 0x807387a084a0807387a08073765387a063208073a051503160216152537152717051403187a375a152a1a471a37143717031) = box27686_31_gram1886_run0 :=
  box27686_31_gram1886_run0_eq

private def box27686_31_gram1886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1886_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram1886_left : Option (Grid 12) := box27686_31_gram1886_leftRows.map Grid.ofRows
private theorem box27686_31_gram1886_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1886_run0 0 0 3 7 (86676767153146) false = box27686_31_gram1886_left := by decide +kernel

private def box27686_31_gram1886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1886_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram1886_right : Option (Grid 12) := box27686_31_gram1886_rightRows.map Grid.ofRows
private theorem box27686_31_gram1886_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1886_run0 0 0 3 7 (86676767153146) true = box27686_31_gram1886_right := by decide +kernel

private def box27686_31_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1886_left.bind (run row27686Orientation.signs 11 0x87a18731819391739174978387a18193914343719840))).map Grid.toRows)
private def box27686_31_gram1887_run0 : Option (Grid 12) := box27686_31_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1887_run0_eq : (box27686_31_gram1886_left.bind (run row27686Orientation.signs 11 0x87a18731819391739174978387a18193914343719840)) = box27686_31_gram1887_run0 := by decide +kernel

private theorem box27686_31_gram1887_run : box27686_31_gram1886_left.bind (run row27686Orientation.signs 11 0x87a18731819391739174978387a18193914343719840) = box27686_31_gram1887_run0 :=
  box27686_31_gram1887_run0_eq

def box27686_31_gram1887 : Tree 12 := .close 11 0x87a18731819391739174978387a18193914343719840
private theorem box27686_31_gram1887_checked : box27686_31_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1886_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1887_run (by decide +kernel)

private def box27686_31_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1886_right.bind (run row27686Orientation.signs 32 0x98b69675978387a1957197418621762198402130321086b996b861759174819397838673827391738073762187a084a0849096709840974087402130632032109174978380736073615287a152a14031762184a0615021306320849381935273a073807360735073914363727632a37163715371437132717531703187a09840))).map Grid.toRows)
private def box27686_31_gram1888_run0 : Option (Grid 12) := box27686_31_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1888_run0_eq : (box27686_31_gram1886_right.bind (run row27686Orientation.signs 32 0x98b69675978387a1957197418621762198402130321086b996b861759174819397838673827391738073762187a084a0849096709840974087402130632032109174978380736073615287a152a14031762184a0615021306320849381935273a073807360735073914363727632a37163715371437132717531703187a09840)) = box27686_31_gram1888_run0 := by decide +kernel

private def box27686_31_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1888_run0.bind (run row27686Orientation.signs 32 0x98b69675978387a1957197418621762198402130321086b996b861759174819397838673827391738073762187a084a084909670984097408740213063203210))).map Grid.toRows)
private def box27686_31_gram1888_run32 : Option (Grid 12) := box27686_31_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1888_run32_eq : (box27686_31_gram1888_run0.bind (run row27686Orientation.signs 32 0x98b69675978387a1957197418621762198402130321086b996b861759174819397838673827391738073762187a084a084909670984097408740213063203210)) = box27686_31_gram1888_run32 := by decide +kernel

private theorem box27686_31_gram1888_run : box27686_31_gram1886_right.bind (run row27686Orientation.signs 64 0x98b69675978387a1957197418621762198402130321086b996b861759174819397838673827391738073762187a084a0849096709840974087402130632032109174978380736073615287a152a14031762184a0615021306320849381935273a073807360735073914363727632a37163715371437132717531703187a09840) = box27686_31_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x98b69675978387a1957197418621762198402130321086b996b861759174819397838673827391738073762187a084a0849096709840974087402130632032109174978380736073615287a152a14031762184a0615021306320849381935273a073807360735073914363727632a37163715371437132717531703187a09840 box27686_31_gram1888_run0_eq (box27686_31_gram1888_run32_eq)

def box27686_31_gram1888 : Tree 12 := .close 64 0x98b69675978387a1957197418621762198402130321086b996b861759174819397838673827391738073762187a084a0849096709840974087402130632032109174978380736073615287a152a14031762184a0615021306320849381935273a073807360735073914363727632a37163715371437132717531703187a09840
private theorem box27686_31_gram1888_checked : box27686_31_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1886_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1888_run (by decide +kernel)

def box27686_31_gram1886 : Tree 12 := .split 25 0x807387a084a0807387a08073765387a063208073a051503160216152537152717051403187a375a152a1a471a37143717031 3 7 (86676767153146) box27686_31_gram1887 box27686_31_gram1888
private theorem box27686_31_gram1886_checked : box27686_31_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1884_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1886_run box27686_31_gram1886_left_eq box27686_31_gram1886_right_eq box27686_31_gram1887_checked box27686_31_gram1888_checked

def box27686_31_gram1884 : Tree 12 := .split 7 0x4031435184a775a154a1a471a051 1 7 (-84797596348971) box27686_31_gram1885 box27686_31_gram1886
private theorem box27686_31_gram1884_checked : box27686_31_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1880_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1884_run box27686_31_gram1884_left_eq box27686_31_gram1884_right_eq box27686_31_gram1885_checked box27686_31_gram1886_checked

def box27686_31_gram1880 : Tree 12 := .split 11 0x32102130321021303210213032102130437132718731 1 10 (108857933793623) box27686_31_gram1881 box27686_31_gram1884
private theorem box27686_31_gram1880_checked : box27686_31_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1872_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1880_run box27686_31_gram1880_left_eq box27686_31_gram1880_right_eq box27686_31_gram1881_checked box27686_31_gram1884_checked

def box27686_31_gram1872 : Tree 12 := .split 7 0x43519541507375a154a1a4717031 3 7 (80818572367608) box27686_31_gram1873 box27686_31_gram1880
private theorem box27686_31_gram1872_checked : box27686_31_gram1872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1868_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1872_run box27686_31_gram1872_left_eq box27686_31_gram1872_right_eq box27686_31_gram1873_checked box27686_31_gram1880_checked

def box27686_31_gram1868 : Tree 12 := .split 0 0x0 1 7 (-95671894793167) box27686_31_gram1869 box27686_31_gram1872
private theorem box27686_31_gram1868_checked : box27686_31_gram1868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1854_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1868_run box27686_31_gram1868_left_eq box27686_31_gram1868_right_eq box27686_31_gram1869_checked box27686_31_gram1872_checked

def box27686_31_gram1854 : Tree 12 := .split 0 0x0 1 10 (97653386698533) box27686_31_gram1855 box27686_31_gram1868
private theorem box27686_31_gram1854_checked : box27686_31_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1853_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1854_run box27686_31_gram1854_left_eq box27686_31_gram1854_right_eq box27686_31_gram1855_checked box27686_31_gram1868_checked

private def box27686_31_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1853_right.bind (run row27686Orientation.signs 22 0x5021213032107132437187319231703121303210713270322130321021303210923082302130a27391733271))).map Grid.toRows)
private def box27686_31_gram1889_run0 : Option (Grid 12) := box27686_31_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1889_run0_eq : (box27686_31_gram1853_right.bind (run row27686Orientation.signs 22 0x5021213032107132437187319231703121303210713270322130321021303210923082302130a27391733271)) = box27686_31_gram1889_run0 := by decide +kernel

private theorem box27686_31_gram1889_run : box27686_31_gram1853_right.bind (run row27686Orientation.signs 22 0x5021213032107132437187319231703121303210713270322130321021303210923082302130a27391733271) = box27686_31_gram1889_run0 :=
  box27686_31_gram1889_run0_eq

private def box27686_31_gram1889_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1889_run0 0 0 1 10 (97653386698533) false).map Grid.toRows)
private def box27686_31_gram1889_left : Option (Grid 12) := box27686_31_gram1889_leftRows.map Grid.ofRows
private theorem box27686_31_gram1889_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1889_run0 0 0 1 10 (97653386698533) false = box27686_31_gram1889_left := by decide +kernel

private def box27686_31_gram1889_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1889_run0 0 0 1 10 (97653386698533) true).map Grid.toRows)
private def box27686_31_gram1889_right : Option (Grid 12) := box27686_31_gram1889_rightRows.map Grid.ofRows
private theorem box27686_31_gram1889_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1889_run0 0 0 1 10 (97653386698533) true = box27686_31_gram1889_right := by decide +kernel

private def box27686_31_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1889_left.bind (run row27686Orientation.signs 29 0x873171a8819387a19810917497838173807387a1872198a0a983807387a2983282a1a9408273403187a3a0734351a32154a1a471a271a051a941))).map Grid.toRows)
private def box27686_31_gram1890_run0 : Option (Grid 12) := box27686_31_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1890_run0_eq : (box27686_31_gram1889_left.bind (run row27686Orientation.signs 29 0x873171a8819387a19810917497838173807387a1872198a0a983807387a2983282a1a9408273403187a3a0734351a32154a1a471a271a051a941)) = box27686_31_gram1890_run0 := by decide +kernel

private theorem box27686_31_gram1890_run : box27686_31_gram1889_left.bind (run row27686Orientation.signs 29 0x873171a8819387a19810917497838173807387a1872198a0a983807387a2983282a1a9408273403187a3a0734351a32154a1a471a271a051a941) = box27686_31_gram1890_run0 :=
  box27686_31_gram1890_run0_eq

def box27686_31_gram1890 : Tree 12 := .close 29 0x873171a8819387a19810917497838173807387a1872198a0a983807387a2983282a1a9408273403187a3a0734351a32154a1a471a271a051a941
private theorem box27686_31_gram1890_checked : box27686_31_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1889_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1890_run (by decide +kernel)

private def box27686_31_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1889_right.bind (run row27686Orientation.signs 9 0x61734351a321632054a1a471a271a0516021))).map Grid.toRows)
private def box27686_31_gram1891_run0 : Option (Grid 12) := box27686_31_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1891_run0_eq : (box27686_31_gram1889_right.bind (run row27686Orientation.signs 9 0x61734351a321632054a1a471a271a0516021)) = box27686_31_gram1891_run0 := by decide +kernel

private theorem box27686_31_gram1891_run : box27686_31_gram1889_right.bind (run row27686Orientation.signs 9 0x61734351a321632054a1a471a271a0516021) = box27686_31_gram1891_run0 :=
  box27686_31_gram1891_run0_eq

private def box27686_31_gram1891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1891_run0 0 0 1 7 (-88946883548578) false).map Grid.toRows)
private def box27686_31_gram1891_left : Option (Grid 12) := box27686_31_gram1891_leftRows.map Grid.ofRows
private theorem box27686_31_gram1891_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1891_run0 0 0 1 7 (-88946883548578) false = box27686_31_gram1891_left := by decide +kernel

private def box27686_31_gram1891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1891_run0 0 0 1 7 (-88946883548578) true).map Grid.toRows)
private def box27686_31_gram1891_right : Option (Grid 12) := box27686_31_gram1891_rightRows.map Grid.ofRows
private theorem box27686_31_gram1891_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1891_run0 0 0 1 7 (-88946883548578) true = box27686_31_gram1891_right := by decide +kernel

private def box27686_31_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1891_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_31_gram1892_run0 : Option (Grid 12) := box27686_31_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1892_run0_eq : (box27686_31_gram1891_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_31_gram1892_run0 := by decide +kernel

private theorem box27686_31_gram1892_run : box27686_31_gram1891_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_31_gram1892_run0 :=
  box27686_31_gram1892_run0_eq

def box27686_31_gram1892 : Tree 12 := .close 1 0x3271
private theorem box27686_31_gram1892_checked : box27686_31_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1891_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1892_run (by decide +kernel)

private def box27686_31_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1891_right.bind (run row27686Orientation.signs 32 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a08493a98380434031a62184a0984061a58493804343514031a62184a0a0738073547143514031a32187a0983084a7a073807375a154a1a4714371a27197417031))).map Grid.toRows)
private def box27686_31_gram1893_run0 : Option (Grid 12) := box27686_31_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1893_run0_eq : (box27686_31_gram1891_right.bind (run row27686Orientation.signs 32 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a08493a98380434031a62184a0984061a58493804343514031a62184a0a0738073547143514031a32187a0983084a7a073807375a154a1a4714371a27197417031)) = box27686_31_gram1893_run0 := by decide +kernel

private def box27686_31_gram1893_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1893_run0.bind (run row27686Orientation.signs 32 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a0))).map Grid.toRows)
private def box27686_31_gram1893_run32 : Option (Grid 12) := box27686_31_gram1893_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1893_run32_eq : (box27686_31_gram1893_run0.bind (run row27686Orientation.signs 32 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a0)) = box27686_31_gram1893_run32 := by decide +kernel

private def box27686_31_gram1893_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1893_run32.bind (run row27686Orientation.signs 22 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a58043))).map Grid.toRows)
private def box27686_31_gram1893_run64 : Option (Grid 12) := box27686_31_gram1893_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1893_run64_eq : (box27686_31_gram1893_run32.bind (run row27686Orientation.signs 22 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a58043)) = box27686_31_gram1893_run64 := by decide +kernel

private theorem box27686_31_gram1893_run : box27686_31_gram1891_right.bind (run row27686Orientation.signs 86 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a08493a98380434031a62184a0984061a58493804343514031a62184a0a0738073547143514031a32187a0983084a7a073807375a154a1a4714371a27197417031) = box27686_31_gram1893_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a08493a98380434031a62184a0984061a58493804343514031a62184a0a0738073547143514031a32187a0983084a7a073807375a154a1a4714371a27197417031 box27686_31_gram1893_run0_eq (run_from_eq row27686Orientation.signs 32 22 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a0 box27686_31_gram1893_run32_eq (box27686_31_gram1893_run64_eq))

private def box27686_31_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1893_run64 0 0 3 7 (104251351509759) false).map Grid.toRows)
private def box27686_31_gram1893_left : Option (Grid 12) := box27686_31_gram1893_leftRows.map Grid.ofRows
private theorem box27686_31_gram1893_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1893_run64 0 0 3 7 (104251351509759) false = box27686_31_gram1893_left := by decide +kernel

private def box27686_31_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1893_run64 0 0 3 7 (104251351509759) true).map Grid.toRows)
private def box27686_31_gram1893_right : Option (Grid 12) := box27686_31_gram1893_rightRows.map Grid.ofRows
private theorem box27686_31_gram1893_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1893_run64 0 0 3 7 (104251351509759) true = box27686_31_gram1893_right := by decide +kernel

private def box27686_31_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1893_left.bind (run row27686Orientation.signs 26 0x98b696a598a395a3a983a38282a195718261862182a0a94086b996b898b6a073807381a29671826170318621762187a082a09840))).map Grid.toRows)
private def box27686_31_gram1894_run0 : Option (Grid 12) := box27686_31_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1894_run0_eq : (box27686_31_gram1893_left.bind (run row27686Orientation.signs 26 0x98b696a598a395a3a983a38282a195718261862182a0a94086b996b898b6a073807381a29671826170318621762187a082a09840)) = box27686_31_gram1894_run0 := by decide +kernel

private theorem box27686_31_gram1894_run : box27686_31_gram1893_left.bind (run row27686Orientation.signs 26 0x98b696a598a395a3a983a38282a195718261862182a0a94086b996b898b6a073807381a29671826170318621762187a082a09840) = box27686_31_gram1894_run0 :=
  box27686_31_gram1894_run0_eq

def box27686_31_gram1894 : Tree 12 := .close 26 0x98b696a598a395a3a983a38282a195718261862182a0a94086b996b898b6a073807381a29671826170318621762187a082a09840
private theorem box27686_31_gram1894_checked : box27686_31_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1893_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1894_run (by decide +kernel)

private def box27686_31_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1893_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_31_gram1895_run0 : Option (Grid 12) := box27686_31_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1895_run0_eq : (box27686_31_gram1893_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_31_gram1895_run0 := by decide +kernel

private theorem box27686_31_gram1895_run : box27686_31_gram1893_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_31_gram1895_run0 :=
  box27686_31_gram1895_run0_eq

def box27686_31_gram1895 : Tree 12 := .close 2 0x71a57531
private theorem box27686_31_gram1895_checked : box27686_31_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1893_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1895_run (by decide +kernel)

def box27686_31_gram1893 : Tree 12 := .split 86 0x86b996b861a580438261a621862184a082a0984086b996b880439671862184a082a0984086b996b861a580439671a621862184a082a0984086b996b861a580439671a6218621762184a082a0984061a58043a62184a061a58043a62184a061a58043a62184a061a5804384a08493a98380434031a62184a0984061a58493804343514031a62184a0a0738073547143514031a32187a0983084a7a073807375a154a1a4714371a27197417031 3 7 (104251351509759) box27686_31_gram1894 box27686_31_gram1895
private theorem box27686_31_gram1893_checked : box27686_31_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1891_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1893_run box27686_31_gram1893_left_eq box27686_31_gram1893_right_eq box27686_31_gram1894_checked box27686_31_gram1895_checked

def box27686_31_gram1891 : Tree 12 := .split 9 0x61734351a321632054a1a471a271a0516021 1 7 (-88946883548578) box27686_31_gram1892 box27686_31_gram1893
private theorem box27686_31_gram1891_checked : box27686_31_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1889_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1891_run box27686_31_gram1891_left_eq box27686_31_gram1891_right_eq box27686_31_gram1892_checked box27686_31_gram1893_checked

def box27686_31_gram1889 : Tree 12 := .split 22 0x5021213032107132437187319231703121303210713270322130321021303210923082302130a27391733271 1 10 (97653386698533) box27686_31_gram1890 box27686_31_gram1891
private theorem box27686_31_gram1889_checked : box27686_31_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1853_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1889_run box27686_31_gram1889_left_eq box27686_31_gram1889_right_eq box27686_31_gram1890_checked box27686_31_gram1891_checked

def box27686_31_gram1853 : Tree 12 := .split 5 0x32102130321021733271 3 7 (92534961938684) box27686_31_gram1854 box27686_31_gram1889
theorem box27686_31_gram1853_checked : box27686_31_gram1853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1852_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1853_run box27686_31_gram1853_left_eq box27686_31_gram1853_right_eq box27686_31_gram1854_checked box27686_31_gram1889_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

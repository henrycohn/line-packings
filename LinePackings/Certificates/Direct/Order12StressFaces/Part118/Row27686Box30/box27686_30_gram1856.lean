module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1848_right.bind (run row27686Orientation.signs 5 0x7653637275a176517031))).map Grid.toRows)
private def box27686_30_gram1856_run0 : Option (Grid 12) := box27686_30_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1856_run0_eq : (box27686_30_gram1848_right.bind (run row27686Orientation.signs 5 0x7653637275a176517031)) = box27686_30_gram1856_run0 := by decide +kernel

private theorem box27686_30_gram1856_run : box27686_30_gram1848_right.bind (run row27686Orientation.signs 5 0x7653637275a176517031) = box27686_30_gram1856_run0 :=
  box27686_30_gram1856_run0_eq

private def box27686_30_gram1856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1856_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1856_left : Option (Grid 12) := box27686_30_gram1856_leftRows.map Grid.ofRows
private theorem box27686_30_gram1856_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1856_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1856_left := by decide +kernel

private def box27686_30_gram1856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1856_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1856_right : Option (Grid 12) := box27686_30_gram1856_rightRows.map Grid.ofRows
private theorem box27686_30_gram1856_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1856_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1856_right := by decide +kernel

private def box27686_30_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1856_left.bind (run row27686Orientation.signs 15 0x762161a58173a6537653635287a15273217332706372a371537170313270))).map Grid.toRows)
private def box27686_30_gram1857_run0 : Option (Grid 12) := box27686_30_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1857_run0_eq : (box27686_30_gram1856_left.bind (run row27686Orientation.signs 15 0x762161a58173a6537653635287a15273217332706372a371537170313270)) = box27686_30_gram1857_run0 := by decide +kernel

private theorem box27686_30_gram1857_run : box27686_30_gram1856_left.bind (run row27686Orientation.signs 15 0x762161a58173a6537653635287a15273217332706372a371537170313270) = box27686_30_gram1857_run0 :=
  box27686_30_gram1857_run0_eq

private def box27686_30_gram1857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1857_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram1857_left : Option (Grid 12) := box27686_30_gram1857_leftRows.map Grid.ofRows
private theorem box27686_30_gram1857_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1857_run0 0 0 1 10 (91626854615041) false = box27686_30_gram1857_left := by decide +kernel

private def box27686_30_gram1857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1857_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram1857_right : Option (Grid 12) := box27686_30_gram1857_rightRows.map Grid.ofRows
private theorem box27686_30_gram1857_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1857_run0 0 0 1 10 (91626854615041) true = box27686_30_gram1857_right := by decide +kernel

private def box27686_30_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1857_left.bind (run row27686Orientation.signs 32 0x96b861758671762161757621617597837621984061758173807387a184a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1858_run0 : Option (Grid 12) := box27686_30_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1858_run0_eq : (box27686_30_gram1857_left.bind (run row27686Orientation.signs 32 0x96b861758671762161757621617597837621984061758173807387a184a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a371)) = box27686_30_gram1858_run0 := by decide +kernel

private def box27686_30_gram1858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1858_run0.bind (run row27686Orientation.signs 4 0x96b8617586717621))).map Grid.toRows)
private def box27686_30_gram1858_run32 : Option (Grid 12) := box27686_30_gram1858_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1858_run32_eq : (box27686_30_gram1858_run0.bind (run row27686Orientation.signs 4 0x96b8617586717621)) = box27686_30_gram1858_run32 := by decide +kernel

private theorem box27686_30_gram1858_run : box27686_30_gram1857_left.bind (run row27686Orientation.signs 36 0x96b861758671762161757621617597837621984061758173807387a184a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a371) = box27686_30_gram1858_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x96b861758671762161757621617597837621984061758173807387a184a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a371 box27686_30_gram1858_run0_eq (box27686_30_gram1858_run32_eq)

private def box27686_30_gram1858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1858_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1858_left : Option (Grid 12) := box27686_30_gram1858_leftRows.map Grid.ofRows
private theorem box27686_30_gram1858_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1858_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram1858_left := by decide +kernel

private def box27686_30_gram1858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1858_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1858_right : Option (Grid 12) := box27686_30_gram1858_rightRows.map Grid.ofRows
private theorem box27686_30_gram1858_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1858_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram1858_right := by decide +kernel

private def box27686_30_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1858_left.bind (run row27686Orientation.signs 18 0x70627681608186b996b898b696756175957497838173807387a175a18671547170317621))).map Grid.toRows)
private def box27686_30_gram1859_run0 : Option (Grid 12) := box27686_30_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1859_run0_eq : (box27686_30_gram1858_left.bind (run row27686Orientation.signs 18 0x70627681608186b996b898b696756175957497838173807387a175a18671547170317621)) = box27686_30_gram1859_run0 := by decide +kernel

private theorem box27686_30_gram1859_run : box27686_30_gram1858_left.bind (run row27686Orientation.signs 18 0x70627681608186b996b898b696756175957497838173807387a175a18671547170317621) = box27686_30_gram1859_run0 :=
  box27686_30_gram1859_run0_eq

def box27686_30_gram1859 : Tree 12 := .close 18 0x70627681608186b996b898b696756175957497838173807387a175a18671547170317621
private theorem box27686_30_gram1859_checked : box27686_30_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1858_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1859_run (by decide +kernel)

private def box27686_30_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1858_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a18671405195415031762121a086b996b898b66175a27381732173a073914387a175a1967186715471a3715371437170317621))).map Grid.toRows)
private def box27686_30_gram1860_run0 : Option (Grid 12) := box27686_30_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1860_run0_eq : (box27686_30_gram1858_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a18671405195415031762121a086b996b898b66175a27381732173a073914387a175a1967186715471a3715371437170317621)) = box27686_30_gram1860_run0 := by decide +kernel

private theorem box27686_30_gram1860_run : box27686_30_gram1858_right.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a18671405195415031762121a086b996b898b66175a27381732173a073914387a175a1967186715471a3715371437170317621) = box27686_30_gram1860_run0 :=
  box27686_30_gram1860_run0_eq

def box27686_30_gram1860 : Tree 12 := .close 32 0x409898b696759783807387a184a18671405195415031762121a086b996b898b66175a27381732173a073914387a175a1967186715471a3715371437170317621
private theorem box27686_30_gram1860_checked : box27686_30_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1858_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1860_run (by decide +kernel)

def box27686_30_gram1858 : Tree 12 := .split 36 0x96b861758671762161757621617597837621984061758173807387a184a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a371 1 7 (-35352679045231) box27686_30_gram1859 box27686_30_gram1860
private theorem box27686_30_gram1858_checked : box27686_30_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1857_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1858_run box27686_30_gram1858_left_eq box27686_30_gram1858_right_eq box27686_30_gram1859_checked box27686_30_gram1860_checked

private def box27686_30_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1857_right.bind (run row27686Orientation.signs 32 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762184a061755273817380735073914387a153714051762184a743a761758173a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1861_run0 : Option (Grid 12) := box27686_30_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1861_run0_eq : (box27686_30_gram1857_right.bind (run row27686Orientation.signs 32 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762184a061755273817380735073914387a153714051762184a743a761758173a073507387a175a154a1a471a371)) = box27686_30_gram1861_run0 := by decide +kernel

private def box27686_30_gram1861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1861_run0.bind (run row27686Orientation.signs 32 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a18671))).map Grid.toRows)
private def box27686_30_gram1861_run32 : Option (Grid 12) := box27686_30_gram1861_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1861_run32_eq : (box27686_30_gram1861_run0.bind (run row27686Orientation.signs 32 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a18671)) = box27686_30_gram1861_run32 := by decide +kernel

private def box27686_30_gram1861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1861_run32.bind (run row27686Orientation.signs 6 0x8562826186b996b898b685a1))).map Grid.toRows)
private def box27686_30_gram1861_run64 : Option (Grid 12) := box27686_30_gram1861_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1861_run64_eq : (box27686_30_gram1861_run32.bind (run row27686Orientation.signs 6 0x8562826186b996b898b685a1)) = box27686_30_gram1861_run64 := by decide +kernel

private theorem box27686_30_gram1861_run : box27686_30_gram1857_right.bind (run row27686Orientation.signs 70 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762184a061755273817380735073914387a153714051762184a743a761758173a073507387a175a154a1a471a371) = box27686_30_gram1861_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762184a061755273817380735073914387a153714051762184a743a761758173a073507387a175a154a1a471a371 box27686_30_gram1861_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a18671 box27686_30_gram1861_run32_eq (box27686_30_gram1861_run64_eq))

def box27686_30_gram1861 : Tree 12 := .close 70 0x8562826186b996b898b685a196718671762186b996b898b6617597838573827387a1967186717621984096b898b66175978384a1967186717621984096b8617597838173807387a184a186717621984061758173807387a184a140515031762184a061755273817380735073914387a153714051762184a743a761758173a073507387a175a154a1a471a371
private theorem box27686_30_gram1861_checked : box27686_30_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1857_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1861_run (by decide +kernel)

def box27686_30_gram1857 : Tree 12 := .split 15 0x762161a58173a6537653635287a15273217332706372a371537170313270 1 10 (91626854615041) box27686_30_gram1858 box27686_30_gram1861
private theorem box27686_30_gram1857_checked : box27686_30_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1856_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1857_run box27686_30_gram1857_left_eq box27686_30_gram1857_right_eq box27686_30_gram1858_checked box27686_30_gram1861_checked

private def box27686_30_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1856_right.bind (run row27686Orientation.signs 6 0x217363723270765353717031))).map Grid.toRows)
private def box27686_30_gram1862_run0 : Option (Grid 12) := box27686_30_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1862_run0_eq : (box27686_30_gram1856_right.bind (run row27686Orientation.signs 6 0x217363723270765353717031)) = box27686_30_gram1862_run0 := by decide +kernel

private theorem box27686_30_gram1862_run : box27686_30_gram1856_right.bind (run row27686Orientation.signs 6 0x217363723270765353717031) = box27686_30_gram1862_run0 :=
  box27686_30_gram1862_run0_eq

private def box27686_30_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1862_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram1862_left : Option (Grid 12) := box27686_30_gram1862_leftRows.map Grid.ofRows
private theorem box27686_30_gram1862_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1862_run0 0 0 1 10 (91626854615041) false = box27686_30_gram1862_left := by decide +kernel

private def box27686_30_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1862_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram1862_right : Option (Grid 12) := box27686_30_gram1862_rightRows.map Grid.ofRows
private theorem box27686_30_gram1862_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1862_run0 0 0 1 10 (91626854615041) true = box27686_30_gram1862_right := by decide +kernel

private def box27686_30_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1862_left.bind (run row27686Orientation.signs 32 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175817387a176216175762161a58173a6539143635287a1537143a7617552738173765387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram1863_run0 : Option (Grid 12) := box27686_30_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1863_run0_eq : (box27686_30_gram1862_left.bind (run row27686Orientation.signs 32 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175817387a176216175762161a58173a6539143635287a1537143a7617552738173765387a175a1a471a371)) = box27686_30_gram1863_run0 := by decide +kernel

private def box27686_30_gram1863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1863_run0.bind (run row27686Orientation.signs 32 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621))).map Grid.toRows)
private def box27686_30_gram1863_run32 : Option (Grid 12) := box27686_30_gram1863_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1863_run32_eq : (box27686_30_gram1863_run0.bind (run row27686Orientation.signs 32 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621)) = box27686_30_gram1863_run32 := by decide +kernel

private def box27686_30_gram1863_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1863_run32.bind (run row27686Orientation.signs 21 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173))).map Grid.toRows)
private def box27686_30_gram1863_run64 : Option (Grid 12) := box27686_30_gram1863_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1863_run64_eq : (box27686_30_gram1863_run32.bind (run row27686Orientation.signs 21 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173)) = box27686_30_gram1863_run64 := by decide +kernel

private theorem box27686_30_gram1863_run : box27686_30_gram1862_left.bind (run row27686Orientation.signs 85 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175817387a176216175762161a58173a6539143635287a1537143a7617552738173765387a175a1a471a371) = box27686_30_gram1863_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175817387a176216175762161a58173a6539143635287a1537143a7617552738173765387a175a1a471a371 box27686_30_gram1863_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621 box27686_30_gram1863_run32_eq (box27686_30_gram1863_run64_eq))

private def box27686_30_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1863_run64 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram1863_left : Option (Grid 12) := box27686_30_gram1863_leftRows.map Grid.ofRows
private theorem box27686_30_gram1863_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1863_run64 0 0 1 7 (-35352679045231) false = box27686_30_gram1863_left := by decide +kernel

private def box27686_30_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1863_run64 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram1863_right : Option (Grid 12) := box27686_30_gram1863_rightRows.map Grid.ofRows
private theorem box27686_30_gram1863_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1863_run64 0 0 1 7 (-35352679045231) true = box27686_30_gram1863_right := by decide +kernel

private def box27686_30_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1863_left.bind (run row27686Orientation.signs 18 0x819798b696759574917487a395a3a9839783817387a175a186715471a371537176219830))).map Grid.toRows)
private def box27686_30_gram1864_run0 : Option (Grid 12) := box27686_30_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1864_run0_eq : (box27686_30_gram1863_left.bind (run row27686Orientation.signs 18 0x819798b696759574917487a395a3a9839783817387a175a186715471a371537176219830)) = box27686_30_gram1864_run0 := by decide +kernel

private theorem box27686_30_gram1864_run : box27686_30_gram1863_left.bind (run row27686Orientation.signs 18 0x819798b696759574917487a395a3a9839783817387a175a186715471a371537176219830) = box27686_30_gram1864_run0 :=
  box27686_30_gram1864_run0_eq

def box27686_30_gram1864 : Tree 12 := .close 18 0x819798b696759574917487a395a3a9839783817387a175a186715471a371537176219830
private theorem box27686_30_gram1864_checked : box27686_30_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1863_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1864_run (by decide +kernel)

private def box27686_30_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1863_right.bind (run row27686Orientation.signs 8 0x86b996b898b698a396718671a3717621))).map Grid.toRows)
private def box27686_30_gram1865_run0 : Option (Grid 12) := box27686_30_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1865_run0_eq : (box27686_30_gram1863_right.bind (run row27686Orientation.signs 8 0x86b996b898b698a396718671a3717621)) = box27686_30_gram1865_run0 := by decide +kernel

private theorem box27686_30_gram1865_run : box27686_30_gram1863_right.bind (run row27686Orientation.signs 8 0x86b996b898b698a396718671a3717621) = box27686_30_gram1865_run0 :=
  box27686_30_gram1865_run0_eq

def box27686_30_gram1865 : Tree 12 := .close 8 0x86b996b898b698a396718671a3717621
private theorem box27686_30_gram1865_checked : box27686_30_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1863_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1865_run (by decide +kernel)

def box27686_30_gram1863 : Tree 12 := .split 85 0x86b996b898b66175a97481939783807387a196718671762186b996b898b6983096b898b6617597838173807387a1967186717621983096b898b6617597838173807396718671762196b898b66175978387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a176216175817387a176216175762161a58173a6539143635287a1537143a7617552738173765387a175a1a471a371 1 7 (-35352679045231) box27686_30_gram1864 box27686_30_gram1865
private theorem box27686_30_gram1863_checked : box27686_30_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1862_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1863_run box27686_30_gram1863_left_eq box27686_30_gram1863_right_eq box27686_30_gram1864_checked box27686_30_gram1865_checked

private def box27686_30_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1862_right.bind (run row27686Orientation.signs 32 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a7a67552738173a07387a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram1866_run0 : Option (Grid 12) := box27686_30_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1866_run0_eq : (box27686_30_gram1862_right.bind (run row27686Orientation.signs 32 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a7a67552738173a07387a175a1a471a371)) = box27686_30_gram1866_run0 := by decide +kernel

private def box27686_30_gram1866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1866_run0.bind (run row27686Orientation.signs 32 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173))).map Grid.toRows)
private def box27686_30_gram1866_run32 : Option (Grid 12) := box27686_30_gram1866_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1866_run32_eq : (box27686_30_gram1866_run0.bind (run row27686Orientation.signs 32 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173)) = box27686_30_gram1866_run32 := by decide +kernel

private def box27686_30_gram1866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1866_run32.bind (run row27686Orientation.signs 18 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b8))).map Grid.toRows)
private def box27686_30_gram1866_run64 : Option (Grid 12) := box27686_30_gram1866_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1866_run64_eq : (box27686_30_gram1866_run32.bind (run row27686Orientation.signs 18 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b8)) = box27686_30_gram1866_run64 := by decide +kernel

private theorem box27686_30_gram1866_run : box27686_30_gram1862_right.bind (run row27686Orientation.signs 82 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a7a67552738173a07387a175a1a471a371) = box27686_30_gram1866_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a7a67552738173a07387a175a1a471a371 box27686_30_gram1866_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173 box27686_30_gram1866_run32_eq (box27686_30_gram1866_run64_eq))

def box27686_30_gram1866 : Tree 12 := .close 82 0x631063b961a960a996b8b39898b6a974a98397836072a6817681a6719671867186b996b898b66175967186717621983086b996b898b661759783807387a1967186717621983096b898b6617597838173807387a1967186717621983096b8617597838173807387a186717621983061758173807387a176216175817387a1762161a561758173a65376539143635287a1537143a7a67552738173a07387a175a1a471a371
private theorem box27686_30_gram1866_checked : box27686_30_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1862_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1866_run (by decide +kernel)

def box27686_30_gram1862 : Tree 12 := .split 6 0x217363723270765353717031 1 10 (91626854615041) box27686_30_gram1863 box27686_30_gram1866
private theorem box27686_30_gram1862_checked : box27686_30_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1856_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1862_run box27686_30_gram1862_left_eq box27686_30_gram1862_right_eq box27686_30_gram1863_checked box27686_30_gram1866_checked

def box27686_30_gram1856 : Tree 12 := .split 5 0x7653637275a176517031 3 7 (86332350202833) box27686_30_gram1857 box27686_30_gram1862
theorem box27686_30_gram1856_checked : box27686_30_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1848_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1856_run box27686_30_gram1856_left_eq box27686_30_gram1856_right_eq box27686_30_gram1857_checked box27686_30_gram1862_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

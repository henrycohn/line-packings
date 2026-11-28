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
private def box27686_22_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1838_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_22_gram1854_run0 : Option (Grid 12) := box27686_22_gram1854_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1854_run0_eq : (box27686_22_gram1838_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_22_gram1854_run0 := by decide +kernel

private theorem box27686_22_gram1854_run : box27686_22_gram1838_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_22_gram1854_run0 :=
  box27686_22_gram1854_run0_eq

private def box27686_22_gram1854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1854_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1854_left : Option (Grid 12) := box27686_22_gram1854_leftRows.map Grid.ofRows
private theorem box27686_22_gram1854_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1854_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1854_left := by decide +kernel

private def box27686_22_gram1854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1854_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1854_right : Option (Grid 12) := box27686_22_gram1854_rightRows.map Grid.ofRows
private theorem box27686_22_gram1854_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1854_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1854_right := by decide +kernel

private def box27686_22_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1854_left.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_22_gram1855_run0 : Option (Grid 12) := box27686_22_gram1855_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1855_run0_eq : (box27686_22_gram1854_left.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_22_gram1855_run0 := by decide +kernel

private theorem box27686_22_gram1855_run : box27686_22_gram1854_left.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_22_gram1855_run0 :=
  box27686_22_gram1855_run0_eq

private def box27686_22_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1855_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1855_left : Option (Grid 12) := box27686_22_gram1855_leftRows.map Grid.ofRows
private theorem box27686_22_gram1855_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1855_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1855_left := by decide +kernel

private def box27686_22_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1855_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1855_right : Option (Grid 12) := box27686_22_gram1855_rightRows.map Grid.ofRows
private theorem box27686_22_gram1855_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1855_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1855_right := by decide +kernel

private def box27686_22_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1855_left.bind (run row27686Orientation.signs 13 0x7653637232707653637254715371403143a787a375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1856_run0 : Option (Grid 12) := box27686_22_gram1856_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1856_run0_eq : (box27686_22_gram1855_left.bind (run row27686Orientation.signs 13 0x7653637232707653637254715371403143a787a375a1a471a371)) = box27686_22_gram1856_run0 := by decide +kernel

private theorem box27686_22_gram1856_run : box27686_22_gram1855_left.bind (run row27686Orientation.signs 13 0x7653637232707653637254715371403143a787a375a1a471a371) = box27686_22_gram1856_run0 :=
  box27686_22_gram1856_run0_eq

private def box27686_22_gram1856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1856_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1856_left : Option (Grid 12) := box27686_22_gram1856_leftRows.map Grid.ofRows
private theorem box27686_22_gram1856_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1856_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1856_left := by decide +kernel

private def box27686_22_gram1856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1856_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1856_right : Option (Grid 12) := box27686_22_gram1856_rightRows.map Grid.ofRows
private theorem box27686_22_gram1856_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1856_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1856_right := by decide +kernel

private def box27686_22_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1856_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984061759731762184a061a52173a0738073a6537653914363524031327043a787a3849352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1857_run0 : Option (Grid 12) := box27686_22_gram1857_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1857_run0_eq : (box27686_22_gram1856_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984061759731762184a061a52173a0738073a6537653914363524031327043a787a3849352736372a072a3715371437170313270)) = box27686_22_gram1857_run0 := by decide +kernel

private theorem box27686_22_gram1857_run : box27686_22_gram1856_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984061759731762184a061a52173a0738073a6537653914363524031327043a787a3849352736372a072a3715371437170313270) = box27686_22_gram1857_run0 :=
  box27686_22_gram1857_run0_eq

def box27686_22_gram1857 : Tree 12 := .close 32 0x86b996b898b6967186717621984061759731762184a061a52173a0738073a6537653914363524031327043a787a3849352736372a072a3715371437170313270
private theorem box27686_22_gram1857_checked : box27686_22_gram1857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1856_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1857_run (by decide +kernel)

private def box27686_22_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1856_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b896756175967186217621984061a5a62184a082a761a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1858_run0 : Option (Grid 12) := box27686_22_gram1858_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1858_run0_eq : (box27686_22_gram1856_right.bind (run row27686Orientation.signs 32 0x409898b696718671762186b996b896756175967186217621984061a5a62184a082a761a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031)) = box27686_22_gram1858_run0 := by decide +kernel

private def box27686_22_gram1858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1858_run0.bind (run row27686Orientation.signs 18 0x409898b696718671762186b996b896756175967186217621984061a5a62184a082a761a5))).map Grid.toRows)
private def box27686_22_gram1858_run32 : Option (Grid 12) := box27686_22_gram1858_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1858_run32_eq : (box27686_22_gram1858_run0.bind (run row27686Orientation.signs 18 0x409898b696718671762186b996b896756175967186217621984061a5a62184a082a761a5)) = box27686_22_gram1858_run32 := by decide +kernel

private theorem box27686_22_gram1858_run : box27686_22_gram1856_right.bind (run row27686Orientation.signs 50 0x409898b696718671762186b996b896756175967186217621984061a5a62184a082a761a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031) = box27686_22_gram1858_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x409898b696718671762186b996b896756175967186217621984061a5a62184a082a761a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031 box27686_22_gram1858_run0_eq (box27686_22_gram1858_run32_eq)

def box27686_22_gram1858 : Tree 12 := .close 50 0x409898b696718671762186b996b896756175967186217621984061a5a62184a082a761a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a07380737653a072a371537143717031
private theorem box27686_22_gram1858_checked : box27686_22_gram1858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1856_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1858_run (by decide +kernel)

def box27686_22_gram1856 : Tree 12 := .split 13 0x7653637232707653637254715371403143a787a375a1a471a371 3 7 (83602503931771) box27686_22_gram1857 box27686_22_gram1858
private theorem box27686_22_gram1856_checked : box27686_22_gram1856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1855_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1856_run box27686_22_gram1856_left_eq box27686_22_gram1856_right_eq box27686_22_gram1857_checked box27686_22_gram1858_checked

private def box27686_22_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1855_right.bind (run row27686Orientation.signs 20 0x5273637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1859_run0 : Option (Grid 12) := box27686_22_gram1859_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1859_run0_eq : (box27686_22_gram1855_right.bind (run row27686Orientation.signs 20 0x5273637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507387a175a1a471a371)) = box27686_22_gram1859_run0 := by decide +kernel

private theorem box27686_22_gram1859_run : box27686_22_gram1855_right.bind (run row27686Orientation.signs 20 0x5273637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507387a175a1a471a371) = box27686_22_gram1859_run0 :=
  box27686_22_gram1859_run0_eq

private def box27686_22_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1859_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1859_left : Option (Grid 12) := box27686_22_gram1859_leftRows.map Grid.ofRows
private theorem box27686_22_gram1859_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1859_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1859_left := by decide +kernel

private def box27686_22_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1859_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1859_right : Option (Grid 12) := box27686_22_gram1859_rightRows.map Grid.ofRows
private theorem box27686_22_gram1859_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1859_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1859_right := by decide +kernel

private def box27686_22_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1859_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198a0a940213021a76175a273827381738073975395414031762132a09740213032a721a761a587a3a273a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_22_gram1860_run0 : Option (Grid 12) := box27686_22_gram1860_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1860_run0_eq : (box27686_22_gram1859_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198a0a940213021a76175a273827381738073975395414031762132a09740213032a721a761a587a3a273a65376539143a0726352a371537143717031)) = box27686_22_gram1860_run0 := by decide +kernel

private def box27686_22_gram1860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1860_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671))).map Grid.toRows)
private def box27686_22_gram1860_run32 : Option (Grid 12) := box27686_22_gram1860_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1860_run32_eq : (box27686_22_gram1860_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69671)) = box27686_22_gram1860_run32 := by decide +kernel

private theorem box27686_22_gram1860_run : box27686_22_gram1859_left.bind (run row27686Orientation.signs 36 0x86b996b898b696718621762198a0a940213021a76175a273827381738073975395414031762132a09740213032a721a761a587a3a273a65376539143a0726352a371537143717031) = box27686_22_gram1860_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696718621762198a0a940213021a76175a273827381738073975395414031762132a09740213032a721a761a587a3a273a65376539143a0726352a371537143717031 box27686_22_gram1860_run0_eq (box27686_22_gram1860_run32_eq)

def box27686_22_gram1860 : Tree 12 := .close 36 0x86b996b898b696718621762198a0a940213021a76175a273827381738073975395414031762132a09740213032a721a761a587a3a273a65376539143a0726352a371537143717031
private theorem box27686_22_gram1860_checked : box27686_22_gram1860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1859_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1860_run (by decide +kernel)

private def box27686_22_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1859_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a6539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_22_gram1861_run0 : Option (Grid 12) := box27686_22_gram1861_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1861_run0_eq : (box27686_22_gram1859_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a6539143a0726352a371537143717031)) = box27686_22_gram1861_run0 := by decide +kernel

private def box27686_22_gram1861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1861_run0.bind (run row27686Orientation.signs 6 0x96b898b696718671762198a0))).map Grid.toRows)
private def box27686_22_gram1861_run32 : Option (Grid 12) := box27686_22_gram1861_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1861_run32_eq : (box27686_22_gram1861_run0.bind (run row27686Orientation.signs 6 0x96b898b696718671762198a0)) = box27686_22_gram1861_run32 := by decide +kernel

private theorem box27686_22_gram1861_run : box27686_22_gram1859_right.bind (run row27686Orientation.signs 38 0x96b898b696718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a6539143a0726352a371537143717031) = box27686_22_gram1861_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x96b898b696718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a6539143a0726352a371537143717031 box27686_22_gram1861_run0_eq (box27686_22_gram1861_run32_eq)

def box27686_22_gram1861 : Tree 12 := .close 38 0x96b898b696718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a6539143a0726352a371537143717031
private theorem box27686_22_gram1861_checked : box27686_22_gram1861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1859_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1861_run (by decide +kernel)

def box27686_22_gram1859 : Tree 12 := .split 20 0x5273637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507387a175a1a471a371 3 7 (83602503931771) box27686_22_gram1860 box27686_22_gram1861
private theorem box27686_22_gram1859_checked : box27686_22_gram1859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1855_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1859_run box27686_22_gram1859_left_eq box27686_22_gram1859_right_eq box27686_22_gram1860_checked box27686_22_gram1861_checked

def box27686_22_gram1855 : Tree 12 := .split 2 0xa0727031 1 10 (128174959840615) box27686_22_gram1856 box27686_22_gram1859
private theorem box27686_22_gram1855_checked : box27686_22_gram1855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1854_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1855_run box27686_22_gram1855_left_eq box27686_22_gram1855_right_eq box27686_22_gram1856_checked box27686_22_gram1859_checked

private def box27686_22_gram1862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1854_right.bind (run row27686Orientation.signs 13 0x32a06320a2734031327043a7a073a07260725471a37143717031))).map Grid.toRows)
private def box27686_22_gram1862_run0 : Option (Grid 12) := box27686_22_gram1862_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1862_run0_eq : (box27686_22_gram1854_right.bind (run row27686Orientation.signs 13 0x32a06320a2734031327043a7a073a07260725471a37143717031)) = box27686_22_gram1862_run0 := by decide +kernel

private theorem box27686_22_gram1862_run : box27686_22_gram1854_right.bind (run row27686Orientation.signs 13 0x32a06320a2734031327043a7a073a07260725471a37143717031) = box27686_22_gram1862_run0 :=
  box27686_22_gram1862_run0_eq

private def box27686_22_gram1862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1862_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1862_left : Option (Grid 12) := box27686_22_gram1862_leftRows.map Grid.ofRows
private theorem box27686_22_gram1862_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1862_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1862_left := by decide +kernel

private def box27686_22_gram1862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1862_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1862_right : Option (Grid 12) := box27686_22_gram1862_rightRows.map Grid.ofRows
private theorem box27686_22_gram1862_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1862_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1862_right := by decide +kernel

private def box27686_22_gram1863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1862_left.bind (run row27686Orientation.signs 25 0x61757621617576216175762121a761a52173a6537653635287a132a0a2735273537132a087a3a273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1863_run0 : Option (Grid 12) := box27686_22_gram1863_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1863_run0_eq : (box27686_22_gram1862_left.bind (run row27686Orientation.signs 25 0x61757621617576216175762121a761a52173a6537653635287a132a0a2735273537132a087a3a273a07375a154a1a471a371)) = box27686_22_gram1863_run0 := by decide +kernel

private theorem box27686_22_gram1863_run : box27686_22_gram1862_left.bind (run row27686Orientation.signs 25 0x61757621617576216175762121a761a52173a6537653635287a132a0a2735273537132a087a3a273a07375a154a1a471a371) = box27686_22_gram1863_run0 :=
  box27686_22_gram1863_run0_eq

private def box27686_22_gram1863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1863_run0 0 0 3 7 (83602503931771) false).map Grid.toRows)
private def box27686_22_gram1863_left : Option (Grid 12) := box27686_22_gram1863_leftRows.map Grid.ofRows
private theorem box27686_22_gram1863_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1863_run0 0 0 3 7 (83602503931771) false = box27686_22_gram1863_left := by decide +kernel

private def box27686_22_gram1863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1863_run0 0 0 3 7 (83602503931771) true).map Grid.toRows)
private def box27686_22_gram1863_right : Option (Grid 12) := box27686_22_gram1863_rightRows.map Grid.ofRows
private theorem box27686_22_gram1863_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1863_run0 0 0 3 7 (83602503931771) true = box27686_22_gram1863_right := by decide +kernel

private def box27686_22_gram1864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1863_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758273975386719541762198a0a940974096b881732173807391438671403198a032a0a94043a787a3a273a0738073a072a37153717031))).map Grid.toRows)
private def box27686_22_gram1864_run0 : Option (Grid 12) := box27686_22_gram1864_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1864_run0_eq : (box27686_22_gram1863_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758273975386719541762198a0a940974096b881732173807391438671403198a032a0a94043a787a3a273a0738073a072a37153717031)) = box27686_22_gram1864_run0 := by decide +kernel

private def box27686_22_gram1864_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1864_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_22_gram1864_run32 : Option (Grid 12) := box27686_22_gram1864_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1864_run32_eq : (box27686_22_gram1864_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_22_gram1864_run32 := by decide +kernel

private theorem box27686_22_gram1864_run : box27686_22_gram1863_left.bind (run row27686Orientation.signs 33 0x826186b996b898b6967561758273975386719541762198a0a940974096b881732173807391438671403198a032a0a94043a787a3a273a0738073a072a37153717031) = box27686_22_gram1864_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x826186b996b898b6967561758273975386719541762198a0a940974096b881732173807391438671403198a032a0a94043a787a3a273a0738073a072a37153717031 box27686_22_gram1864_run0_eq (box27686_22_gram1864_run32_eq)

def box27686_22_gram1864 : Tree 12 := .close 33 0x826186b996b898b6967561758273975386719541762198a0a940974096b881732173807391438671403198a032a0a94043a787a3a273a0738073a072a37153717031
private theorem box27686_22_gram1864_checked : box27686_22_gram1864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1863_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1864_run (by decide +kernel)

private def box27686_22_gram1865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1863_right.bind (run row27686Orientation.signs 32 0x8621213086b996b821a798b696756175a27382738173975387a18671826195418621762198a032a0a9409740213032a721a787a3a27382738173a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_22_gram1865_run0 : Option (Grid 12) := box27686_22_gram1865_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1865_run0_eq : (box27686_22_gram1863_right.bind (run row27686Orientation.signs 32 0x8621213086b996b821a798b696756175a27382738173975387a18671826195418621762198a032a0a9409740213032a721a787a3a27382738173a07380739143a072a371537143717031)) = box27686_22_gram1865_run0 := by decide +kernel

private def box27686_22_gram1865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1865_run0.bind (run row27686Orientation.signs 5 0x8621213086b996b821a7))).map Grid.toRows)
private def box27686_22_gram1865_run32 : Option (Grid 12) := box27686_22_gram1865_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1865_run32_eq : (box27686_22_gram1865_run0.bind (run row27686Orientation.signs 5 0x8621213086b996b821a7)) = box27686_22_gram1865_run32 := by decide +kernel

private theorem box27686_22_gram1865_run : box27686_22_gram1863_right.bind (run row27686Orientation.signs 37 0x8621213086b996b821a798b696756175a27382738173975387a18671826195418621762198a032a0a9409740213032a721a787a3a27382738173a07380739143a072a371537143717031) = box27686_22_gram1865_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8621213086b996b821a798b696756175a27382738173975387a18671826195418621762198a032a0a9409740213032a721a787a3a27382738173a07380739143a072a371537143717031 box27686_22_gram1865_run0_eq (box27686_22_gram1865_run32_eq)

def box27686_22_gram1865 : Tree 12 := .close 37 0x8621213086b996b821a798b696756175a27382738173975387a18671826195418621762198a032a0a9409740213032a721a787a3a27382738173a07380739143a072a371537143717031
private theorem box27686_22_gram1865_checked : box27686_22_gram1865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1863_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1865_run (by decide +kernel)

def box27686_22_gram1863 : Tree 12 := .split 25 0x61757621617576216175762121a761a52173a6537653635287a132a0a2735273537132a087a3a273a07375a154a1a471a371 3 7 (83602503931771) box27686_22_gram1864 box27686_22_gram1865
private theorem box27686_22_gram1863_checked : box27686_22_gram1863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1862_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1863_run box27686_22_gram1863_left_eq box27686_22_gram1863_right_eq box27686_22_gram1864_checked box27686_22_gram1865_checked

private def box27686_22_gram1866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1862_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a073a371))).map Grid.toRows)
private def box27686_22_gram1866_run0 : Option (Grid 12) := box27686_22_gram1866_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1866_run0_eq : (box27686_22_gram1862_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a073a371)) = box27686_22_gram1866_run0 := by decide +kernel

private theorem box27686_22_gram1866_run : box27686_22_gram1862_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a073a371) = box27686_22_gram1866_run0 :=
  box27686_22_gram1866_run0_eq

def box27686_22_gram1866 : Tree 12 := .close 16 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a073a371
private theorem box27686_22_gram1866_checked : box27686_22_gram1866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1862_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1866_run (by decide +kernel)

def box27686_22_gram1862 : Tree 12 := .split 13 0x32a06320a2734031327043a7a073a07260725471a37143717031 1 10 (128174959840615) box27686_22_gram1863 box27686_22_gram1866
private theorem box27686_22_gram1862_checked : box27686_22_gram1862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1854_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1862_run box27686_22_gram1862_left_eq box27686_22_gram1862_right_eq box27686_22_gram1863_checked box27686_22_gram1866_checked

def box27686_22_gram1854 : Tree 12 := .split 2 0x43a7a371 1 7 (-36904747009045) box27686_22_gram1855 box27686_22_gram1862
theorem box27686_22_gram1854_checked : box27686_22_gram1854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1838_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1854_run box27686_22_gram1854_left_eq box27686_22_gram1854_right_eq box27686_22_gram1855_checked box27686_22_gram1862_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

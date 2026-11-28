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
private def box27686_22_gram1896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1876_right.bind (run row27686Orientation.signs 4 0xa2735073a3717031))).map Grid.toRows)
private def box27686_22_gram1896_run0 : Option (Grid 12) := box27686_22_gram1896_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1896_run0_eq : (box27686_22_gram1876_right.bind (run row27686Orientation.signs 4 0xa2735073a3717031)) = box27686_22_gram1896_run0 := by decide +kernel

private theorem box27686_22_gram1896_run : box27686_22_gram1876_right.bind (run row27686Orientation.signs 4 0xa2735073a3717031) = box27686_22_gram1896_run0 :=
  box27686_22_gram1896_run0_eq

private def box27686_22_gram1896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1896_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1896_left : Option (Grid 12) := box27686_22_gram1896_leftRows.map Grid.ofRows
private theorem box27686_22_gram1896_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1896_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1896_left := by decide +kernel

private def box27686_22_gram1896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1896_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1896_right : Option (Grid 12) := box27686_22_gram1896_rightRows.map Grid.ofRows
private theorem box27686_22_gram1896_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1896_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1896_right := by decide +kernel

private def box27686_22_gram1897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1896_left.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a073807397536152a47154715371a2715271a4514351a0517051954154314031213087a375a15471327084a743a7a375a17575a1a471a3715371437132717651705175317031))).map Grid.toRows)
private def box27686_22_gram1897_run0 : Option (Grid 12) := box27686_22_gram1897_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1897_run0_eq : (box27686_22_gram1896_left.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a073807397536152a47154715371a2715271a4514351a0517051954154314031213087a375a15471327084a743a7a375a17575a1a471a3715371437132717651705175317031)) = box27686_22_gram1897_run0 := by decide +kernel

private def box27686_22_gram1897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1897_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a07380739753))).map Grid.toRows)
private def box27686_22_gram1897_run32 : Option (Grid 12) := box27686_22_gram1897_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1897_run32_eq : (box27686_22_gram1897_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a07380739753)) = box27686_22_gram1897_run32 := by decide +kernel

private def box27686_22_gram1897_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1897_run32.bind (run row27686Orientation.signs 14 0x862182a086b996b8967561758193a07398439143804375a19571a271))).map Grid.toRows)
private def box27686_22_gram1897_run64 : Option (Grid 12) := box27686_22_gram1897_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1897_run64_eq : (box27686_22_gram1897_run32.bind (run row27686Orientation.signs 14 0x862182a086b996b8967561758193a07398439143804375a19571a271)) = box27686_22_gram1897_run64 := by decide +kernel

private theorem box27686_22_gram1897_run : box27686_22_gram1896_left.bind (run row27686Orientation.signs 78 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a073807397536152a47154715371a2715271a4514351a0517051954154314031213087a375a15471327084a743a7a375a17575a1a471a3715371437132717651705175317031) = box27686_22_gram1897_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a073807397536152a47154715371a2715271a4514351a0517051954154314031213087a375a15471327084a743a7a375a17575a1a471a3715371437132717651705175317031 box27686_22_gram1897_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a07380739753 box27686_22_gram1897_run32_eq (box27686_22_gram1897_run64_eq))

def box27686_22_gram1897 : Tree 12 := .close 78 0x862182a086b996b8967561758193a07398439143804375a19571a271a0518621762184a082a0984097409540213043a761a5a375a1759143804375a1a471a271a4514351a051543150314031a62184a0327043a7a175a073807397536152a47154715371a2715271a4514351a0517051954154314031213087a375a15471327084a743a7a375a17575a1a471a3715371437132717651705175317031
private theorem box27686_22_gram1897_checked : box27686_22_gram1897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1896_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1897_run (by decide +kernel)

private def box27686_22_gram1898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1896_right.bind (run row27686Orientation.signs 6 0x2130327032a7a37197317031))).map Grid.toRows)
private def box27686_22_gram1898_run0 : Option (Grid 12) := box27686_22_gram1898_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1898_run0_eq : (box27686_22_gram1896_right.bind (run row27686Orientation.signs 6 0x2130327032a7a37197317031)) = box27686_22_gram1898_run0 := by decide +kernel

private theorem box27686_22_gram1898_run : box27686_22_gram1896_right.bind (run row27686Orientation.signs 6 0x2130327032a7a37197317031) = box27686_22_gram1898_run0 :=
  box27686_22_gram1898_run0_eq

private def box27686_22_gram1898_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1898_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1898_left : Option (Grid 12) := box27686_22_gram1898_leftRows.map Grid.ofRows
private theorem box27686_22_gram1898_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1898_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1898_left := by decide +kernel

private def box27686_22_gram1898_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1898_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1898_right : Option (Grid 12) := box27686_22_gram1898_rightRows.map Grid.ofRows
private theorem box27686_22_gram1898_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1898_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1898_right := by decide +kernel

private def box27686_22_gram1899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1898_left.bind (run row27686Orientation.signs 14 0x84a032708073705184a787a3a07376a275a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_22_gram1899_run0 : Option (Grid 12) := box27686_22_gram1899_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1899_run0_eq : (box27686_22_gram1898_left.bind (run row27686Orientation.signs 14 0x84a032708073705184a787a3a07376a275a154a1a471a371a271a051)) = box27686_22_gram1899_run0 := by decide +kernel

private theorem box27686_22_gram1899_run : box27686_22_gram1898_left.bind (run row27686Orientation.signs 14 0x84a032708073705184a787a3a07376a275a154a1a471a371a271a051) = box27686_22_gram1899_run0 :=
  box27686_22_gram1899_run0_eq

private def box27686_22_gram1899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1899_run0 0 0 3 7 (107304197672051) false).map Grid.toRows)
private def box27686_22_gram1899_left : Option (Grid 12) := box27686_22_gram1899_leftRows.map Grid.ofRows
private theorem box27686_22_gram1899_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1899_run0 0 0 3 7 (107304197672051) false = box27686_22_gram1899_left := by decide +kernel

private def box27686_22_gram1899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1899_run0 0 0 3 7 (107304197672051) true).map Grid.toRows)
private def box27686_22_gram1899_right : Option (Grid 12) := box27686_22_gram1899_rightRows.map Grid.ofRows
private theorem box27686_22_gram1899_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1899_run0 0 0 3 7 (107304197672051) true = box27686_22_gram1899_right := by decide +kernel

private def box27686_22_gram1900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1899_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617598438621762184a082a061a5807376a287a195719741a6212130849381939143615252a1a27140313270213043a732a75273a3715371703132709840))).map Grid.toRows)
private def box27686_22_gram1900_run0 : Option (Grid 12) := box27686_22_gram1900_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1900_run0_eq : (box27686_22_gram1899_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617598438621762184a082a061a5807376a287a195719741a6212130849381939143615252a1a27140313270213043a732a75273a3715371703132709840)) = box27686_22_gram1900_run0 := by decide +kernel

private def box27686_22_gram1900_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1900_run0.bind (run row27686Orientation.signs 3 0x862186b996b8))).map Grid.toRows)
private def box27686_22_gram1900_run32 : Option (Grid 12) := box27686_22_gram1900_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1900_run32_eq : (box27686_22_gram1900_run0.bind (run row27686Orientation.signs 3 0x862186b996b8)) = box27686_22_gram1900_run32 := by decide +kernel

private theorem box27686_22_gram1900_run : box27686_22_gram1899_left.bind (run row27686Orientation.signs 35 0x862186b996b89675617598438621762184a082a061a5807376a287a195719741a6212130849381939143615252a1a27140313270213043a732a75273a3715371703132709840) = box27686_22_gram1900_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x862186b996b89675617598438621762184a082a061a5807376a287a195719741a6212130849381939143615252a1a27140313270213043a732a75273a3715371703132709840 box27686_22_gram1900_run0_eq (box27686_22_gram1900_run32_eq)

def box27686_22_gram1900 : Tree 12 := .close 35 0x862186b996b89675617598438621762184a082a061a5807376a287a195719741a6212130849381939143615252a1a27140313270213043a732a75273a3715371703132709840
private theorem box27686_22_gram1900_checked : box27686_22_gram1900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1899_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1900_run (by decide +kernel)

private def box27686_22_gram1901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1899_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617598438043a27195418621762184a082a0213084938193765391438043615252a1a2715431403184a032709840213043a732a75273a0736372a37153713271973175317031))).map Grid.toRows)
private def box27686_22_gram1901_run0 : Option (Grid 12) := box27686_22_gram1901_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1901_run0_eq : (box27686_22_gram1899_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617598438043a27195418621762184a082a0213084938193765391438043615252a1a2715431403184a032709840213043a732a75273a0736372a37153713271973175317031)) = box27686_22_gram1901_run0 := by decide +kernel

private def box27686_22_gram1901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1901_run0.bind (run row27686Orientation.signs 8 0x862182a086b996b89675617598438043))).map Grid.toRows)
private def box27686_22_gram1901_run32 : Option (Grid 12) := box27686_22_gram1901_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1901_run32_eq : (box27686_22_gram1901_run0.bind (run row27686Orientation.signs 8 0x862182a086b996b89675617598438043)) = box27686_22_gram1901_run32 := by decide +kernel

private theorem box27686_22_gram1901_run : box27686_22_gram1899_right.bind (run row27686Orientation.signs 40 0x862182a086b996b89675617598438043a27195418621762184a082a0213084938193765391438043615252a1a2715431403184a032709840213043a732a75273a0736372a37153713271973175317031) = box27686_22_gram1901_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862182a086b996b89675617598438043a27195418621762184a082a0213084938193765391438043615252a1a2715431403184a032709840213043a732a75273a0736372a37153713271973175317031 box27686_22_gram1901_run0_eq (box27686_22_gram1901_run32_eq)

def box27686_22_gram1901 : Tree 12 := .close 40 0x862182a086b996b89675617598438043a27195418621762184a082a0213084938193765391438043615252a1a2715431403184a032709840213043a732a75273a0736372a37153713271973175317031
private theorem box27686_22_gram1901_checked : box27686_22_gram1901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1899_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1901_run (by decide +kernel)

def box27686_22_gram1899 : Tree 12 := .split 14 0x84a032708073705184a787a3a07376a275a154a1a471a371a271a051 3 7 (107304197672051) box27686_22_gram1900 box27686_22_gram1901
private theorem box27686_22_gram1899_checked : box27686_22_gram1899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1898_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1899_run box27686_22_gram1899_left_eq box27686_22_gram1899_right_eq box27686_22_gram1900_checked box27686_22_gram1901_checked

private def box27686_22_gram1902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1898_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a3807376a270a2a3729571a271a3514351a0515031a621327021309143615252a154715371a27152717051403132a0213043a732a787a3a07375a1a471a371a271a051))).map Grid.toRows)
private def box27686_22_gram1902_run0 : Option (Grid 12) := box27686_22_gram1902_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1902_run0_eq : (box27686_22_gram1898_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a3807376a270a2a3729571a271a3514351a0515031a621327021309143615252a154715371a27152717051403132a0213043a732a787a3a07375a1a471a371a271a051)) = box27686_22_gram1902_run0 := by decide +kernel

private def box27686_22_gram1902_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1902_run0.bind (run row27686Orientation.signs 32 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a38073))).map Grid.toRows)
private def box27686_22_gram1902_run32 : Option (Grid 12) := box27686_22_gram1902_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1902_run32_eq : (box27686_22_gram1902_run0.bind (run row27686Orientation.signs 32 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a38073)) = box27686_22_gram1902_run32 := by decide +kernel

private def box27686_22_gram1902_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1902_run32.bind (run row27686Orientation.signs 11 0x1083807387a281a280a28132826182a086b996b898b6))).map Grid.toRows)
private def box27686_22_gram1902_run64 : Option (Grid 12) := box27686_22_gram1902_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1902_run64_eq : (box27686_22_gram1902_run32.bind (run row27686Orientation.signs 11 0x1083807387a281a280a28132826182a086b996b898b6)) = box27686_22_gram1902_run64 := by decide +kernel

private theorem box27686_22_gram1902_run : box27686_22_gram1898_right.bind (run row27686Orientation.signs 75 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a3807376a270a2a3729571a271a3514351a0515031a621327021309143615252a154715371a27152717051403132a0213043a732a787a3a07375a1a471a371a271a051) = box27686_22_gram1902_run64 :=
  run_from_eq row27686Orientation.signs 32 43 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a3807376a270a2a3729571a271a3514351a0515031a621327021309143615252a154715371a27152717051403132a0213043a732a787a3a07375a1a471a371a271a051 box27686_22_gram1902_run0_eq (run_from_eq row27686Orientation.signs 32 11 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a38073 box27686_22_gram1902_run32_eq (box27686_22_gram1902_run64_eq))

def box27686_22_gram1902 : Tree 12 := .close 75 0x1083807387a281a280a28132826182a086b996b898b661a5967580739753a67195718621762198a082a0a940954086b99675617587a380739753914370a2a372a2714031762198a0a9409540213032a761a587a3807376a270a2a3729571a271a3514351a0515031a621327021309143615252a154715371a27152717051403132a0213043a732a787a3a07375a1a471a371a271a051
private theorem box27686_22_gram1902_checked : box27686_22_gram1902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1898_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1902_run (by decide +kernel)

def box27686_22_gram1898 : Tree 12 := .split 6 0x2130327032a7a37197317031 1 10 (128174959840615) box27686_22_gram1899 box27686_22_gram1902
private theorem box27686_22_gram1898_checked : box27686_22_gram1898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1896_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1898_run box27686_22_gram1898_left_eq box27686_22_gram1898_right_eq box27686_22_gram1899_checked box27686_22_gram1902_checked

def box27686_22_gram1896 : Tree 12 := .split 4 0xa2735073a3717031 1 7 (-59722300216938) box27686_22_gram1897 box27686_22_gram1898
theorem box27686_22_gram1896_checked : box27686_22_gram1896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1876_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1896_run box27686_22_gram1896_left_eq box27686_22_gram1896_right_eq box27686_22_gram1897_checked box27686_22_gram1898_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

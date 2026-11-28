module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1736_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031))).map Grid.toRows)
private def box27686_21_gram1737_run0 : Option (Grid 12) := box27686_21_gram1737_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1737_run0_eq : (box27686_21_gram1736_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031)) = box27686_21_gram1737_run0 := by decide +kernel

private theorem box27686_21_gram1737_run : box27686_21_gram1736_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031) = box27686_21_gram1737_run0 :=
  box27686_21_gram1737_run0_eq

private def box27686_21_gram1737_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1737_run0 0 0 1 7 (-59244553927813) false).map Grid.toRows)
private def box27686_21_gram1737_left : Option (Grid 12) := box27686_21_gram1737_leftRows.map Grid.ofRows
private theorem box27686_21_gram1737_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1737_run0 0 0 1 7 (-59244553927813) false = box27686_21_gram1737_left := by decide +kernel

private def box27686_21_gram1737_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1737_run0 0 0 1 7 (-59244553927813) true).map Grid.toRows)
private def box27686_21_gram1737_right : Option (Grid 12) := box27686_21_gram1737_rightRows.map Grid.ofRows
private theorem box27686_21_gram1737_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1737_run0 0 0 1 7 (-59244553927813) true = box27686_21_gram1737_right := by decide +kernel

private def box27686_21_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1737_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031))).map Grid.toRows)
private def box27686_21_gram1738_run0 : Option (Grid 12) := box27686_21_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1738_run0_eq : (box27686_21_gram1737_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031)) = box27686_21_gram1738_run0 := by decide +kernel

private theorem box27686_21_gram1738_run : box27686_21_gram1737_left.bind (run row27686Orientation.signs 7 0x5031403153714371327175317031) = box27686_21_gram1738_run0 :=
  box27686_21_gram1738_run0_eq

private def box27686_21_gram1738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1738_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1738_left : Option (Grid 12) := box27686_21_gram1738_leftRows.map Grid.ofRows
private theorem box27686_21_gram1738_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1738_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1738_left := by decide +kernel

private def box27686_21_gram1738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1738_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1738_right : Option (Grid 12) := box27686_21_gram1738_rightRows.map Grid.ofRows
private theorem box27686_21_gram1738_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1738_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1738_right := by decide +kernel

private def box27686_21_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1738_left.bind (run row27686Orientation.signs 17 0x7653637287a1327081939143705198a0a94043a787a380a375a154a1a471a371a051))).map Grid.toRows)
private def box27686_21_gram1739_run0 : Option (Grid 12) := box27686_21_gram1739_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1739_run0_eq : (box27686_21_gram1738_left.bind (run row27686Orientation.signs 17 0x7653637287a1327081939143705198a0a94043a787a380a375a154a1a471a371a051)) = box27686_21_gram1739_run0 := by decide +kernel

private theorem box27686_21_gram1739_run : box27686_21_gram1738_left.bind (run row27686Orientation.signs 17 0x7653637287a1327081939143705198a0a94043a787a380a375a154a1a471a371a051) = box27686_21_gram1739_run0 :=
  box27686_21_gram1739_run0_eq

private def box27686_21_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1739_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1739_left : Option (Grid 12) := box27686_21_gram1739_leftRows.map Grid.ofRows
private theorem box27686_21_gram1739_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1739_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1739_left := by decide +kernel

private def box27686_21_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1739_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1739_right : Option (Grid 12) := box27686_21_gram1739_rightRows.map Grid.ofRows
private theorem box27686_21_gram1739_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1739_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1739_right := by decide +kernel

private def box27686_21_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1739_left.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b1838273917380737653615287a1903184a082a021a0b3989174849381939783a273527380739843914387a1403184a03270213043a784938193a07380739143a371537143717031))).map Grid.toRows)
private def box27686_21_gram1740_run0 : Option (Grid 12) := box27686_21_gram1740_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1740_run0_eq : (box27686_21_gram1739_left.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b1838273917380737653615287a1903184a082a021a0b3989174849381939783a273527380739843914387a1403184a03270213043a784938193a07380739143a371537143717031)) = box27686_21_gram1740_run0 := by decide +kernel

private def box27686_21_gram1740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1740_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b183827391738073))).map Grid.toRows)
private def box27686_21_gram1740_run32 : Option (Grid 12) := box27686_21_gram1740_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1740_run32_eq : (box27686_21_gram1740_run0.bind (run row27686Orientation.signs 32 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b183827391738073)) = box27686_21_gram1740_run32 := by decide +kernel

private def box27686_21_gram1740_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1740_run32.bind (run row27686Orientation.signs 30 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731))).map Grid.toRows)
private def box27686_21_gram1740_run64 : Option (Grid 12) := box27686_21_gram1740_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1740_run64_eq : (box27686_21_gram1740_run32.bind (run row27686Orientation.signs 30 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731)) = box27686_21_gram1740_run64 := by decide +kernel

private theorem box27686_21_gram1740_run : box27686_21_gram1739_left.bind (run row27686Orientation.signs 94 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b1838273917380737653615287a1903184a082a021a0b3989174849381939783a273527380739843914387a1403184a03270213043a784938193a07380739143a371537143717031) = box27686_21_gram1740_run64 :=
  run_from_eq row27686Orientation.signs 32 62 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b1838273917380737653615287a1903184a082a021a0b3989174849381939783a273527380739843914387a1403184a03270213043a784938193a07380739143a371537143717031 box27686_21_gram1740_run0_eq (run_from_eq row27686Orientation.signs 32 30 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b183827391738073 box27686_21_gram1740_run32_eq (box27686_21_gram1740_run64_eq))

def box27686_21_gram1740 : Tree 12 := .close 94 0xb094b453b562b062b481b2814081827187319031b398b198b1976097b2659174b7938193978382739173817380737692967287a1b781b57197318731903192a08490a980a940984096b8b398b198b1849174b79381939783b18391738173807387a1b78187319031862184a09840917481939783b1838273917380737653615287a1903184a082a021a0b3989174849381939783a273527380739843914387a1403184a03270213043a784938193a07380739143a371537143717031
private theorem box27686_21_gram1740_checked : box27686_21_gram1740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1739_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1740_run (by decide +kernel)

private def box27686_21_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1739_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762182a080737653984395436352615287a19571a27184a032709740213043a7849381939783a2735273a073807391436372a37153714371327175317031))).map Grid.toRows)
private def box27686_21_gram1741_run0 : Option (Grid 12) := box27686_21_gram1741_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1741_run0_eq : (box27686_21_gram1739_right.bind (run row27686Orientation.signs 32 0x862186b996b8967561758621762182a080737653984395436352615287a19571a27184a032709740213043a7849381939783a2735273a073807391436372a37153714371327175317031)) = box27686_21_gram1741_run0 := by decide +kernel

private def box27686_21_gram1741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1741_run0.bind (run row27686Orientation.signs 5 0x862186b996b896756175))).map Grid.toRows)
private def box27686_21_gram1741_run32 : Option (Grid 12) := box27686_21_gram1741_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1741_run32_eq : (box27686_21_gram1741_run0.bind (run row27686Orientation.signs 5 0x862186b996b896756175)) = box27686_21_gram1741_run32 := by decide +kernel

private theorem box27686_21_gram1741_run : box27686_21_gram1739_right.bind (run row27686Orientation.signs 37 0x862186b996b8967561758621762182a080737653984395436352615287a19571a27184a032709740213043a7849381939783a2735273a073807391436372a37153714371327175317031) = box27686_21_gram1741_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b8967561758621762182a080737653984395436352615287a19571a27184a032709740213043a7849381939783a2735273a073807391436372a37153714371327175317031 box27686_21_gram1741_run0_eq (box27686_21_gram1741_run32_eq)

def box27686_21_gram1741 : Tree 12 := .close 37 0x862186b996b8967561758621762182a080737653984395436352615287a19571a27184a032709740213043a7849381939783a2735273a073807391436372a37153714371327175317031
private theorem box27686_21_gram1741_checked : box27686_21_gram1741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1739_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1741_run (by decide +kernel)

def box27686_21_gram1739 : Tree 12 := .split 17 0x7653637287a1327081939143705198a0a94043a787a380a375a154a1a471a371a051 3 7 (95129900223887) box27686_21_gram1740 box27686_21_gram1741
private theorem box27686_21_gram1739_checked : box27686_21_gram1739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1738_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1739_run box27686_21_gram1739_left_eq box27686_21_gram1739_right_eq box27686_21_gram1740_checked box27686_21_gram1741_checked

private def box27686_21_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1738_right.bind (run row27686Orientation.signs 22 0x76538043637284a0804384a08493a051503198a03270a940807353717051403143a787a3a07375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1742_run0 : Option (Grid 12) := box27686_21_gram1742_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1742_run0_eq : (box27686_21_gram1738_right.bind (run row27686Orientation.signs 22 0x76538043637284a0804384a08493a051503198a03270a940807353717051403143a787a3a07375a1a471a371)) = box27686_21_gram1742_run0 := by decide +kernel

private theorem box27686_21_gram1742_run : box27686_21_gram1738_right.bind (run row27686Orientation.signs 22 0x76538043637284a0804384a08493a051503198a03270a940807353717051403143a787a3a07375a1a471a371) = box27686_21_gram1742_run0 :=
  box27686_21_gram1742_run0_eq

private def box27686_21_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1742_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1742_left : Option (Grid 12) := box27686_21_gram1742_leftRows.map Grid.ofRows
private theorem box27686_21_gram1742_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1742_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1742_left := by decide +kernel

private def box27686_21_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1742_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1742_right : Option (Grid 12) := box27686_21_gram1742_rightRows.map Grid.ofRows
private theorem box27686_21_gram1742_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1742_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1742_right := by decide +kernel

private def box27686_21_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1742_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561758273984387a195718621762184a082a0213061a58193a2738073a65376539143635287a19741327043a732a787a38193527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_21_gram1743_run0 : Option (Grid 12) := box27686_21_gram1743_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1743_run0_eq : (box27686_21_gram1742_left.bind (run row27686Orientation.signs 32 0x862186b996b8967561758273984387a195718621762184a082a0213061a58193a2738073a65376539143635287a19741327043a732a787a38193527391436372a3715371437170313270)) = box27686_21_gram1743_run0 := by decide +kernel

private def box27686_21_gram1743_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1743_run0.bind (run row27686Orientation.signs 5 0x862186b996b896756175))).map Grid.toRows)
private def box27686_21_gram1743_run32 : Option (Grid 12) := box27686_21_gram1743_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1743_run32_eq : (box27686_21_gram1743_run0.bind (run row27686Orientation.signs 5 0x862186b996b896756175)) = box27686_21_gram1743_run32 := by decide +kernel

private theorem box27686_21_gram1743_run : box27686_21_gram1742_left.bind (run row27686Orientation.signs 37 0x862186b996b8967561758273984387a195718621762184a082a0213061a58193a2738073a65376539143635287a19741327043a732a787a38193527391436372a3715371437170313270) = box27686_21_gram1743_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x862186b996b8967561758273984387a195718621762184a082a0213061a58193a2738073a65376539143635287a19741327043a732a787a38193527391436372a3715371437170313270 box27686_21_gram1743_run0_eq (box27686_21_gram1743_run32_eq)

def box27686_21_gram1743 : Tree 12 := .close 37 0x862186b996b8967561758273984387a195718621762184a082a0213061a58193a2738073a65376539143635287a19741327043a732a787a38193527391436372a3715371437170313270
private theorem box27686_21_gram1743_checked : box27686_21_gram1743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1742_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1743_run (by decide +kernel)

private def box27686_21_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1742_right.bind (run row27686Orientation.signs 32 0x98b696759843954395718621762184a082a09740213086b943a732a761a596a38193a273a6539843914380436352a451a3515431403184a03270a94043a732a7a6755273a073807397535471a37163715371327170517531703187a0))).map Grid.toRows)
private def box27686_21_gram1744_run0 : Option (Grid 12) := box27686_21_gram1744_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1744_run0_eq : (box27686_21_gram1742_right.bind (run row27686Orientation.signs 32 0x98b696759843954395718621762184a082a09740213086b943a732a761a596a38193a273a6539843914380436352a451a3515431403184a03270a94043a732a7a6755273a073807397535471a37163715371327170517531703187a0)) = box27686_21_gram1744_run0 := by decide +kernel

private def box27686_21_gram1744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1744_run0.bind (run row27686Orientation.signs 14 0x98b696759843954395718621762184a082a09740213086b943a732a7))).map Grid.toRows)
private def box27686_21_gram1744_run32 : Option (Grid 12) := box27686_21_gram1744_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1744_run32_eq : (box27686_21_gram1744_run0.bind (run row27686Orientation.signs 14 0x98b696759843954395718621762184a082a09740213086b943a732a7)) = box27686_21_gram1744_run32 := by decide +kernel

private theorem box27686_21_gram1744_run : box27686_21_gram1742_right.bind (run row27686Orientation.signs 46 0x98b696759843954395718621762184a082a09740213086b943a732a761a596a38193a273a6539843914380436352a451a3515431403184a03270a94043a732a7a6755273a073807397535471a37163715371327170517531703187a0) = box27686_21_gram1744_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b696759843954395718621762184a082a09740213086b943a732a761a596a38193a273a6539843914380436352a451a3515431403184a03270a94043a732a7a6755273a073807397535471a37163715371327170517531703187a0 box27686_21_gram1744_run0_eq (box27686_21_gram1744_run32_eq)

def box27686_21_gram1744 : Tree 12 := .close 46 0x98b696759843954395718621762184a082a09740213086b943a732a761a596a38193a273a6539843914380436352a451a3515431403184a03270a94043a732a7a6755273a073807397535471a37163715371327170517531703187a0
private theorem box27686_21_gram1744_checked : box27686_21_gram1744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1742_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1744_run (by decide +kernel)

def box27686_21_gram1742 : Tree 12 := .split 22 0x76538043637284a0804384a08493a051503198a03270a940807353717051403143a787a3a07375a1a471a371 3 7 (95129900223887) box27686_21_gram1743 box27686_21_gram1744
private theorem box27686_21_gram1742_checked : box27686_21_gram1742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1738_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1742_run box27686_21_gram1742_left_eq box27686_21_gram1742_right_eq box27686_21_gram1743_checked box27686_21_gram1744_checked

def box27686_21_gram1738 : Tree 12 := .split 7 0x5031403153714371327175317031 1 10 (127832457398717) box27686_21_gram1739 box27686_21_gram1742
private theorem box27686_21_gram1738_checked : box27686_21_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1737_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1738_run box27686_21_gram1738_left_eq box27686_21_gram1738_right_eq box27686_21_gram1739_checked box27686_21_gram1742_checked

private def box27686_21_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1737_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_21_gram1745_run0 : Option (Grid 12) := box27686_21_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1745_run0_eq : (box27686_21_gram1737_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram1745_run0 := by decide +kernel

private theorem box27686_21_gram1745_run : box27686_21_gram1737_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram1745_run0 :=
  box27686_21_gram1745_run0_eq

private def box27686_21_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1745_run0 0 0 1 10 (127832457398717) false).map Grid.toRows)
private def box27686_21_gram1745_left : Option (Grid 12) := box27686_21_gram1745_leftRows.map Grid.ofRows
private theorem box27686_21_gram1745_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1745_run0 0 0 1 10 (127832457398717) false = box27686_21_gram1745_left := by decide +kernel

private def box27686_21_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1745_run0 0 0 1 10 (127832457398717) true).map Grid.toRows)
private def box27686_21_gram1745_right : Option (Grid 12) := box27686_21_gram1745_rightRows.map Grid.ofRows
private theorem box27686_21_gram1745_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1745_run0 0 0 1 10 (127832457398717) true = box27686_21_gram1745_right := by decide +kernel

private def box27686_21_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1745_left.bind (run row27686Orientation.signs 11 0x98a0a940403143a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_21_gram1746_run0 : Option (Grid 12) := box27686_21_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1746_run0_eq : (box27686_21_gram1745_left.bind (run row27686Orientation.signs 11 0x98a0a940403143a787a380a3a07375a1a471a371a051)) = box27686_21_gram1746_run0 := by decide +kernel

private theorem box27686_21_gram1746_run : box27686_21_gram1745_left.bind (run row27686Orientation.signs 11 0x98a0a940403143a787a380a3a07375a1a471a371a051) = box27686_21_gram1746_run0 :=
  box27686_21_gram1746_run0_eq

private def box27686_21_gram1746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1746_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1746_left : Option (Grid 12) := box27686_21_gram1746_leftRows.map Grid.ofRows
private theorem box27686_21_gram1746_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1746_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1746_left := by decide +kernel

private def box27686_21_gram1746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1746_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1746_right : Option (Grid 12) := box27686_21_gram1746_rightRows.map Grid.ofRows
private theorem box27686_21_gram1746_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1746_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1746_right := by decide +kernel

private def box27686_21_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1746_left.bind (run row27686Orientation.signs 19 0x9783637287a181937653984391436372403184a0327043a732a784938073a371537143717031))).map Grid.toRows)
private def box27686_21_gram1747_run0 : Option (Grid 12) := box27686_21_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1747_run0_eq : (box27686_21_gram1746_left.bind (run row27686Orientation.signs 19 0x9783637287a181937653984391436372403184a0327043a732a784938073a371537143717031)) = box27686_21_gram1747_run0 := by decide +kernel

private theorem box27686_21_gram1747_run : box27686_21_gram1746_left.bind (run row27686Orientation.signs 19 0x9783637287a181937653984391436372403184a0327043a732a784938073a371537143717031) = box27686_21_gram1747_run0 :=
  box27686_21_gram1747_run0_eq

private def box27686_21_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1747_run0 0 0 1 7 (-53528895305238) false).map Grid.toRows)
private def box27686_21_gram1747_left : Option (Grid 12) := box27686_21_gram1747_leftRows.map Grid.ofRows
private theorem box27686_21_gram1747_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1747_run0 0 0 1 7 (-53528895305238) false = box27686_21_gram1747_left := by decide +kernel

private def box27686_21_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1747_run0 0 0 1 7 (-53528895305238) true).map Grid.toRows)
private def box27686_21_gram1747_right : Option (Grid 12) := box27686_21_gram1747_rightRows.map Grid.ofRows
private theorem box27686_21_gram1747_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1747_run0 0 0 1 7 (-53528895305238) true = box27686_21_gram1747_right := by decide +kernel

private def box27686_21_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1747_left.bind (run row27686Orientation.signs 32 0x80626081826186b996b861a596a3819386738273817321738073a6539843914376929672635287a1537184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a072607287a175a1a471a371637153714371327197417031))).map Grid.toRows)
private def box27686_21_gram1748_run0 : Option (Grid 12) := box27686_21_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1748_run0_eq : (box27686_21_gram1747_left.bind (run row27686Orientation.signs 32 0x80626081826186b996b861a596a3819386738273817321738073a6539843914376929672635287a1537184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a072607287a175a1a471a371637153714371327197417031)) = box27686_21_gram1748_run0 := by decide +kernel

private def box27686_21_gram1748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1748_run0.bind (run row27686Orientation.signs 17 0x80626081826186b996b861a596a3819386738273817321738073a653984391437692))).map Grid.toRows)
private def box27686_21_gram1748_run32 : Option (Grid 12) := box27686_21_gram1748_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1748_run32_eq : (box27686_21_gram1748_run0.bind (run row27686Orientation.signs 17 0x80626081826186b996b861a596a3819386738273817321738073a653984391437692)) = box27686_21_gram1748_run32 := by decide +kernel

private theorem box27686_21_gram1748_run : box27686_21_gram1747_left.bind (run row27686Orientation.signs 49 0x80626081826186b996b861a596a3819386738273817321738073a6539843914376929672635287a1537184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a072607287a175a1a471a371637153714371327197417031) = box27686_21_gram1748_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x80626081826186b996b861a596a3819386738273817321738073a6539843914376929672635287a1537184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a072607287a175a1a471a371637153714371327197417031 box27686_21_gram1748_run0_eq (box27686_21_gram1748_run32_eq)

def box27686_21_gram1748 : Tree 12 := .close 49 0x80626081826186b996b861a596a3819386738273817321738073a6539843914376929672635287a1537184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a072607287a175a1a471a371637153714371327197417031
private theorem box27686_21_gram1748_checked : box27686_21_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1747_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1748_run (by decide +kernel)

private def box27686_21_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1747_right.bind (run row27686Orientation.signs 32 0x8053856285718261862186b996b861758673827352736173984376929672635287a1973184a092a082a021a03270a940213043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_21_gram1749_run0 : Option (Grid 12) := box27686_21_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1749_run0_eq : (box27686_21_gram1747_right.bind (run row27686Orientation.signs 32 0x8053856285718261862186b996b861758673827352736173984376929672635287a1973184a092a082a021a03270a940213043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031)) = box27686_21_gram1749_run0 := by decide +kernel

private def box27686_21_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1749_run0.bind (run row27686Orientation.signs 10 0x8053856285718261862186b996b8617586738273))).map Grid.toRows)
private def box27686_21_gram1749_run32 : Option (Grid 12) := box27686_21_gram1749_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1749_run32_eq : (box27686_21_gram1749_run0.bind (run row27686Orientation.signs 10 0x8053856285718261862186b996b8617586738273)) = box27686_21_gram1749_run32 := by decide +kernel

private theorem box27686_21_gram1749_run : box27686_21_gram1747_right.bind (run row27686Orientation.signs 42 0x8053856285718261862186b996b861758673827352736173984376929672635287a1973184a092a082a021a03270a940213043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031) = box27686_21_gram1749_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x8053856285718261862186b996b861758673827352736173984376929672635287a1973184a092a082a021a03270a940213043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031 box27686_21_gram1749_run0_eq (box27686_21_gram1749_run32_eq)

def box27686_21_gram1749 : Tree 12 := .close 42 0x8053856285718261862186b996b861758673827352736173984376929672635287a1973184a092a082a021a03270a940213043a78193a983a2735273a073807391439043a07275a1a471a3716371537143717031
private theorem box27686_21_gram1749_checked : box27686_21_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1747_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1749_run (by decide +kernel)

def box27686_21_gram1747 : Tree 12 := .split 19 0x9783637287a181937653984391436372403184a0327043a732a784938073a371537143717031 1 7 (-53528895305238) box27686_21_gram1748 box27686_21_gram1749
private theorem box27686_21_gram1747_checked : box27686_21_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1746_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1747_run box27686_21_gram1747_left_eq box27686_21_gram1747_right_eq box27686_21_gram1748_checked box27686_21_gram1749_checked

private def box27686_21_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1746_right.bind (run row27686Orientation.signs 29 0x637276536372b183b398b0839843615287a184a02130b39881935273807398439143403184a0327043a732a787a38493a0738073a37153717031))).map Grid.toRows)
private def box27686_21_gram1750_run0 : Option (Grid 12) := box27686_21_gram1750_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1750_run0_eq : (box27686_21_gram1746_right.bind (run row27686Orientation.signs 29 0x637276536372b183b398b0839843615287a184a02130b39881935273807398439143403184a0327043a732a787a38493a0738073a37153717031)) = box27686_21_gram1750_run0 := by decide +kernel

private theorem box27686_21_gram1750_run : box27686_21_gram1746_right.bind (run row27686Orientation.signs 29 0x637276536372b183b398b0839843615287a184a02130b39881935273807398439143403184a0327043a732a787a38493a0738073a37153717031) = box27686_21_gram1750_run0 :=
  box27686_21_gram1750_run0_eq

private def box27686_21_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1750_run0 0 0 1 7 (-53528895305238) false).map Grid.toRows)
private def box27686_21_gram1750_left : Option (Grid 12) := box27686_21_gram1750_leftRows.map Grid.ofRows
private theorem box27686_21_gram1750_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1750_run0 0 0 1 7 (-53528895305238) false = box27686_21_gram1750_left := by decide +kernel

private def box27686_21_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1750_run0 0 0 1 7 (-53528895305238) true).map Grid.toRows)
private def box27686_21_gram1750_right : Option (Grid 12) := box27686_21_gram1750_rightRows.map Grid.ofRows
private theorem box27686_21_gram1750_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1750_run0 0 0 1 7 (-53528895305238) true = box27686_21_gram1750_right := by decide +kernel

private def box27686_21_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1750_left.bind (run row27686Orientation.signs 32 0x856282618621213086b996b861a596a3857382735273a6539843635287a15371862184a082a03270a940213043a732a7a675819382735273a073807391439043a07287a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_21_gram1751_run0 : Option (Grid 12) := box27686_21_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1751_run0_eq : (box27686_21_gram1750_left.bind (run row27686Orientation.signs 32 0x856282618621213086b996b861a596a3857382735273a6539843635287a15371862184a082a03270a940213043a732a7a675819382735273a073807391439043a07287a175a1a471a37163715371437132717031)) = box27686_21_gram1751_run0 := by decide +kernel

private def box27686_21_gram1751_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1751_run0.bind (run row27686Orientation.signs 10 0x856282618621213086b996b861a596a385738273))).map Grid.toRows)
private def box27686_21_gram1751_run32 : Option (Grid 12) := box27686_21_gram1751_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1751_run32_eq : (box27686_21_gram1751_run0.bind (run row27686Orientation.signs 10 0x856282618621213086b996b861a596a385738273)) = box27686_21_gram1751_run32 := by decide +kernel

private theorem box27686_21_gram1751_run : box27686_21_gram1750_left.bind (run row27686Orientation.signs 42 0x856282618621213086b996b861a596a3857382735273a6539843635287a15371862184a082a03270a940213043a732a7a675819382735273a073807391439043a07287a175a1a471a37163715371437132717031) = box27686_21_gram1751_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x856282618621213086b996b861a596a3857382735273a6539843635287a15371862184a082a03270a940213043a732a7a675819382735273a073807391439043a07287a175a1a471a37163715371437132717031 box27686_21_gram1751_run0_eq (box27686_21_gram1751_run32_eq)

def box27686_21_gram1751 : Tree 12 := .close 42 0x856282618621213086b996b861a596a3857382735273a6539843635287a15371862184a082a03270a940213043a732a7a675819382735273a073807391439043a07287a175a1a471a37163715371437132717031
private theorem box27686_21_gram1751_checked : box27686_21_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1750_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1751_run (by decide +kernel)

private def box27686_21_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1750_right.bind (run row27686Orientation.signs 32 0xb765b753b792b562b281b57182619741762192a082a0a9802130861086b9b398b198b19761a581939783a27352738073a653984391439043b7929672635287a1b78153719731403184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a07380737653984391439043a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_21_gram1752_run0 : Option (Grid 12) := box27686_21_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1752_run0_eq : (box27686_21_gram1750_right.bind (run row27686Orientation.signs 32 0xb765b753b792b562b281b57182619741762192a082a0a9802130861086b9b398b198b19761a581939783a27352738073a653984391439043b7929672635287a1b78153719731403184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a07380737653984391439043a072607275a1a471a37143717031)) = box27686_21_gram1752_run0 := by decide +kernel

private def box27686_21_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1752_run0.bind (run row27686Orientation.signs 31 0xb765b753b792b562b281b57182619741762192a082a0a9802130861086b9b398b198b19761a581939783a27352738073a653984391439043b79296726352))).map Grid.toRows)
private def box27686_21_gram1752_run32 : Option (Grid 12) := box27686_21_gram1752_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1752_run32_eq : (box27686_21_gram1752_run0.bind (run row27686Orientation.signs 31 0xb765b753b792b562b281b57182619741762192a082a0a9802130861086b9b398b198b19761a581939783a27352738073a653984391439043b79296726352)) = box27686_21_gram1752_run32 := by decide +kernel

private theorem box27686_21_gram1752_run : box27686_21_gram1750_right.bind (run row27686Orientation.signs 63 0xb765b753b792b562b281b57182619741762192a082a0a9802130861086b9b398b198b19761a581939783a27352738073a653984391439043b7929672635287a1b78153719731403184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a07380737653984391439043a072607275a1a471a37143717031) = box27686_21_gram1752_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0xb765b753b792b562b281b57182619741762192a082a0a9802130861086b9b398b198b19761a581939783a27352738073a653984391439043b7929672635287a1b78153719731403184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a07380737653984391439043a072607275a1a471a37143717031 box27686_21_gram1752_run0_eq (box27686_21_gram1752_run32_eq)

def box27686_21_gram1752 : Tree 12 := .close 63 0xb765b753b792b562b281b57182619741762192a082a0a9802130861086b9b398b198b19761a581939783a27352738073a653984391439043b7929672635287a1b78153719731403184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a07380737653984391439043a072607275a1a471a37143717031
private theorem box27686_21_gram1752_checked : box27686_21_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1750_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1752_run (by decide +kernel)

def box27686_21_gram1750 : Tree 12 := .split 29 0x637276536372b183b398b0839843615287a184a02130b39881935273807398439143403184a0327043a732a787a38493a0738073a37153717031 1 7 (-53528895305238) box27686_21_gram1751 box27686_21_gram1752
private theorem box27686_21_gram1750_checked : box27686_21_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1746_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1750_run box27686_21_gram1750_left_eq box27686_21_gram1750_right_eq box27686_21_gram1751_checked box27686_21_gram1752_checked

def box27686_21_gram1746 : Tree 12 := .split 11 0x98a0a940403143a787a380a3a07375a1a471a371a051 3 7 (95129900223887) box27686_21_gram1747 box27686_21_gram1750
private theorem box27686_21_gram1746_checked : box27686_21_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1745_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1746_run box27686_21_gram1746_left_eq box27686_21_gram1746_right_eq box27686_21_gram1747_checked box27686_21_gram1750_checked

private def box27686_21_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1745_right.bind (run row27686Orientation.signs 13 0x7653637276536372327054715371705132a787a375a1a471a371))).map Grid.toRows)
private def box27686_21_gram1753_run0 : Option (Grid 12) := box27686_21_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1753_run0_eq : (box27686_21_gram1745_right.bind (run row27686Orientation.signs 13 0x7653637276536372327054715371705132a787a375a1a471a371)) = box27686_21_gram1753_run0 := by decide +kernel

private theorem box27686_21_gram1753_run : box27686_21_gram1745_right.bind (run row27686Orientation.signs 13 0x7653637276536372327054715371705132a787a375a1a471a371) = box27686_21_gram1753_run0 :=
  box27686_21_gram1753_run0_eq

private def box27686_21_gram1753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1753_run0 0 0 3 7 (95129900223887) false).map Grid.toRows)
private def box27686_21_gram1753_left : Option (Grid 12) := box27686_21_gram1753_leftRows.map Grid.ofRows
private theorem box27686_21_gram1753_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1753_run0 0 0 3 7 (95129900223887) false = box27686_21_gram1753_left := by decide +kernel

private def box27686_21_gram1753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1753_run0 0 0 3 7 (95129900223887) true).map Grid.toRows)
private def box27686_21_gram1753_right : Option (Grid 12) := box27686_21_gram1753_rightRows.map Grid.ofRows
private theorem box27686_21_gram1753_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1753_run0 0 0 3 7 (95129900223887) true = box27686_21_gram1753_right := by decide +kernel

private def box27686_21_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1753_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617586217621984061a595719731a62184a09740213084938193a27382738073914390436152403198a03270a940213043a732a787a35273a0738073a072a371537170313270))).map Grid.toRows)
private def box27686_21_gram1754_run0 : Option (Grid 12) := box27686_21_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1754_run0_eq : (box27686_21_gram1753_left.bind (run row27686Orientation.signs 32 0x862186b996b898b69675617586217621984061a595719731a62184a09740213084938193a27382738073914390436152403198a03270a940213043a732a787a35273a0738073a072a371537170313270)) = box27686_21_gram1754_run0 := by decide +kernel

private def box27686_21_gram1754_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1754_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b69675617586217621))).map Grid.toRows)
private def box27686_21_gram1754_run32 : Option (Grid 12) := box27686_21_gram1754_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1754_run32_eq : (box27686_21_gram1754_run0.bind (run row27686Orientation.signs 8 0x862186b996b898b69675617586217621)) = box27686_21_gram1754_run32 := by decide +kernel

private theorem box27686_21_gram1754_run : box27686_21_gram1753_left.bind (run row27686Orientation.signs 40 0x862186b996b898b69675617586217621984061a595719731a62184a09740213084938193a27382738073914390436152403198a03270a940213043a732a787a35273a0738073a072a371537170313270) = box27686_21_gram1754_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862186b996b898b69675617586217621984061a595719731a62184a09740213084938193a27382738073914390436152403198a03270a940213043a732a787a35273a0738073a072a371537170313270 box27686_21_gram1754_run0_eq (box27686_21_gram1754_run32_eq)

def box27686_21_gram1754 : Tree 12 := .close 40 0x862186b996b898b69675617586217621984061a595719731a62184a09740213084938193a27382738073914390436152403198a03270a940213043a732a787a35273a0738073a072a371537170313270
private theorem box27686_21_gram1754_checked : box27686_21_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1753_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1754_run (by decide +kernel)

private def box27686_21_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1753_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b99675617598439571762184a061a584938193a273827380739753a653765395439143635252a19571403198a03270a940213043a732a787a35273a073807391436372a072a37153714371973170313270))).map Grid.toRows)
private def box27686_21_gram1755_run0 : Option (Grid 12) := box27686_21_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1755_run0_eq : (box27686_21_gram1753_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b99675617598439571762184a061a584938193a273827380739753a653765395439143635252a19571403198a03270a940213043a732a787a35273a073807391436372a072a37153714371973170313270)) = box27686_21_gram1755_run0 := by decide +kernel

private def box27686_21_gram1755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1755_run0.bind (run row27686Orientation.signs 13 0x108381a280a2826186b99675617598439571762184a061a58493))).map Grid.toRows)
private def box27686_21_gram1755_run32 : Option (Grid 12) := box27686_21_gram1755_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1755_run32_eq : (box27686_21_gram1755_run0.bind (run row27686Orientation.signs 13 0x108381a280a2826186b99675617598439571762184a061a58493)) = box27686_21_gram1755_run32 := by decide +kernel

private theorem box27686_21_gram1755_run : box27686_21_gram1753_right.bind (run row27686Orientation.signs 45 0x108381a280a2826186b99675617598439571762184a061a584938193a273827380739753a653765395439143635252a19571403198a03270a940213043a732a787a35273a073807391436372a072a37153714371973170313270) = box27686_21_gram1755_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x108381a280a2826186b99675617598439571762184a061a584938193a273827380739753a653765395439143635252a19571403198a03270a940213043a732a787a35273a073807391436372a072a37153714371973170313270 box27686_21_gram1755_run0_eq (box27686_21_gram1755_run32_eq)

def box27686_21_gram1755 : Tree 12 := .close 45 0x108381a280a2826186b99675617598439571762184a061a584938193a273827380739753a653765395439143635252a19571403198a03270a940213043a732a787a35273a073807391436372a072a37153714371973170313270
private theorem box27686_21_gram1755_checked : box27686_21_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1753_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1755_run (by decide +kernel)

def box27686_21_gram1753 : Tree 12 := .split 13 0x7653637276536372327054715371705132a787a375a1a471a371 3 7 (95129900223887) box27686_21_gram1754 box27686_21_gram1755
private theorem box27686_21_gram1753_checked : box27686_21_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1745_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1753_run box27686_21_gram1753_left_eq box27686_21_gram1753_right_eq box27686_21_gram1754_checked box27686_21_gram1755_checked

def box27686_21_gram1745 : Tree 12 := .split 1 0x7031 1 10 (127832457398717) box27686_21_gram1746 box27686_21_gram1753
private theorem box27686_21_gram1745_checked : box27686_21_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1737_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1745_run box27686_21_gram1745_left_eq box27686_21_gram1745_right_eq box27686_21_gram1746_checked box27686_21_gram1753_checked

def box27686_21_gram1737 : Tree 12 := .split 6 0x923095415431327043717031 1 7 (-59244553927813) box27686_21_gram1738 box27686_21_gram1745
theorem box27686_21_gram1737_checked : box27686_21_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1736_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1737_run box27686_21_gram1737_left_eq box27686_21_gram1737_right_eq box27686_21_gram1738_checked box27686_21_gram1745_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

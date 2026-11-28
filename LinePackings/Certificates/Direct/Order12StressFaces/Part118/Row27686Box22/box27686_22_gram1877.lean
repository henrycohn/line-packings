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
private def box27686_22_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1876_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031))).map Grid.toRows)
private def box27686_22_gram1877_run0 : Option (Grid 12) := box27686_22_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1877_run0_eq : (box27686_22_gram1876_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031)) = box27686_22_gram1877_run0 := by decide +kernel

private theorem box27686_22_gram1877_run : box27686_22_gram1876_left.bind (run row27686Orientation.signs 6 0x923095415431327043717031) = box27686_22_gram1877_run0 :=
  box27686_22_gram1877_run0_eq

private def box27686_22_gram1877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1877_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1877_left : Option (Grid 12) := box27686_22_gram1877_leftRows.map Grid.ofRows
private theorem box27686_22_gram1877_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1877_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1877_left := by decide +kernel

private def box27686_22_gram1877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1877_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1877_right : Option (Grid 12) := box27686_22_gram1877_rightRows.map Grid.ofRows
private theorem box27686_22_gram1877_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1877_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1877_right := by decide +kernel

private def box27686_22_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1877_left.bind (run row27686Orientation.signs 4 0x5073327175317031))).map Grid.toRows)
private def box27686_22_gram1878_run0 : Option (Grid 12) := box27686_22_gram1878_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1878_run0_eq : (box27686_22_gram1877_left.bind (run row27686Orientation.signs 4 0x5073327175317031)) = box27686_22_gram1878_run0 := by decide +kernel

private theorem box27686_22_gram1878_run : box27686_22_gram1877_left.bind (run row27686Orientation.signs 4 0x5073327175317031) = box27686_22_gram1878_run0 :=
  box27686_22_gram1878_run0_eq

private def box27686_22_gram1878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1878_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1878_left : Option (Grid 12) := box27686_22_gram1878_leftRows.map Grid.ofRows
private theorem box27686_22_gram1878_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1878_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1878_left := by decide +kernel

private def box27686_22_gram1878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1878_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1878_right : Option (Grid 12) := box27686_22_gram1878_rightRows.map Grid.ofRows
private theorem box27686_22_gram1878_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1878_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1878_right := by decide +kernel

private def box27686_22_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1878_left.bind (run row27686Orientation.signs 16 0x76533270637253717051403184a084a743a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1879_run0 : Option (Grid 12) := box27686_22_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1879_run0_eq : (box27686_22_gram1878_left.bind (run row27686Orientation.signs 16 0x76533270637253717051403184a084a743a787a380a3a07375a1a471a371a051)) = box27686_22_gram1879_run0 := by decide +kernel

private theorem box27686_22_gram1879_run : box27686_22_gram1878_left.bind (run row27686Orientation.signs 16 0x76533270637253717051403184a084a743a787a380a3a07375a1a471a371a051) = box27686_22_gram1879_run0 :=
  box27686_22_gram1879_run0_eq

private def box27686_22_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1879_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1879_left : Option (Grid 12) := box27686_22_gram1879_leftRows.map Grid.ofRows
private theorem box27686_22_gram1879_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1879_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1879_left := by decide +kernel

private def box27686_22_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1879_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1879_right : Option (Grid 12) := box27686_22_gram1879_rightRows.map Grid.ofRows
private theorem box27686_22_gram1879_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1879_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1879_right := by decide +kernel

private def box27686_22_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1879_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a591748193978382739173807387a18741a62184a09174819397838073615287a12130917481939783a2735273914387a14031327043a784938193a0739143a3715371437170319840))).map Grid.toRows)
private def box27686_22_gram1880_run0 : Option (Grid 12) := box27686_22_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1880_run0_eq : (box27686_22_gram1879_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a591748193978382739173807387a18741a62184a09174819397838073615287a12130917481939783a2735273914387a14031327043a784938193a0739143a3715371437170319840)) = box27686_22_gram1880_run0 := by decide +kernel

private def box27686_22_gram1880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1880_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a59174819397838273))).map Grid.toRows)
private def box27686_22_gram1880_run32 : Option (Grid 12) := box27686_22_gram1880_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1880_run32_eq : (box27686_22_gram1880_run0.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a59174819397838273)) = box27686_22_gram1880_run32 := by decide +kernel

private def box27686_22_gram1880_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1880_run32.bind (run row27686Orientation.signs 16 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b8))).map Grid.toRows)
private def box27686_22_gram1880_run64 : Option (Grid 12) := box27686_22_gram1880_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1880_run64_eq : (box27686_22_gram1880_run32.bind (run row27686Orientation.signs 16 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b8)) = box27686_22_gram1880_run64 := by decide +kernel

private theorem box27686_22_gram1880_run : box27686_22_gram1879_left.bind (run row27686Orientation.signs 80 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a591748193978382739173807387a18741a62184a09174819397838073615287a12130917481939783a2735273914387a14031327043a784938193a0739143a3715371437170319840) = box27686_22_gram1880_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a591748193978382739173807387a18741a62184a09174819397838073615287a12130917481939783a2735273914387a14031327043a784938193a0739143a3715371437170319840 box27686_22_gram1880_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a59174819397838273 box27686_22_gram1880_run32_eq (box27686_22_gram1880_run64_eq))

def box27686_22_gram1880 : Tree 12 := .close 80 0x86b996b898b69675867597838573967287a1957197318731762192a0984096b861a591748193978391738073769287a19031a621862184a092a082a0a980a940984096b861a591748193978387a19031a6218621984061a591748193978382739173807387a18741a62184a09174819397838073615287a12130917481939783a2735273914387a14031327043a784938193a0739143a3715371437170319840
private theorem box27686_22_gram1880_checked : box27686_22_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1879_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1880_run (by decide +kernel)

private def box27686_22_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1879_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617597838073984387a19571a2718621762184a082a098409740213061a5819397838073a653765391436352327043a787a3a2735273a0736372a37153713271753170319840))).map Grid.toRows)
private def box27686_22_gram1881_run0 : Option (Grid 12) := box27686_22_gram1881_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1881_run0_eq : (box27686_22_gram1879_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617597838073984387a19571a2718621762184a082a098409740213061a5819397838073a653765391436352327043a787a3a2735273a0736372a37153713271753170319840)) = box27686_22_gram1881_run0 := by decide +kernel

private def box27686_22_gram1881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1881_run0.bind (run row27686Orientation.signs 8 0x862182a086b996b89675617597838073))).map Grid.toRows)
private def box27686_22_gram1881_run32 : Option (Grid 12) := box27686_22_gram1881_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1881_run32_eq : (box27686_22_gram1881_run0.bind (run row27686Orientation.signs 8 0x862182a086b996b89675617597838073)) = box27686_22_gram1881_run32 := by decide +kernel

private theorem box27686_22_gram1881_run : box27686_22_gram1879_right.bind (run row27686Orientation.signs 40 0x862182a086b996b89675617597838073984387a19571a2718621762184a082a098409740213061a5819397838073a653765391436352327043a787a3a2735273a0736372a37153713271753170319840) = box27686_22_gram1881_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862182a086b996b89675617597838073984387a19571a2718621762184a082a098409740213061a5819397838073a653765391436352327043a787a3a2735273a0736372a37153713271753170319840 box27686_22_gram1881_run0_eq (box27686_22_gram1881_run32_eq)

def box27686_22_gram1881 : Tree 12 := .close 40 0x862182a086b996b89675617597838073984387a19571a2718621762184a082a098409740213061a5819397838073a653765391436352327043a787a3a2735273a0736372a37153713271753170319840
private theorem box27686_22_gram1881_checked : box27686_22_gram1881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1879_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1881_run (by decide +kernel)

def box27686_22_gram1879 : Tree 12 := .split 16 0x76533270637253717051403184a084a743a787a380a3a07375a1a471a371a051 3 7 (95453350801911) box27686_22_gram1880 box27686_22_gram1881
private theorem box27686_22_gram1879_checked : box27686_22_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1878_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1879_run box27686_22_gram1879_left_eq box27686_22_gram1879_right_eq box27686_22_gram1880_checked box27686_22_gram1881_checked

private def box27686_22_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1878_right.bind (run row27686Orientation.signs 31 0x43a7765380436372a451543184a0804384a0804384a043a78493a351a0515031403198a03270a94043a780735371705187a3a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1882_run0 : Option (Grid 12) := box27686_22_gram1882_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1882_run0_eq : (box27686_22_gram1878_right.bind (run row27686Orientation.signs 31 0x43a7765380436372a451543184a0804384a0804384a043a78493a351a0515031403198a03270a94043a780735371705187a3a07375a154a1a471a371a051)) = box27686_22_gram1882_run0 := by decide +kernel

private theorem box27686_22_gram1882_run : box27686_22_gram1878_right.bind (run row27686Orientation.signs 31 0x43a7765380436372a451543184a0804384a0804384a043a78493a351a0515031403198a03270a94043a780735371705187a3a07375a154a1a471a371a051) = box27686_22_gram1882_run0 :=
  box27686_22_gram1882_run0_eq

private def box27686_22_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1882_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1882_left : Option (Grid 12) := box27686_22_gram1882_leftRows.map Grid.ofRows
private theorem box27686_22_gram1882_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1882_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1882_left := by decide +kernel

private def box27686_22_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1882_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1882_right : Option (Grid 12) := box27686_22_gram1882_rightRows.map Grid.ofRows
private theorem box27686_22_gram1882_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1882_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1882_right := by decide +kernel

private def box27686_22_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1882_left.bind (run row27686Orientation.signs 32 0x826182a086b996b8967561758193807398439543914387a195718621762184a082a09740213043a761a58193a273a653765398439143904380436352a45197415431403184a0327043a787a35273a073914380436372a37153714371703184a03270))).map Grid.toRows)
private def box27686_22_gram1883_run0 : Option (Grid 12) := box27686_22_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1883_run0_eq : (box27686_22_gram1882_left.bind (run row27686Orientation.signs 32 0x826182a086b996b8967561758193807398439543914387a195718621762184a082a09740213043a761a58193a273a653765398439143904380436352a45197415431403184a0327043a787a35273a073914380436372a37153714371703184a03270)) = box27686_22_gram1883_run0 := by decide +kernel

private def box27686_22_gram1883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1883_run0.bind (run row27686Orientation.signs 17 0x826182a086b996b8967561758193807398439543914387a195718621762184a082a0))).map Grid.toRows)
private def box27686_22_gram1883_run32 : Option (Grid 12) := box27686_22_gram1883_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1883_run32_eq : (box27686_22_gram1883_run0.bind (run row27686Orientation.signs 17 0x826182a086b996b8967561758193807398439543914387a195718621762184a082a0)) = box27686_22_gram1883_run32 := by decide +kernel

private theorem box27686_22_gram1883_run : box27686_22_gram1882_left.bind (run row27686Orientation.signs 49 0x826182a086b996b8967561758193807398439543914387a195718621762184a082a09740213043a761a58193a273a653765398439143904380436352a45197415431403184a0327043a787a35273a073914380436372a37153714371703184a03270) = box27686_22_gram1883_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826182a086b996b8967561758193807398439543914387a195718621762184a082a09740213043a761a58193a273a653765398439143904380436352a45197415431403184a0327043a787a35273a073914380436372a37153714371703184a03270 box27686_22_gram1883_run0_eq (box27686_22_gram1883_run32_eq)

def box27686_22_gram1883 : Tree 12 := .close 49 0x826182a086b996b8967561758193807398439543914387a195718621762184a082a09740213043a761a58193a273a653765398439143904380436352a45197415431403184a0327043a787a35273a073914380436372a37153714371703184a03270
private theorem box27686_22_gram1883_checked : box27686_22_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1882_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1883_run (by decide +kernel)

private def box27686_22_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1882_right.bind (run row27686Orientation.signs 32 0x98b69675984395438621762184a082a09740213086b943a732a761a596a38193a2739753a6539843914380436352a451a3515431403184a03270a94043a7a675a3755273a0738073a37163715371327170517531703187a0))).map Grid.toRows)
private def box27686_22_gram1884_run0 : Option (Grid 12) := box27686_22_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1884_run0_eq : (box27686_22_gram1882_right.bind (run row27686Orientation.signs 32 0x98b69675984395438621762184a082a09740213086b943a732a761a596a38193a2739753a6539843914380436352a451a3515431403184a03270a94043a7a675a3755273a0738073a37163715371327170517531703187a0)) = box27686_22_gram1884_run0 := by decide +kernel

private def box27686_22_gram1884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1884_run0.bind (run row27686Orientation.signs 12 0x98b69675984395438621762184a082a09740213086b943a7))).map Grid.toRows)
private def box27686_22_gram1884_run32 : Option (Grid 12) := box27686_22_gram1884_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1884_run32_eq : (box27686_22_gram1884_run0.bind (run row27686Orientation.signs 12 0x98b69675984395438621762184a082a09740213086b943a7)) = box27686_22_gram1884_run32 := by decide +kernel

private theorem box27686_22_gram1884_run : box27686_22_gram1882_right.bind (run row27686Orientation.signs 44 0x98b69675984395438621762184a082a09740213086b943a732a761a596a38193a2739753a6539843914380436352a451a3515431403184a03270a94043a7a675a3755273a0738073a37163715371327170517531703187a0) = box27686_22_gram1884_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b69675984395438621762184a082a09740213086b943a732a761a596a38193a2739753a6539843914380436352a451a3515431403184a03270a94043a7a675a3755273a0738073a37163715371327170517531703187a0 box27686_22_gram1884_run0_eq (box27686_22_gram1884_run32_eq)

def box27686_22_gram1884 : Tree 12 := .close 44 0x98b69675984395438621762184a082a09740213086b943a732a761a596a38193a2739753a6539843914380436352a451a3515431403184a03270a94043a7a675a3755273a0738073a37163715371327170517531703187a0
private theorem box27686_22_gram1884_checked : box27686_22_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1882_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1884_run (by decide +kernel)

def box27686_22_gram1882 : Tree 12 := .split 31 0x43a7765380436372a451543184a0804384a0804384a043a78493a351a0515031403198a03270a94043a780735371705187a3a07375a154a1a471a371a051 3 7 (95453350801911) box27686_22_gram1883 box27686_22_gram1884
private theorem box27686_22_gram1882_checked : box27686_22_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1878_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1882_run box27686_22_gram1882_left_eq box27686_22_gram1882_right_eq box27686_22_gram1883_checked box27686_22_gram1884_checked

def box27686_22_gram1878 : Tree 12 := .split 4 0x5073327175317031 1 10 (128174959840615) box27686_22_gram1879 box27686_22_gram1882
private theorem box27686_22_gram1878_checked : box27686_22_gram1878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1877_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1878_run box27686_22_gram1878_left_eq box27686_22_gram1878_right_eq box27686_22_gram1879_checked box27686_22_gram1882_checked

private def box27686_22_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1877_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_22_gram1885_run0 : Option (Grid 12) := box27686_22_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1885_run0_eq : (box27686_22_gram1877_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_22_gram1885_run0 := by decide +kernel

private theorem box27686_22_gram1885_run : box27686_22_gram1877_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_22_gram1885_run0 :=
  box27686_22_gram1885_run0_eq

private def box27686_22_gram1885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1885_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram1885_left : Option (Grid 12) := box27686_22_gram1885_leftRows.map Grid.ofRows
private theorem box27686_22_gram1885_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1885_run0 0 0 1 10 (128174959840615) false = box27686_22_gram1885_left := by decide +kernel

private def box27686_22_gram1885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1885_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram1885_right : Option (Grid 12) := box27686_22_gram1885_rightRows.map Grid.ofRows
private theorem box27686_22_gram1885_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1885_run0 0 0 1 10 (128174959840615) true = box27686_22_gram1885_right := by decide +kernel

private def box27686_22_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1885_left.bind (run row27686Orientation.signs 15 0x984084938073403184a0984084a743a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_22_gram1886_run0 : Option (Grid 12) := box27686_22_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1886_run0_eq : (box27686_22_gram1885_left.bind (run row27686Orientation.signs 15 0x984084938073403184a0984084a743a787a380a3a07375a1a471a371a051)) = box27686_22_gram1886_run0 := by decide +kernel

private theorem box27686_22_gram1886_run : box27686_22_gram1885_left.bind (run row27686Orientation.signs 15 0x984084938073403184a0984084a743a787a380a3a07375a1a471a371a051) = box27686_22_gram1886_run0 :=
  box27686_22_gram1886_run0_eq

private def box27686_22_gram1886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1886_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1886_left : Option (Grid 12) := box27686_22_gram1886_leftRows.map Grid.ofRows
private theorem box27686_22_gram1886_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1886_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1886_left := by decide +kernel

private def box27686_22_gram1886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1886_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1886_right : Option (Grid 12) := box27686_22_gram1886_rightRows.map Grid.ofRows
private theorem box27686_22_gram1886_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1886_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1886_right := by decide +kernel

private def box27686_22_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1886_left.bind (run row27686Orientation.signs 21 0x6372b183b08376536372b398984384a081938073914340313270a94043a732a787a3a073a072a3717031))).map Grid.toRows)
private def box27686_22_gram1887_run0 : Option (Grid 12) := box27686_22_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1887_run0_eq : (box27686_22_gram1886_left.bind (run row27686Orientation.signs 21 0x6372b183b08376536372b398984384a081938073914340313270a94043a732a787a3a073a072a3717031)) = box27686_22_gram1887_run0 := by decide +kernel

private theorem box27686_22_gram1887_run : box27686_22_gram1886_left.bind (run row27686Orientation.signs 21 0x6372b183b08376536372b398984384a081938073914340313270a94043a732a787a3a073a072a3717031) = box27686_22_gram1887_run0 :=
  box27686_22_gram1887_run0_eq

private def box27686_22_gram1887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1887_run0 0 0 1 7 (-54017911914965) false).map Grid.toRows)
private def box27686_22_gram1887_left : Option (Grid 12) := box27686_22_gram1887_leftRows.map Grid.ofRows
private theorem box27686_22_gram1887_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1887_run0 0 0 1 7 (-54017911914965) false = box27686_22_gram1887_left := by decide +kernel

private def box27686_22_gram1887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1887_run0 0 0 1 7 (-54017911914965) true).map Grid.toRows)
private def box27686_22_gram1887_right : Option (Grid 12) := box27686_22_gram1887_rightRows.map Grid.ofRows
private theorem box27686_22_gram1887_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1887_run0 0 0 1 7 (-54017911914965) true = box27686_22_gram1887_right := by decide +kernel

private def box27686_22_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1887_left.bind (run row27686Orientation.signs 32 0x8053856285718261862186b996b861a596a381938673827352732173a6539843914376929672635287a184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031))).map Grid.toRows)
private def box27686_22_gram1888_run0 : Option (Grid 12) := box27686_22_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1888_run0_eq : (box27686_22_gram1887_left.bind (run row27686Orientation.signs 32 0x8053856285718261862186b996b861a596a381938673827352732173a6539843914376929672635287a184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031)) = box27686_22_gram1888_run0 := by decide +kernel

private def box27686_22_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1888_run0.bind (run row27686Orientation.signs 16 0x8053856285718261862186b996b861a596a381938673827352732173a6539843))).map Grid.toRows)
private def box27686_22_gram1888_run32 : Option (Grid 12) := box27686_22_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1888_run32_eq : (box27686_22_gram1888_run0.bind (run row27686Orientation.signs 16 0x8053856285718261862186b996b861a596a381938673827352732173a6539843)) = box27686_22_gram1888_run32 := by decide +kernel

private theorem box27686_22_gram1888_run : box27686_22_gram1887_left.bind (run row27686Orientation.signs 48 0x8053856285718261862186b996b861a596a381938673827352732173a6539843914376929672635287a184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031) = box27686_22_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x8053856285718261862186b996b861a596a381938673827352732173a6539843914376929672635287a184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031 box27686_22_gram1888_run0_eq (box27686_22_gram1888_run32_eq)

def box27686_22_gram1888 : Tree 12 := .close 48 0x8053856285718261862186b996b861a596a381938673827352732173a6539843914376929672635287a184a092a03270a94043a732a7a6758193a9839783a2735273a073807391439043a07287a175a1a471a371637153714371327197417031
private theorem box27686_22_gram1888_checked : box27686_22_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1887_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1888_run (by decide +kernel)

private def box27686_22_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1887_right.bind (run row27686Orientation.signs 32 0xb1766175b753b792b562b2819741762192a082a0b398b198b19761a5b184849381939783b183527321738073a653984391439043635287a1b781537184a03270b740b398b09843a732a7b18498a387a384938193a983a2735273a073807376539143a07287a175a1a471a3715371437197417031))).map Grid.toRows)
private def box27686_22_gram1889_run0 : Option (Grid 12) := box27686_22_gram1889_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1889_run0_eq : (box27686_22_gram1887_right.bind (run row27686Orientation.signs 32 0xb1766175b753b792b562b2819741762192a082a0b398b198b19761a5b184849381939783b183527321738073a653984391439043635287a1b781537184a03270b740b398b09843a732a7b18498a387a384938193a983a2735273a073807376539143a07287a175a1a471a3715371437197417031)) = box27686_22_gram1889_run0 := by decide +kernel

private def box27686_22_gram1889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1889_run0.bind (run row27686Orientation.signs 26 0xb1766175b753b792b562b2819741762192a082a0b398b198b19761a5b184849381939783b183527321738073a653984391439043))).map Grid.toRows)
private def box27686_22_gram1889_run32 : Option (Grid 12) := box27686_22_gram1889_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1889_run32_eq : (box27686_22_gram1889_run0.bind (run row27686Orientation.signs 26 0xb1766175b753b792b562b2819741762192a082a0b398b198b19761a5b184849381939783b183527321738073a653984391439043)) = box27686_22_gram1889_run32 := by decide +kernel

private theorem box27686_22_gram1889_run : box27686_22_gram1887_right.bind (run row27686Orientation.signs 58 0xb1766175b753b792b562b2819741762192a082a0b398b198b19761a5b184849381939783b183527321738073a653984391439043635287a1b781537184a03270b740b398b09843a732a7b18498a387a384938193a983a2735273a073807376539143a07287a175a1a471a3715371437197417031) = box27686_22_gram1889_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb1766175b753b792b562b2819741762192a082a0b398b198b19761a5b184849381939783b183527321738073a653984391439043635287a1b781537184a03270b740b398b09843a732a7b18498a387a384938193a983a2735273a073807376539143a07287a175a1a471a3715371437197417031 box27686_22_gram1889_run0_eq (box27686_22_gram1889_run32_eq)

def box27686_22_gram1889 : Tree 12 := .close 58 0xb1766175b753b792b562b2819741762192a082a0b398b198b19761a5b184849381939783b183527321738073a653984391439043635287a1b781537184a03270b740b398b09843a732a7b18498a387a384938193a983a2735273a073807376539143a07287a175a1a471a3715371437197417031
private theorem box27686_22_gram1889_checked : box27686_22_gram1889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1887_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1889_run (by decide +kernel)

def box27686_22_gram1887 : Tree 12 := .split 21 0x6372b183b08376536372b398984384a081938073914340313270a94043a732a787a3a073a072a3717031 1 7 (-54017911914965) box27686_22_gram1888 box27686_22_gram1889
private theorem box27686_22_gram1887_checked : box27686_22_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1886_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1887_run box27686_22_gram1887_left_eq box27686_22_gram1887_right_eq box27686_22_gram1888_checked box27686_22_gram1889_checked

private def box27686_22_gram1890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1886_right.bind (run row27686Orientation.signs 26 0x63727653b18384a0b398b08380739843637287a184a0b3988193807398439143403184a0327043a732a787a3a0738073a3717031))).map Grid.toRows)
private def box27686_22_gram1890_run0 : Option (Grid 12) := box27686_22_gram1890_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1890_run0_eq : (box27686_22_gram1886_right.bind (run row27686Orientation.signs 26 0x63727653b18384a0b398b08380739843637287a184a0b3988193807398439143403184a0327043a732a787a3a0738073a3717031)) = box27686_22_gram1890_run0 := by decide +kernel

private theorem box27686_22_gram1890_run : box27686_22_gram1886_right.bind (run row27686Orientation.signs 26 0x63727653b18384a0b398b08380739843637287a184a0b3988193807398439143403184a0327043a732a787a3a0738073a3717031) = box27686_22_gram1890_run0 :=
  box27686_22_gram1890_run0_eq

private def box27686_22_gram1890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1890_run0 0 0 1 7 (-54017911914965) false).map Grid.toRows)
private def box27686_22_gram1890_left : Option (Grid 12) := box27686_22_gram1890_leftRows.map Grid.ofRows
private theorem box27686_22_gram1890_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1890_run0 0 0 1 7 (-54017911914965) false = box27686_22_gram1890_left := by decide +kernel

private def box27686_22_gram1890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1890_run0 0 0 1 7 (-54017911914965) true).map Grid.toRows)
private def box27686_22_gram1890_right : Option (Grid 12) := box27686_22_gram1890_rightRows.map Grid.ofRows
private theorem box27686_22_gram1890_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1890_run0 0 0 1 7 (-54017911914965) true = box27686_22_gram1890_right := by decide +kernel

private def box27686_22_gram1891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1890_left.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043b792635287a153719741403184a092a03270a940b39843a732a7a6758193a983a2735273a073807398439143904387a175a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_22_gram1891_run0 : Option (Grid 12) := box27686_22_gram1891_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1891_run0_eq : (box27686_22_gram1890_left.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043b792635287a153719741403184a092a03270a940b39843a732a7a6758193a983a2735273a073807398439143904387a175a1a471a37163715371437132717031)) = box27686_22_gram1891_run0 := by decide +kernel

private def box27686_22_gram1891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1891_run0.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043))).map Grid.toRows)
private def box27686_22_gram1891_run32 : Option (Grid 12) := box27686_22_gram1891_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1891_run32_eq : (box27686_22_gram1891_run0.bind (run row27686Orientation.signs 32 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043)) = box27686_22_gram1891_run32 := by decide +kernel

private def box27686_22_gram1891_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1891_run32.bind (run row27686Orientation.signs 1 0xb176))).map Grid.toRows)
private def box27686_22_gram1891_run64 : Option (Grid 12) := box27686_22_gram1891_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1891_run64_eq : (box27686_22_gram1891_run32.bind (run row27686Orientation.signs 1 0xb176)) = box27686_22_gram1891_run64 := by decide +kernel

private theorem box27686_22_gram1891_run : box27686_22_gram1890_left.bind (run row27686Orientation.signs 65 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043b792635287a153719741403184a092a03270a940b39843a732a7a6758193a983a2735273a073807398439143904387a175a1a471a37163715371437132717031) = box27686_22_gram1891_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043b792635287a153719741403184a092a03270a940b39843a732a7a6758193a983a2735273a073807398439143904387a175a1a471a37163715371437132717031 box27686_22_gram1891_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043 box27686_22_gram1891_run32_eq (box27686_22_gram1891_run64_eq))

def box27686_22_gram1891 : Tree 12 := .close 65 0xb1766175b183b763b753b792b5626352b281826197418621762192a0a98086b9b398b19761a596a3b79381939783b183a2738273527321738073a653984391439043b792635287a153719741403184a092a03270a940b39843a732a7a6758193a983a2735273a073807398439143904387a175a1a471a37163715371437132717031
private theorem box27686_22_gram1891_checked : box27686_22_gram1891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1890_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1891_run (by decide +kernel)

private def box27686_22_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1890_right.bind (run row27686Orientation.signs 32 0xb1766175b765b183b763b753b792b5626352b2819741762192a082a02130b398b597b19761a581939783b183a27382735273a65398439143b792635287a1b78195715371974184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a0738073984391439043a07275a1a471a3716371537143717031))).map Grid.toRows)
private def box27686_22_gram1892_run0 : Option (Grid 12) := box27686_22_gram1892_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1892_run0_eq : (box27686_22_gram1890_right.bind (run row27686Orientation.signs 32 0xb1766175b765b183b763b753b792b5626352b2819741762192a082a02130b398b597b19761a581939783b183a27382735273a65398439143b792635287a1b78195715371974184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a0738073984391439043a07275a1a471a3716371537143717031)) = box27686_22_gram1892_run0 := by decide +kernel

private def box27686_22_gram1892_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1892_run0.bind (run row27686Orientation.signs 30 0xb1766175b765b183b763b753b792b5626352b2819741762192a082a02130b398b597b19761a581939783b183a27382735273a65398439143b7926352))).map Grid.toRows)
private def box27686_22_gram1892_run32 : Option (Grid 12) := box27686_22_gram1892_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1892_run32_eq : (box27686_22_gram1892_run0.bind (run row27686Orientation.signs 30 0xb1766175b765b183b763b753b792b5626352b2819741762192a082a02130b398b597b19761a581939783b183a27382735273a65398439143b7926352)) = box27686_22_gram1892_run32 := by decide +kernel

private theorem box27686_22_gram1892_run : box27686_22_gram1890_right.bind (run row27686Orientation.signs 62 0xb1766175b765b183b763b753b792b5626352b2819741762192a082a02130b398b597b19761a581939783b183a27382735273a65398439143b792635287a1b78195715371974184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a0738073984391439043a07275a1a471a3716371537143717031) = box27686_22_gram1892_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xb1766175b765b183b763b753b792b5626352b2819741762192a082a02130b398b597b19761a581939783b183a27382735273a65398439143b792635287a1b78195715371974184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a0738073984391439043a07275a1a471a3716371537143717031 box27686_22_gram1892_run0_eq (box27686_22_gram1892_run32_eq)

def box27686_22_gram1892 : Tree 12 := .close 62 0xb1766175b765b183b763b753b792b5626352b2819741762192a082a02130b398b597b19761a581939783b183a27382735273a65398439143b792635287a1b78195715371974184a092a03270a940b740b09843a732a787a3b1938193a983a2735273a0738073984391439043a07275a1a471a3716371537143717031
private theorem box27686_22_gram1892_checked : box27686_22_gram1892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1890_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1892_run (by decide +kernel)

def box27686_22_gram1890 : Tree 12 := .split 26 0x63727653b18384a0b398b08380739843637287a184a0b3988193807398439143403184a0327043a732a787a3a0738073a3717031 1 7 (-54017911914965) box27686_22_gram1891 box27686_22_gram1892
private theorem box27686_22_gram1890_checked : box27686_22_gram1890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1886_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1890_run box27686_22_gram1890_left_eq box27686_22_gram1890_right_eq box27686_22_gram1891_checked box27686_22_gram1892_checked

def box27686_22_gram1886 : Tree 12 := .split 15 0x984084938073403184a0984084a743a787a380a3a07375a1a471a371a051 3 7 (95453350801911) box27686_22_gram1887 box27686_22_gram1890
private theorem box27686_22_gram1886_checked : box27686_22_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1885_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1886_run box27686_22_gram1886_left_eq box27686_22_gram1886_right_eq box27686_22_gram1887_checked box27686_22_gram1890_checked

private def box27686_22_gram1893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1885_right.bind (run row27686Orientation.signs 15 0x76536372765363723270547153717051403143a732a787a375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1893_run0 : Option (Grid 12) := box27686_22_gram1893_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1893_run0_eq : (box27686_22_gram1885_right.bind (run row27686Orientation.signs 15 0x76536372765363723270547153717051403143a732a787a375a1a471a371)) = box27686_22_gram1893_run0 := by decide +kernel

private theorem box27686_22_gram1893_run : box27686_22_gram1885_right.bind (run row27686Orientation.signs 15 0x76536372765363723270547153717051403143a732a787a375a1a471a371) = box27686_22_gram1893_run0 :=
  box27686_22_gram1893_run0_eq

private def box27686_22_gram1893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1893_run0 0 0 3 7 (95453350801911) false).map Grid.toRows)
private def box27686_22_gram1893_left : Option (Grid 12) := box27686_22_gram1893_leftRows.map Grid.ofRows
private theorem box27686_22_gram1893_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1893_run0 0 0 3 7 (95453350801911) false = box27686_22_gram1893_left := by decide +kernel

private def box27686_22_gram1893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1893_run0 0 0 3 7 (95453350801911) true).map Grid.toRows)
private def box27686_22_gram1893_right : Option (Grid 12) := box27686_22_gram1893_rightRows.map Grid.ofRows
private theorem box27686_22_gram1893_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1893_run0 0 0 3 7 (95453350801911) true = box27686_22_gram1893_right := by decide +kernel

private def box27686_22_gram1894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1893_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617586217621984061a595719731a62184a0213084938193a2738273807395439143615295719731403132709840213084a743a732a787a35273a07380739143a072a371537170313270))).map Grid.toRows)
private def box27686_22_gram1894_run0 : Option (Grid 12) := box27686_22_gram1894_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1894_run0_eq : (box27686_22_gram1893_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b69675617586217621984061a595719731a62184a0213084938193a2738273807395439143615295719731403132709840213084a743a732a787a35273a07380739143a072a371537170313270)) = box27686_22_gram1894_run0 := by decide +kernel

private def box27686_22_gram1894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1894_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b898b69675617586217621984061a5))).map Grid.toRows)
private def box27686_22_gram1894_run32 : Option (Grid 12) := box27686_22_gram1894_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1894_run32_eq : (box27686_22_gram1894_run0.bind (run row27686Orientation.signs 12 0x81628132826186b996b898b69675617586217621984061a5)) = box27686_22_gram1894_run32 := by decide +kernel

private theorem box27686_22_gram1894_run : box27686_22_gram1893_left.bind (run row27686Orientation.signs 44 0x81628132826186b996b898b69675617586217621984061a595719731a62184a0213084938193a2738273807395439143615295719731403132709840213084a743a732a787a35273a07380739143a072a371537170313270) = box27686_22_gram1894_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x81628132826186b996b898b69675617586217621984061a595719731a62184a0213084938193a2738273807395439143615295719731403132709840213084a743a732a787a35273a07380739143a072a371537170313270 box27686_22_gram1894_run0_eq (box27686_22_gram1894_run32_eq)

def box27686_22_gram1894 : Tree 12 := .close 44 0x81628132826186b996b898b69675617586217621984061a595719731a62184a0213084938193a2738273807395439143615295719731403132709840213084a743a732a787a35273a07380739143a072a371537170313270
private theorem box27686_22_gram1894_checked : box27686_22_gram1894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1893_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1894_run (by decide +kernel)

private def box27686_22_gram1895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1893_right.bind (run row27686Orientation.signs 32 0x98b686a58573a67196718761762186b9967561759843762198a084a0213061a5849380739753a653765395439143635252a19571a0515431403198a03270a940213043a732a787a35273a0738073975391436372a37153717031))).map Grid.toRows)
private def box27686_22_gram1895_run0 : Option (Grid 12) := box27686_22_gram1895_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1895_run0_eq : (box27686_22_gram1893_right.bind (run row27686Orientation.signs 32 0x98b686a58573a67196718761762186b9967561759843762198a084a0213061a5849380739753a653765395439143635252a19571a0515431403198a03270a940213043a732a787a35273a0738073975391436372a37153717031)) = box27686_22_gram1895_run0 := by decide +kernel

private def box27686_22_gram1895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1895_run0.bind (run row27686Orientation.signs 13 0x98b686a58573a67196718761762186b9967561759843762198a0))).map Grid.toRows)
private def box27686_22_gram1895_run32 : Option (Grid 12) := box27686_22_gram1895_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1895_run32_eq : (box27686_22_gram1895_run0.bind (run row27686Orientation.signs 13 0x98b686a58573a67196718761762186b9967561759843762198a0)) = box27686_22_gram1895_run32 := by decide +kernel

private theorem box27686_22_gram1895_run : box27686_22_gram1893_right.bind (run row27686Orientation.signs 45 0x98b686a58573a67196718761762186b9967561759843762198a084a0213061a5849380739753a653765395439143635252a19571a0515431403198a03270a940213043a732a787a35273a0738073975391436372a37153717031) = box27686_22_gram1895_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b686a58573a67196718761762186b9967561759843762198a084a0213061a5849380739753a653765395439143635252a19571a0515431403198a03270a940213043a732a787a35273a0738073975391436372a37153717031 box27686_22_gram1895_run0_eq (box27686_22_gram1895_run32_eq)

def box27686_22_gram1895 : Tree 12 := .close 45 0x98b686a58573a67196718761762186b9967561759843762198a084a0213061a5849380739753a653765395439143635252a19571a0515431403198a03270a940213043a732a787a35273a0738073975391436372a37153717031
private theorem box27686_22_gram1895_checked : box27686_22_gram1895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1893_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1895_run (by decide +kernel)

def box27686_22_gram1893 : Tree 12 := .split 15 0x76536372765363723270547153717051403143a732a787a375a1a471a371 3 7 (95453350801911) box27686_22_gram1894 box27686_22_gram1895
private theorem box27686_22_gram1893_checked : box27686_22_gram1893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1885_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1893_run box27686_22_gram1893_left_eq box27686_22_gram1893_right_eq box27686_22_gram1894_checked box27686_22_gram1895_checked

def box27686_22_gram1885 : Tree 12 := .split 2 0x50737031 1 10 (128174959840615) box27686_22_gram1886 box27686_22_gram1893
private theorem box27686_22_gram1885_checked : box27686_22_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1877_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1885_run box27686_22_gram1885_left_eq box27686_22_gram1885_right_eq box27686_22_gram1886_checked box27686_22_gram1893_checked

def box27686_22_gram1877 : Tree 12 := .split 6 0x923095415431327043717031 1 7 (-59722300216938) box27686_22_gram1878 box27686_22_gram1885
theorem box27686_22_gram1877_checked : box27686_22_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1876_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1877_run box27686_22_gram1877_left_eq box27686_22_gram1877_right_eq box27686_22_gram1878_checked box27686_22_gram1885_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

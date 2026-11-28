module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2086_left.bind (run row27686Orientation.signs 3 0x954154314371))).map Grid.toRows)
private def box27686_24_gram2087_run0 : Option (Grid 12) := box27686_24_gram2087_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2087_run0_eq : (box27686_24_gram2086_left.bind (run row27686Orientation.signs 3 0x954154314371)) = box27686_24_gram2087_run0 := by decide +kernel

private theorem box27686_24_gram2087_run : box27686_24_gram2086_left.bind (run row27686Orientation.signs 3 0x954154314371) = box27686_24_gram2087_run0 :=
  box27686_24_gram2087_run0_eq

private def box27686_24_gram2087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2087_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram2087_left : Option (Grid 12) := box27686_24_gram2087_leftRows.map Grid.ofRows
private theorem box27686_24_gram2087_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2087_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram2087_left := by decide +kernel

private def box27686_24_gram2087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2087_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram2087_right : Option (Grid 12) := box27686_24_gram2087_rightRows.map Grid.ofRows
private theorem box27686_24_gram2087_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2087_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram2087_right := by decide +kernel

private def box27686_24_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2087_left.bind (run row27686Orientation.signs 6 0x807350733271973175317031))).map Grid.toRows)
private def box27686_24_gram2088_run0 : Option (Grid 12) := box27686_24_gram2088_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2088_run0_eq : (box27686_24_gram2087_left.bind (run row27686Orientation.signs 6 0x807350733271973175317031)) = box27686_24_gram2088_run0 := by decide +kernel

private theorem box27686_24_gram2088_run : box27686_24_gram2087_left.bind (run row27686Orientation.signs 6 0x807350733271973175317031) = box27686_24_gram2088_run0 :=
  box27686_24_gram2088_run0_eq

private def box27686_24_gram2088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2088_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2088_left : Option (Grid 12) := box27686_24_gram2088_leftRows.map Grid.ofRows
private theorem box27686_24_gram2088_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2088_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2088_left := by decide +kernel

private def box27686_24_gram2088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2088_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2088_right : Option (Grid 12) := box27686_24_gram2088_rightRows.map Grid.ofRows
private theorem box27686_24_gram2088_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2088_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2088_right := by decide +kernel

private def box27686_24_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2088_left.bind (run row27686Orientation.signs 13 0x84a0327054717051403184a743a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2089_run0 : Option (Grid 12) := box27686_24_gram2089_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2089_run0_eq : (box27686_24_gram2088_left.bind (run row27686Orientation.signs 13 0x84a0327054717051403184a743a787a3a07375a1a471a371a051)) = box27686_24_gram2089_run0 := by decide +kernel

private theorem box27686_24_gram2089_run : box27686_24_gram2088_left.bind (run row27686Orientation.signs 13 0x84a0327054717051403184a743a787a3a07375a1a471a371a051) = box27686_24_gram2089_run0 :=
  box27686_24_gram2089_run0_eq

private def box27686_24_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2089_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram2089_left : Option (Grid 12) := box27686_24_gram2089_leftRows.map Grid.ofRows
private theorem box27686_24_gram2089_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2089_run0 0 0 3 7 (96102164705950) false = box27686_24_gram2089_left := by decide +kernel

private def box27686_24_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2089_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram2089_right : Option (Grid 12) := box27686_24_gram2089_rightRows.map Grid.ofRows
private theorem box27686_24_gram2089_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2089_run0 0 0 3 7 (96102164705950) true = box27686_24_gram2089_right := by decide +kernel

private def box27686_24_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2089_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b896a561a576a2a6218621a980984061a5a62184a082a061a597838273807387a19571a6219740213084938193a27395439143615295713270a940213043a75273a0739143a3715371703132709840))).map Grid.toRows)
private def box27686_24_gram2090_run0 : Option (Grid 12) := box27686_24_gram2090_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2090_run0_eq : (box27686_24_gram2089_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b896a561a576a2a6218621a980984061a5a62184a082a061a597838273807387a19571a6219740213084938193a27395439143615295713270a940213043a75273a0739143a3715371703132709840)) = box27686_24_gram2090_run0 := by decide +kernel

private def box27686_24_gram2090_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2090_run0.bind (run row27686Orientation.signs 13 0x98b696758621762186b996b896a561a576a2a6218621a9809840))).map Grid.toRows)
private def box27686_24_gram2090_run32 : Option (Grid 12) := box27686_24_gram2090_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2090_run32_eq : (box27686_24_gram2090_run0.bind (run row27686Orientation.signs 13 0x98b696758621762186b996b896a561a576a2a6218621a9809840)) = box27686_24_gram2090_run32 := by decide +kernel

private theorem box27686_24_gram2090_run : box27686_24_gram2089_left.bind (run row27686Orientation.signs 45 0x98b696758621762186b996b896a561a576a2a6218621a980984061a5a62184a082a061a597838273807387a19571a6219740213084938193a27395439143615295713270a940213043a75273a0739143a3715371703132709840) = box27686_24_gram2090_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b696758621762186b996b896a561a576a2a6218621a980984061a5a62184a082a061a597838273807387a19571a6219740213084938193a27395439143615295713270a940213043a75273a0739143a3715371703132709840 box27686_24_gram2090_run0_eq (box27686_24_gram2090_run32_eq)

def box27686_24_gram2090 : Tree 12 := .close 45 0x98b696758621762186b996b896a561a576a2a6218621a980984061a5a62184a082a061a597838273807387a19571a6219740213084938193a27395439143615295713270a940213043a75273a0739143a3715371703132709840
private theorem box27686_24_gram2090_checked : box27686_24_gram2090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2089_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2090_run (by decide +kernel)

private def box27686_24_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2089_right.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758073984395439571a2718621762187a084a082a098409740213081938073765391436152a27140313270213043a787a3a2735273a0736372a37153713271753170319840))).map Grid.toRows)
private def box27686_24_gram2091_run0 : Option (Grid 12) := box27686_24_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2091_run0_eq : (box27686_24_gram2089_right.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758073984395439571a2718621762187a084a082a098409740213081938073765391436152a27140313270213043a787a3a2735273a0736372a37153713271753170319840)) = box27686_24_gram2091_run0 := by decide +kernel

private def box27686_24_gram2091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2091_run0.bind (run row27686Orientation.signs 8 0x862182a086b996b89675617580739843))).map Grid.toRows)
private def box27686_24_gram2091_run32 : Option (Grid 12) := box27686_24_gram2091_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2091_run32_eq : (box27686_24_gram2091_run0.bind (run row27686Orientation.signs 8 0x862182a086b996b89675617580739843)) = box27686_24_gram2091_run32 := by decide +kernel

private theorem box27686_24_gram2091_run : box27686_24_gram2089_right.bind (run row27686Orientation.signs 40 0x862182a086b996b8967561758073984395439571a2718621762187a084a082a098409740213081938073765391436152a27140313270213043a787a3a2735273a0736372a37153713271753170319840) = box27686_24_gram2091_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862182a086b996b8967561758073984395439571a2718621762187a084a082a098409740213081938073765391436152a27140313270213043a787a3a2735273a0736372a37153713271753170319840 box27686_24_gram2091_run0_eq (box27686_24_gram2091_run32_eq)

def box27686_24_gram2091 : Tree 12 := .close 40 0x862182a086b996b8967561758073984395439571a2718621762187a084a082a098409740213081938073765391436152a27140313270213043a787a3a2735273a0736372a37153713271753170319840
private theorem box27686_24_gram2091_checked : box27686_24_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2089_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2091_run (by decide +kernel)

def box27686_24_gram2089 : Tree 12 := .split 13 0x84a0327054717051403184a743a787a3a07375a1a471a371a051 3 7 (96102164705950) box27686_24_gram2090 box27686_24_gram2091
private theorem box27686_24_gram2089_checked : box27686_24_gram2089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2088_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2089_run box27686_24_gram2089_left_eq box27686_24_gram2089_right_eq box27686_24_gram2090_checked box27686_24_gram2091_checked

private def box27686_24_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2088_right.bind (run row27686Orientation.signs 32 0x804384a08043637284a0804384a0804384a0804384a0804384a08043a4515431403184a043a75273765380436372a451a3514351a0515431503184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2092_run0 : Option (Grid 12) := box27686_24_gram2092_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2092_run0_eq : (box27686_24_gram2088_right.bind (run row27686Orientation.signs 32 0x804384a08043637284a0804384a0804384a0804384a0804384a08043a4515431403184a043a75273765380436372a451a3514351a0515431503184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051)) = box27686_24_gram2092_run0 := by decide +kernel

private def box27686_24_gram2092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2092_run0.bind (run row27686Orientation.signs 15 0x804384a08043637284a0804384a0804384a0804384a0804384a08043a451))).map Grid.toRows)
private def box27686_24_gram2092_run32 : Option (Grid 12) := box27686_24_gram2092_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2092_run32_eq : (box27686_24_gram2092_run0.bind (run row27686Orientation.signs 15 0x804384a08043637284a0804384a0804384a0804384a0804384a08043a451)) = box27686_24_gram2092_run32 := by decide +kernel

private theorem box27686_24_gram2092_run : box27686_24_gram2088_right.bind (run row27686Orientation.signs 47 0x804384a08043637284a0804384a0804384a0804384a0804384a08043a4515431403184a043a75273765380436372a451a3514351a0515431503184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051) = box27686_24_gram2092_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x804384a08043637284a0804384a0804384a0804384a0804384a08043a4515431403184a043a75273765380436372a451a3514351a0515431503184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051 box27686_24_gram2092_run0_eq (box27686_24_gram2092_run32_eq)

private def box27686_24_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2092_run32 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram2092_left : Option (Grid 12) := box27686_24_gram2092_leftRows.map Grid.ofRows
private theorem box27686_24_gram2092_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2092_run32 0 0 3 7 (96102164705950) false = box27686_24_gram2092_left := by decide +kernel

private def box27686_24_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2092_run32 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram2092_right : Option (Grid 12) := box27686_24_gram2092_rightRows.map Grid.ofRows
private theorem box27686_24_gram2092_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2092_run32 0 0 3 7 (96102164705950) true = box27686_24_gram2092_right := by decide +kernel

private def box27686_24_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2092_left.bind (run row27686Orientation.signs 32 0x826182a086b996b89675617580739843954387a195718621762187a084a082a09740213043a761a58193a273a653765398439143904380436352a4515431403184a0327043a75273a073a37153717031))).map Grid.toRows)
private def box27686_24_gram2093_run0 : Option (Grid 12) := box27686_24_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2093_run0_eq : (box27686_24_gram2092_left.bind (run row27686Orientation.signs 32 0x826182a086b996b89675617580739843954387a195718621762187a084a082a09740213043a761a58193a273a653765398439143904380436352a4515431403184a0327043a75273a073a37153717031)) = box27686_24_gram2093_run0 := by decide +kernel

private def box27686_24_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2093_run0.bind (run row27686Orientation.signs 8 0x826182a086b996b89675617580739843))).map Grid.toRows)
private def box27686_24_gram2093_run32 : Option (Grid 12) := box27686_24_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2093_run32_eq : (box27686_24_gram2093_run0.bind (run row27686Orientation.signs 8 0x826182a086b996b89675617580739843)) = box27686_24_gram2093_run32 := by decide +kernel

private theorem box27686_24_gram2093_run : box27686_24_gram2092_left.bind (run row27686Orientation.signs 40 0x826182a086b996b89675617580739843954387a195718621762187a084a082a09740213043a761a58193a273a653765398439143904380436352a4515431403184a0327043a75273a073a37153717031) = box27686_24_gram2093_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826182a086b996b89675617580739843954387a195718621762187a084a082a09740213043a761a58193a273a653765398439143904380436352a4515431403184a0327043a75273a073a37153717031 box27686_24_gram2093_run0_eq (box27686_24_gram2093_run32_eq)

def box27686_24_gram2093 : Tree 12 := .close 40 0x826182a086b996b89675617580739843954387a195718621762187a084a082a09740213043a761a58193a273a653765398439143904380436352a4515431403184a0327043a75273a073a37153717031
private theorem box27686_24_gram2093_checked : box27686_24_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2092_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2093_run (by decide +kernel)

private def box27686_24_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2092_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b896756175975481938673a273a073975398439543914380436352a3515431762187a084a03270213043a761a5a3755273a0738073a65376536352a37163715371327170517531703187a0))).map Grid.toRows)
private def box27686_24_gram2094_run0 : Option (Grid 12) := box27686_24_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2094_run0_eq : (box27686_24_gram2092_right.bind (run row27686Orientation.signs 32 0x862182a0213086b996b896756175975481938673a273a073975398439543914380436352a3515431762187a084a03270213043a761a5a3755273a0738073a65376536352a37163715371327170517531703187a0)) = box27686_24_gram2094_run0 := by decide +kernel

private def box27686_24_gram2094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2094_run0.bind (run row27686Orientation.signs 10 0x862182a0213086b996b896756175975481938673))).map Grid.toRows)
private def box27686_24_gram2094_run32 : Option (Grid 12) := box27686_24_gram2094_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2094_run32_eq : (box27686_24_gram2094_run0.bind (run row27686Orientation.signs 10 0x862182a0213086b996b896756175975481938673)) = box27686_24_gram2094_run32 := by decide +kernel

private theorem box27686_24_gram2094_run : box27686_24_gram2092_right.bind (run row27686Orientation.signs 42 0x862182a0213086b996b896756175975481938673a273a073975398439543914380436352a3515431762187a084a03270213043a761a5a3755273a0738073a65376536352a37163715371327170517531703187a0) = box27686_24_gram2094_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862182a0213086b996b896756175975481938673a273a073975398439543914380436352a3515431762187a084a03270213043a761a5a3755273a0738073a65376536352a37163715371327170517531703187a0 box27686_24_gram2094_run0_eq (box27686_24_gram2094_run32_eq)

def box27686_24_gram2094 : Tree 12 := .close 42 0x862182a0213086b996b896756175975481938673a273a073975398439543914380436352a3515431762187a084a03270213043a761a5a3755273a0738073a65376536352a37163715371327170517531703187a0
private theorem box27686_24_gram2094_checked : box27686_24_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2092_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2094_run (by decide +kernel)

def box27686_24_gram2092 : Tree 12 := .split 47 0x804384a08043637284a0804384a0804384a0804384a0804384a08043a4515431403184a043a75273765380436372a451a3514351a0515431503184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051 3 7 (96102164705950) box27686_24_gram2093 box27686_24_gram2094
private theorem box27686_24_gram2092_checked : box27686_24_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2088_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2092_run box27686_24_gram2092_left_eq box27686_24_gram2092_right_eq box27686_24_gram2093_checked box27686_24_gram2094_checked

def box27686_24_gram2088 : Tree 12 := .split 6 0x807350733271973175317031 1 10 (128860601135484) box27686_24_gram2089 box27686_24_gram2092
private theorem box27686_24_gram2088_checked : box27686_24_gram2088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2087_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2088_run box27686_24_gram2088_left_eq box27686_24_gram2088_right_eq box27686_24_gram2089_checked box27686_24_gram2092_checked

private def box27686_24_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2087_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_24_gram2095_run0 : Option (Grid 12) := box27686_24_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2095_run0_eq : (box27686_24_gram2087_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_24_gram2095_run0 := by decide +kernel

private theorem box27686_24_gram2095_run : box27686_24_gram2087_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_24_gram2095_run0 :=
  box27686_24_gram2095_run0_eq

private def box27686_24_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2095_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2095_left : Option (Grid 12) := box27686_24_gram2095_leftRows.map Grid.ofRows
private theorem box27686_24_gram2095_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2095_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2095_left := by decide +kernel

private def box27686_24_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2095_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2095_right : Option (Grid 12) := box27686_24_gram2095_rightRows.map Grid.ofRows
private theorem box27686_24_gram2095_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2095_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2095_right := by decide +kernel

private def box27686_24_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2095_left.bind (run row27686Orientation.signs 8 0x403184a743a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2096_run0 : Option (Grid 12) := box27686_24_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2096_run0_eq : (box27686_24_gram2095_left.bind (run row27686Orientation.signs 8 0x403184a743a787a375a1a471a371a051)) = box27686_24_gram2096_run0 := by decide +kernel

private theorem box27686_24_gram2096_run : box27686_24_gram2095_left.bind (run row27686Orientation.signs 8 0x403184a743a787a375a1a471a371a051) = box27686_24_gram2096_run0 :=
  box27686_24_gram2096_run0_eq

private def box27686_24_gram2096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2096_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram2096_left : Option (Grid 12) := box27686_24_gram2096_leftRows.map Grid.ofRows
private theorem box27686_24_gram2096_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2096_run0 0 0 3 7 (96102164705950) false = box27686_24_gram2096_left := by decide +kernel

private def box27686_24_gram2096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2096_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram2096_right : Option (Grid 12) := box27686_24_gram2096_rightRows.map Grid.ofRows
private theorem box27686_24_gram2096_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2096_run0 0 0 3 7 (96102164705950) true = box27686_24_gram2096_right := by decide +kernel

private def box27686_24_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2096_left.bind (run row27686Orientation.signs 18 0x63727653b3989843637284a09840807384a0327043a732a787a3a0738073a37153717031))).map Grid.toRows)
private def box27686_24_gram2097_run0 : Option (Grid 12) := box27686_24_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2097_run0_eq : (box27686_24_gram2096_left.bind (run row27686Orientation.signs 18 0x63727653b3989843637284a09840807384a0327043a732a787a3a0738073a37153717031)) = box27686_24_gram2097_run0 := by decide +kernel

private theorem box27686_24_gram2097_run : box27686_24_gram2096_left.bind (run row27686Orientation.signs 18 0x63727653b3989843637284a09840807384a0327043a732a787a3a0738073a37153717031) = box27686_24_gram2097_run0 :=
  box27686_24_gram2097_run0_eq

private def box27686_24_gram2097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2097_run0 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram2097_left : Option (Grid 12) := box27686_24_gram2097_leftRows.map Grid.ofRows
private theorem box27686_24_gram2097_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2097_run0 0 0 1 7 (-54997172498633) false = box27686_24_gram2097_left := by decide +kernel

private def box27686_24_gram2097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2097_run0 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram2097_right : Option (Grid 12) := box27686_24_gram2097_rightRows.map Grid.ofRows
private theorem box27686_24_gram2097_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2097_run0 0 0 1 7 (-54997172498633) true = box27686_24_gram2097_right := by decide +kernel

private def box27686_24_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2097_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a384938193b18382732173a65398439143635287a1537184a03270a94043a732a7a6758193b0835273a07380739143a07275a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_24_gram2098_run0 : Option (Grid 12) := box27686_24_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2098_run0_eq : (box27686_24_gram2097_left.bind (run row27686Orientation.signs 32 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a384938193b18382732173a65398439143635287a1537184a03270a94043a732a7a6758193b0835273a07380739143a07275a1a471a37163715371437132717031)) = box27686_24_gram2098_run0 := by decide +kernel

private def box27686_24_gram2098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2098_run0.bind (run row27686Orientation.signs 18 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a3))).map Grid.toRows)
private def box27686_24_gram2098_run32 : Option (Grid 12) := box27686_24_gram2098_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2098_run32_eq : (box27686_24_gram2098_run0.bind (run row27686Orientation.signs 18 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a3)) = box27686_24_gram2098_run32 := by decide +kernel

private theorem box27686_24_gram2098_run : box27686_24_gram2097_left.bind (run row27686Orientation.signs 50 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a384938193b18382732173a65398439143635287a1537184a03270a94043a732a7a6758193b0835273a07380739143a07275a1a471a37163715371437132717031) = box27686_24_gram2098_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a384938193b18382732173a65398439143635287a1537184a03270a94043a732a7a6758193b0835273a07380739143a07275a1a471a37163715371437132717031 box27686_24_gram2098_run0_eq (box27686_24_gram2098_run32_eq)

def box27686_24_gram2098 : Tree 12 := .close 50 0x81b6b1766175b183b162b781b28187318621762182a0b74086b9b398b09861a5b18496a384938193b18382732173a65398439143635287a1537184a03270a94043a732a7a6758193b0835273a07380739143a07275a1a471a37163715371437132717031
private theorem box27686_24_gram2098_checked : box27686_24_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2097_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2098_run (by decide +kernel)

private def box27686_24_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2097_right.bind (run row27686Orientation.signs 32 0x98b696759783984387a1957197418621762184a061a58193827321738073a653914363525371327043a732a787a35273a073a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram2099_run0 : Option (Grid 12) := box27686_24_gram2099_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2099_run0_eq : (box27686_24_gram2097_right.bind (run row27686Orientation.signs 32 0x98b696759783984387a1957197418621762184a061a58193827321738073a653914363525371327043a732a787a35273a073a07275a1a471a371537143717031)) = box27686_24_gram2099_run0 := by decide +kernel

private theorem box27686_24_gram2099_run : box27686_24_gram2097_right.bind (run row27686Orientation.signs 32 0x98b696759783984387a1957197418621762184a061a58193827321738073a653914363525371327043a732a787a35273a073a07275a1a471a371537143717031) = box27686_24_gram2099_run0 :=
  box27686_24_gram2099_run0_eq

def box27686_24_gram2099 : Tree 12 := .close 32 0x98b696759783984387a1957197418621762184a061a58193827321738073a653914363525371327043a732a787a35273a073a07275a1a471a371537143717031
private theorem box27686_24_gram2099_checked : box27686_24_gram2099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2097_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2099_run (by decide +kernel)

def box27686_24_gram2097 : Tree 12 := .split 18 0x63727653b3989843637284a09840807384a0327043a732a787a3a0738073a37153717031 1 7 (-54997172498633) box27686_24_gram2098 box27686_24_gram2099
private theorem box27686_24_gram2097_checked : box27686_24_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2096_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2097_run box27686_24_gram2097_left_eq box27686_24_gram2097_right_eq box27686_24_gram2098_checked box27686_24_gram2099_checked

private def box27686_24_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2096_right.bind (run row27686Orientation.signs 17 0x637276536372b083b3989843849384a03270984043a732a787a3a0738073a3717031))).map Grid.toRows)
private def box27686_24_gram2100_run0 : Option (Grid 12) := box27686_24_gram2100_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2100_run0_eq : (box27686_24_gram2096_right.bind (run row27686Orientation.signs 17 0x637276536372b083b3989843849384a03270984043a732a787a3a0738073a3717031)) = box27686_24_gram2100_run0 := by decide +kernel

private theorem box27686_24_gram2100_run : box27686_24_gram2096_right.bind (run row27686Orientation.signs 17 0x637276536372b083b3989843849384a03270984043a732a787a3a0738073a3717031) = box27686_24_gram2100_run0 :=
  box27686_24_gram2100_run0_eq

private def box27686_24_gram2100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2100_run0 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram2100_left : Option (Grid 12) := box27686_24_gram2100_leftRows.map Grid.ofRows
private theorem box27686_24_gram2100_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2100_run0 0 0 1 7 (-54997172498633) false = box27686_24_gram2100_left := by decide +kernel

private def box27686_24_gram2100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2100_run0 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram2100_right : Option (Grid 12) := box27686_24_gram2100_rightRows.map Grid.ofRows
private theorem box27686_24_gram2100_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2100_run0 0 0 1 7 (-54997172498633) true = box27686_24_gram2100_right := by decide +kernel

private def box27686_24_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2100_left.bind (run row27686Orientation.signs 32 0x81b6b17661758193b1839843b162b781b2818621762184a082a0b180b740213086b9b398b09861a596a3b193819382738073a65398439143635287a1537184a03270a94043a732a7a67581935273a07380739143904375a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_24_gram2101_run0 : Option (Grid 12) := box27686_24_gram2101_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2101_run0_eq : (box27686_24_gram2100_left.bind (run row27686Orientation.signs 32 0x81b6b17661758193b1839843b162b781b2818621762184a082a0b180b740213086b9b398b09861a596a3b193819382738073a65398439143635287a1537184a03270a94043a732a7a67581935273a07380739143904375a1a471a37163715371437132717031)) = box27686_24_gram2101_run0 := by decide +kernel

private def box27686_24_gram2101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2101_run0.bind (run row27686Orientation.signs 19 0x81b6b17661758193b1839843b162b781b2818621762184a082a0b180b740213086b9b398b098))).map Grid.toRows)
private def box27686_24_gram2101_run32 : Option (Grid 12) := box27686_24_gram2101_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2101_run32_eq : (box27686_24_gram2101_run0.bind (run row27686Orientation.signs 19 0x81b6b17661758193b1839843b162b781b2818621762184a082a0b180b740213086b9b398b098)) = box27686_24_gram2101_run32 := by decide +kernel

private theorem box27686_24_gram2101_run : box27686_24_gram2100_left.bind (run row27686Orientation.signs 51 0x81b6b17661758193b1839843b162b781b2818621762184a082a0b180b740213086b9b398b09861a596a3b193819382738073a65398439143635287a1537184a03270a94043a732a7a67581935273a07380739143904375a1a471a37163715371437132717031) = box27686_24_gram2101_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x81b6b17661758193b1839843b162b781b2818621762184a082a0b180b740213086b9b398b09861a596a3b193819382738073a65398439143635287a1537184a03270a94043a732a7a67581935273a07380739143904375a1a471a37163715371437132717031 box27686_24_gram2101_run0_eq (box27686_24_gram2101_run32_eq)

def box27686_24_gram2101 : Tree 12 := .close 51 0x81b6b17661758193b1839843b162b781b2818621762184a082a0b180b740213086b9b398b09861a596a3b193819382738073a65398439143635287a1537184a03270a94043a732a7a67581935273a07380739143904375a1a471a37163715371437132717031
private theorem box27686_24_gram2101_checked : box27686_24_gram2101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2100_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2101_run (by decide +kernel)

private def box27686_24_gram2102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2100_right.bind (run row27686Orientation.signs 31 0x98b696759843957197418621762184a082a0213061a58193a2738073a653914363525371327043a782a732a787a35273a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_24_gram2102_run0 : Option (Grid 12) := box27686_24_gram2102_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2102_run0_eq : (box27686_24_gram2100_right.bind (run row27686Orientation.signs 31 0x98b696759843957197418621762184a082a0213061a58193a2738073a653914363525371327043a782a732a787a35273a07275a1a471a371537143717031)) = box27686_24_gram2102_run0 := by decide +kernel

private theorem box27686_24_gram2102_run : box27686_24_gram2100_right.bind (run row27686Orientation.signs 31 0x98b696759843957197418621762184a082a0213061a58193a2738073a653914363525371327043a782a732a787a35273a07275a1a471a371537143717031) = box27686_24_gram2102_run0 :=
  box27686_24_gram2102_run0_eq

def box27686_24_gram2102 : Tree 12 := .close 31 0x98b696759843957197418621762184a082a0213061a58193a2738073a653914363525371327043a782a732a787a35273a07275a1a471a371537143717031
private theorem box27686_24_gram2102_checked : box27686_24_gram2102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2100_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2102_run (by decide +kernel)

def box27686_24_gram2100 : Tree 12 := .split 17 0x637276536372b083b3989843849384a03270984043a732a787a3a0738073a3717031 1 7 (-54997172498633) box27686_24_gram2101 box27686_24_gram2102
private theorem box27686_24_gram2100_checked : box27686_24_gram2100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2096_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2100_run box27686_24_gram2100_left_eq box27686_24_gram2100_right_eq box27686_24_gram2101_checked box27686_24_gram2102_checked

def box27686_24_gram2096 : Tree 12 := .split 8 0x403184a743a787a375a1a471a371a051 3 7 (96102164705950) box27686_24_gram2097 box27686_24_gram2100
private theorem box27686_24_gram2096_checked : box27686_24_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2095_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2096_run box27686_24_gram2096_left_eq box27686_24_gram2096_right_eq box27686_24_gram2097_checked box27686_24_gram2100_checked

private def box27686_24_gram2103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2095_right.bind (run row27686Orientation.signs 12 0x7653637276536372327054715371705132a775a1a471a371))).map Grid.toRows)
private def box27686_24_gram2103_run0 : Option (Grid 12) := box27686_24_gram2103_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2103_run0_eq : (box27686_24_gram2095_right.bind (run row27686Orientation.signs 12 0x7653637276536372327054715371705132a775a1a471a371)) = box27686_24_gram2103_run0 := by decide +kernel

private theorem box27686_24_gram2103_run : box27686_24_gram2095_right.bind (run row27686Orientation.signs 12 0x7653637276536372327054715371705132a775a1a471a371) = box27686_24_gram2103_run0 :=
  box27686_24_gram2103_run0_eq

private def box27686_24_gram2103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2103_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram2103_left : Option (Grid 12) := box27686_24_gram2103_leftRows.map Grid.ofRows
private theorem box27686_24_gram2103_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2103_run0 0 0 3 7 (96102164705950) false = box27686_24_gram2103_left := by decide +kernel

private def box27686_24_gram2103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2103_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram2103_right : Option (Grid 12) := box27686_24_gram2103_rightRows.map Grid.ofRows
private theorem box27686_24_gram2103_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2103_run0 0 0 3 7 (96102164705950) true = box27686_24_gram2103_right := by decide +kernel

private def box27686_24_gram2104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2103_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762186b9967561757621984061a5849381939731a62198a084a0a9402130a273827380739543914361529571a051503140313270213084a743a732a787a3527397539143a072a371437170313270))).map Grid.toRows)
private def box27686_24_gram2104_run0 : Option (Grid 12) := box27686_24_gram2104_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2104_run0_eq : (box27686_24_gram2103_left.bind (run row27686Orientation.signs 32 0x63b8b39898b6637596718621762186b9967561757621984061a5849381939731a62198a084a0a9402130a273827380739543914361529571a051503140313270213084a743a732a787a3527397539143a072a371437170313270)) = box27686_24_gram2104_run0 := by decide +kernel

private def box27686_24_gram2104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2104_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637596718621762186b9967561757621984061a5))).map Grid.toRows)
private def box27686_24_gram2104_run32 : Option (Grid 12) := box27686_24_gram2104_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2104_run32_eq : (box27686_24_gram2104_run0.bind (run row27686Orientation.signs 13 0x63b8b39898b6637596718621762186b9967561757621984061a5)) = box27686_24_gram2104_run32 := by decide +kernel

private theorem box27686_24_gram2104_run : box27686_24_gram2103_left.bind (run row27686Orientation.signs 45 0x63b8b39898b6637596718621762186b9967561757621984061a5849381939731a62198a084a0a9402130a273827380739543914361529571a051503140313270213084a743a732a787a3527397539143a072a371437170313270) = box27686_24_gram2104_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b8b39898b6637596718621762186b9967561757621984061a5849381939731a62198a084a0a9402130a273827380739543914361529571a051503140313270213084a743a732a787a3527397539143a072a371437170313270 box27686_24_gram2104_run0_eq (box27686_24_gram2104_run32_eq)

def box27686_24_gram2104 : Tree 12 := .close 45 0x63b8b39898b6637596718621762186b9967561757621984061a5849381939731a62198a084a0a9402130a273827380739543914361529571a051503140313270213084a743a732a787a3527397539143a072a371437170313270
private theorem box27686_24_gram2104_checked : box27686_24_gram2104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2103_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2104_run (by decide +kernel)

private def box27686_24_gram2105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2103_right.bind (run row27686Orientation.signs 32 0x96b898b696758621762186b99675617581939843762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031))).map Grid.toRows)
private def box27686_24_gram2105_run0 : Option (Grid 12) := box27686_24_gram2105_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2105_run0_eq : (box27686_24_gram2103_right.bind (run row27686Orientation.signs 32 0x96b898b696758621762186b99675617581939843762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031)) = box27686_24_gram2105_run0 := by decide +kernel

private def box27686_24_gram2105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2105_run0.bind (run row27686Orientation.signs 11 0x96b898b696758621762186b996756175819398437621))).map Grid.toRows)
private def box27686_24_gram2105_run32 : Option (Grid 12) := box27686_24_gram2105_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2105_run32_eq : (box27686_24_gram2105_run0.bind (run row27686Orientation.signs 11 0x96b898b696758621762186b996756175819398437621)) = box27686_24_gram2105_run32 := by decide +kernel

private theorem box27686_24_gram2105_run : box27686_24_gram2103_right.bind (run row27686Orientation.signs 43 0x96b898b696758621762186b99675617581939843762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031) = box27686_24_gram2105_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b696758621762186b99675617581939843762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031 box27686_24_gram2105_run0_eq (box27686_24_gram2105_run32_eq)

def box27686_24_gram2105 : Tree 12 := .close 43 0x96b898b696758621762186b99675617581939843762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031
private theorem box27686_24_gram2105_checked : box27686_24_gram2105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2103_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2105_run (by decide +kernel)

def box27686_24_gram2103 : Tree 12 := .split 12 0x7653637276536372327054715371705132a775a1a471a371 3 7 (96102164705950) box27686_24_gram2104 box27686_24_gram2105
private theorem box27686_24_gram2103_checked : box27686_24_gram2103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2095_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2103_run box27686_24_gram2103_left_eq box27686_24_gram2103_right_eq box27686_24_gram2104_checked box27686_24_gram2105_checked

def box27686_24_gram2095 : Tree 12 := .split 2 0x50737031 1 10 (128860601135484) box27686_24_gram2096 box27686_24_gram2103
private theorem box27686_24_gram2095_checked : box27686_24_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2087_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2095_run box27686_24_gram2095_left_eq box27686_24_gram2095_right_eq box27686_24_gram2096_checked box27686_24_gram2103_checked

def box27686_24_gram2087 : Tree 12 := .split 3 0x954154314371 1 7 (-60678974701468) box27686_24_gram2088 box27686_24_gram2095
theorem box27686_24_gram2087_checked : box27686_24_gram2087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2086_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2087_run box27686_24_gram2087_left_eq box27686_24_gram2087_right_eq box27686_24_gram2088_checked box27686_24_gram2095_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

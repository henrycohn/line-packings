module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2221_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_25_gram2222_run0 : Option (Grid 12) := box27686_25_gram2222_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2222_run0_eq : (box27686_25_gram2221_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram2222_run0 := by decide +kernel

private theorem box27686_25_gram2222_run : box27686_25_gram2221_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram2222_run0 :=
  box27686_25_gram2222_run0_eq

private def box27686_25_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2222_run0 0 0 3 7 (102330846047587) false).map Grid.toRows)
private def box27686_25_gram2222_left : Option (Grid 12) := box27686_25_gram2222_leftRows.map Grid.ofRows
private theorem box27686_25_gram2222_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2222_run0 0 0 3 7 (102330846047587) false = box27686_25_gram2222_left := by decide +kernel

private def box27686_25_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2222_run0 0 0 3 7 (102330846047587) true).map Grid.toRows)
private def box27686_25_gram2222_right : Option (Grid 12) := box27686_25_gram2222_rightRows.map Grid.ofRows
private theorem box27686_25_gram2222_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2222_run0 0 0 3 7 (102330846047587) true = box27686_25_gram2222_right := by decide +kernel

private def box27686_25_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2222_left.bind (run row27686Orientation.signs 3 0x954154314371))).map Grid.toRows)
private def box27686_25_gram2223_run0 : Option (Grid 12) := box27686_25_gram2223_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2223_run0_eq : (box27686_25_gram2222_left.bind (run row27686Orientation.signs 3 0x954154314371)) = box27686_25_gram2223_run0 := by decide +kernel

private theorem box27686_25_gram2223_run : box27686_25_gram2222_left.bind (run row27686Orientation.signs 3 0x954154314371) = box27686_25_gram2223_run0 :=
  box27686_25_gram2223_run0_eq

private def box27686_25_gram2223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2223_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram2223_left : Option (Grid 12) := box27686_25_gram2223_leftRows.map Grid.ofRows
private theorem box27686_25_gram2223_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2223_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram2223_left := by decide +kernel

private def box27686_25_gram2223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2223_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram2223_right : Option (Grid 12) := box27686_25_gram2223_rightRows.map Grid.ofRows
private theorem box27686_25_gram2223_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2223_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram2223_right := by decide +kernel

private def box27686_25_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2223_left.bind (run row27686Orientation.signs 11 0x403184a787a380735073a471a3714371327175317031))).map Grid.toRows)
private def box27686_25_gram2224_run0 : Option (Grid 12) := box27686_25_gram2224_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2224_run0_eq : (box27686_25_gram2223_left.bind (run row27686Orientation.signs 11 0x403184a787a380735073a471a3714371327175317031)) = box27686_25_gram2224_run0 := by decide +kernel

private theorem box27686_25_gram2224_run : box27686_25_gram2223_left.bind (run row27686Orientation.signs 11 0x403184a787a380735073a471a3714371327175317031) = box27686_25_gram2224_run0 :=
  box27686_25_gram2224_run0_eq

private def box27686_25_gram2224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2224_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2224_left : Option (Grid 12) := box27686_25_gram2224_leftRows.map Grid.ofRows
private theorem box27686_25_gram2224_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2224_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2224_left := by decide +kernel

private def box27686_25_gram2224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2224_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2224_right : Option (Grid 12) := box27686_25_gram2224_rightRows.map Grid.ofRows
private theorem box27686_25_gram2224_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2224_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2224_right := by decide +kernel

private def box27686_25_gram2225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2224_left.bind (run row27686Orientation.signs 10 0x3270705184a087a3a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2225_run0 : Option (Grid 12) := box27686_25_gram2225_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2225_run0_eq : (box27686_25_gram2224_left.bind (run row27686Orientation.signs 10 0x3270705184a087a3a07375a154a1a471a371a051)) = box27686_25_gram2225_run0 := by decide +kernel

private theorem box27686_25_gram2225_run : box27686_25_gram2224_left.bind (run row27686Orientation.signs 10 0x3270705184a087a3a07375a154a1a471a371a051) = box27686_25_gram2225_run0 :=
  box27686_25_gram2225_run0_eq

private def box27686_25_gram2225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2225_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram2225_left : Option (Grid 12) := box27686_25_gram2225_leftRows.map Grid.ofRows
private theorem box27686_25_gram2225_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2225_run0 0 0 3 7 (96427529165306) false = box27686_25_gram2225_left := by decide +kernel

private def box27686_25_gram2225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2225_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram2225_right : Option (Grid 12) := box27686_25_gram2225_rightRows.map Grid.ofRows
private theorem box27686_25_gram2225_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2225_run0 0 0 3 7 (96427529165306) true = box27686_25_gram2225_right := by decide +kernel

private def box27686_25_gram2226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2225_left.bind (run row27686Orientation.signs 32 0x826186b996b89675617586217621984061a5a62184a061a582738073765387a19571a62197402130849381939783a27391436372615240313270213043a787a35273a3715371703132709840))).map Grid.toRows)
private def box27686_25_gram2226_run0 : Option (Grid 12) := box27686_25_gram2226_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2226_run0_eq : (box27686_25_gram2225_left.bind (run row27686Orientation.signs 32 0x826186b996b89675617586217621984061a5a62184a061a582738073765387a19571a62197402130849381939783a27391436372615240313270213043a787a35273a3715371703132709840)) = box27686_25_gram2226_run0 := by decide +kernel

private def box27686_25_gram2226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2226_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967561758621))).map Grid.toRows)
private def box27686_25_gram2226_run32 : Option (Grid 12) := box27686_25_gram2226_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2226_run32_eq : (box27686_25_gram2226_run0.bind (run row27686Orientation.signs 6 0x826186b996b8967561758621)) = box27686_25_gram2226_run32 := by decide +kernel

private theorem box27686_25_gram2226_run : box27686_25_gram2225_left.bind (run row27686Orientation.signs 38 0x826186b996b89675617586217621984061a5a62184a061a582738073765387a19571a62197402130849381939783a27391436372615240313270213043a787a35273a3715371703132709840) = box27686_25_gram2226_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b89675617586217621984061a5a62184a061a582738073765387a19571a62197402130849381939783a27391436372615240313270213043a787a35273a3715371703132709840 box27686_25_gram2226_run0_eq (box27686_25_gram2226_run32_eq)

def box27686_25_gram2226 : Tree 12 := .close 38 0x826186b996b89675617586217621984061a5a62184a061a582738073765387a19571a62197402130849381939783a27391436372615240313270213043a787a35273a3715371703132709840
private theorem box27686_25_gram2226_checked : box27686_25_gram2226.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2225_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2226_run (by decide +kernel)

private def box27686_25_gram2227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2225_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175819380739843954391439571a2718621762187a084a082a09740213043a7819380739753765391436152a271a4515431403187a032709840213043a7a2735273a07380736372a3715371327175317031))).map Grid.toRows)
private def box27686_25_gram2227_run0 : Option (Grid 12) := box27686_25_gram2227_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2227_run0_eq : (box27686_25_gram2225_right.bind (run row27686Orientation.signs 32 0x862182a086b996b896756175819380739843954391439571a2718621762187a084a082a09740213043a7819380739753765391436152a271a4515431403187a032709840213043a7a2735273a07380736372a3715371327175317031)) = box27686_25_gram2227_run0 := by decide +kernel

private def box27686_25_gram2227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2227_run0.bind (run row27686Orientation.signs 14 0x862182a086b996b896756175819380739843954391439571a2718621))).map Grid.toRows)
private def box27686_25_gram2227_run32 : Option (Grid 12) := box27686_25_gram2227_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2227_run32_eq : (box27686_25_gram2227_run0.bind (run row27686Orientation.signs 14 0x862182a086b996b896756175819380739843954391439571a2718621)) = box27686_25_gram2227_run32 := by decide +kernel

private theorem box27686_25_gram2227_run : box27686_25_gram2225_right.bind (run row27686Orientation.signs 46 0x862182a086b996b896756175819380739843954391439571a2718621762187a084a082a09740213043a7819380739753765391436152a271a4515431403187a032709840213043a7a2735273a07380736372a3715371327175317031) = box27686_25_gram2227_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a086b996b896756175819380739843954391439571a2718621762187a084a082a09740213043a7819380739753765391436152a271a4515431403187a032709840213043a7a2735273a07380736372a3715371327175317031 box27686_25_gram2227_run0_eq (box27686_25_gram2227_run32_eq)

def box27686_25_gram2227 : Tree 12 := .close 46 0x862182a086b996b896756175819380739843954391439571a2718621762187a084a082a09740213043a7819380739753765391436152a271a4515431403187a032709840213043a7a2735273a07380736372a3715371327175317031
private theorem box27686_25_gram2227_checked : box27686_25_gram2227.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2225_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2227_run (by decide +kernel)

def box27686_25_gram2225 : Tree 12 := .split 10 0x3270705184a087a3a07375a154a1a471a371a051 3 7 (96427529165306) box27686_25_gram2226 box27686_25_gram2227
private theorem box27686_25_gram2225_checked : box27686_25_gram2225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2224_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2225_run box27686_25_gram2225_left_eq box27686_25_gram2225_right_eq box27686_25_gram2226_checked box27686_25_gram2227_checked

private def box27686_25_gram2228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2224_right.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a27352737653914380436372a3514351a05195415031403184a0327043a7804354715371a451435170515431403198a084a0a94043a7a07375a154a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2228_run0 : Option (Grid 12) := box27686_25_gram2228_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2228_run0_eq : (box27686_25_gram2224_right.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a27352737653914380436372a3514351a05195415031403184a0327043a7804354715371a451435170515431403198a084a0a94043a7a07375a154a1a471a371a051)) = box27686_25_gram2228_run0 := by decide +kernel

private def box27686_25_gram2228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2228_run0.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a273))).map Grid.toRows)
private def box27686_25_gram2228_run32 : Option (Grid 12) := box27686_25_gram2228_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2228_run32_eq : (box27686_25_gram2228_run0.bind (run row27686Orientation.signs 32 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a273)) = box27686_25_gram2228_run32 := by decide +kernel

private def box27686_25_gram2228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2228_run32.bind (run row27686Orientation.signs 6 0x96b898b69675984386217621))).map Grid.toRows)
private def box27686_25_gram2228_run64 : Option (Grid 12) := box27686_25_gram2228_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2228_run64_eq : (box27686_25_gram2228_run32.bind (run row27686Orientation.signs 6 0x96b898b69675984386217621)) = box27686_25_gram2228_run64 := by decide +kernel

private theorem box27686_25_gram2228_run : box27686_25_gram2224_right.bind (run row27686Orientation.signs 70 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a27352737653914380436372a3514351a05195415031403184a0327043a7804354715371a451435170515431403198a084a0a94043a7a07375a154a1a471a371a051) = box27686_25_gram2228_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a27352737653914380436372a3514351a05195415031403184a0327043a7804354715371a451435170515431403198a084a0a94043a7a07375a154a1a471a371a051 box27686_25_gram2228_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a273 box27686_25_gram2228_run32_eq (box27686_25_gram2228_run64_eq))

def box27686_25_gram2228 : Tree 12 := .close 70 0x96b898b6967598438621762184a082a086b99675617598438043762184a061a58043a62184a061a57653804395719741a62184a095439143804363726152a27184a0213043a784938193a27352737653914380436372a3514351a05195415031403184a0327043a7804354715371a451435170515431403198a084a0a94043a7a07375a154a1a471a371a051
private theorem box27686_25_gram2228_checked : box27686_25_gram2228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2224_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2228_run (by decide +kernel)

def box27686_25_gram2224 : Tree 12 := .split 11 0x403184a787a380735073a471a3714371327175317031 1 10 (129203739988456) box27686_25_gram2225 box27686_25_gram2228
private theorem box27686_25_gram2224_checked : box27686_25_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2223_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2224_run box27686_25_gram2224_left_eq box27686_25_gram2224_right_eq box27686_25_gram2225_checked box27686_25_gram2228_checked

private def box27686_25_gram2229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2223_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_25_gram2229_run0 : Option (Grid 12) := box27686_25_gram2229_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2229_run0_eq : (box27686_25_gram2223_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_25_gram2229_run0 := by decide +kernel

private theorem box27686_25_gram2229_run : box27686_25_gram2223_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_25_gram2229_run0 :=
  box27686_25_gram2229_run0_eq

private def box27686_25_gram2229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2229_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2229_left : Option (Grid 12) := box27686_25_gram2229_leftRows.map Grid.ofRows
private theorem box27686_25_gram2229_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2229_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2229_left := by decide +kernel

private def box27686_25_gram2229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2229_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2229_right : Option (Grid 12) := box27686_25_gram2229_rightRows.map Grid.ofRows
private theorem box27686_25_gram2229_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2229_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2229_right := by decide +kernel

private def box27686_25_gram2230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2229_left.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371))).map Grid.toRows)
private def box27686_25_gram2230_run0 : Option (Grid 12) := box27686_25_gram2230_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2230_run0_eq : (box27686_25_gram2229_left.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371)) = box27686_25_gram2230_run0 := by decide +kernel

private theorem box27686_25_gram2230_run : box27686_25_gram2229_left.bind (run row27686Orientation.signs 7 0x403184a743a787a375a1a471a371) = box27686_25_gram2230_run0 :=
  box27686_25_gram2230_run0_eq

private def box27686_25_gram2230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2230_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram2230_left : Option (Grid 12) := box27686_25_gram2230_leftRows.map Grid.ofRows
private theorem box27686_25_gram2230_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2230_run0 0 0 3 7 (96427529165306) false = box27686_25_gram2230_left := by decide +kernel

private def box27686_25_gram2230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2230_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram2230_right : Option (Grid 12) := box27686_25_gram2230_rightRows.map Grid.ofRows
private theorem box27686_25_gram2230_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2230_run0 0 0 3 7 (96427529165306) true = box27686_25_gram2230_right := by decide +kernel

private def box27686_25_gram2231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2230_left.bind (run row27686Orientation.signs 10 0x63727653637298408073327032a7a37153717031))).map Grid.toRows)
private def box27686_25_gram2231_run0 : Option (Grid 12) := box27686_25_gram2231_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2231_run0_eq : (box27686_25_gram2230_left.bind (run row27686Orientation.signs 10 0x63727653637298408073327032a7a37153717031)) = box27686_25_gram2231_run0 := by decide +kernel

private theorem box27686_25_gram2231_run : box27686_25_gram2230_left.bind (run row27686Orientation.signs 10 0x63727653637298408073327032a7a37153717031) = box27686_25_gram2231_run0 :=
  box27686_25_gram2231_run0_eq

private def box27686_25_gram2231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2231_run0 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram2231_left : Option (Grid 12) := box27686_25_gram2231_leftRows.map Grid.ofRows
private theorem box27686_25_gram2231_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2231_run0 0 0 1 7 (-55487416472573) false = box27686_25_gram2231_left := by decide +kernel

private def box27686_25_gram2231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2231_run0 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram2231_right : Option (Grid 12) := box27686_25_gram2231_rightRows.map Grid.ofRows
private theorem box27686_25_gram2231_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2231_run0 0 0 1 7 (-55487416472573) true = box27686_25_gram2231_right := by decide +kernel

private def box27686_25_gram2232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2231_left.bind (run row27686Orientation.signs 29 0x98b696759843957197418621762184a082a061a58193827321738073a65391436352327043a787a35273a073a07275a1a471a371537132717031))).map Grid.toRows)
private def box27686_25_gram2232_run0 : Option (Grid 12) := box27686_25_gram2232_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2232_run0_eq : (box27686_25_gram2231_left.bind (run row27686Orientation.signs 29 0x98b696759843957197418621762184a082a061a58193827321738073a65391436352327043a787a35273a073a07275a1a471a371537132717031)) = box27686_25_gram2232_run0 := by decide +kernel

private theorem box27686_25_gram2232_run : box27686_25_gram2231_left.bind (run row27686Orientation.signs 29 0x98b696759843957197418621762184a082a061a58193827321738073a65391436352327043a787a35273a073a07275a1a471a371537132717031) = box27686_25_gram2232_run0 :=
  box27686_25_gram2232_run0_eq

def box27686_25_gram2232 : Tree 12 := .close 29 0x98b696759843957197418621762184a082a061a58193827321738073a65391436352327043a787a35273a073a07275a1a471a371537132717031
private theorem box27686_25_gram2232_checked : box27686_25_gram2232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2231_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2232_run (by decide +kernel)

private def box27686_25_gram2233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2231_right.bind (run row27686Orientation.signs 32 0x409898b69675957197418621762184a082a061a58193827321738073a65398439143904363525371403184a0327043a732a787a384935273a073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram2233_run0 : Option (Grid 12) := box27686_25_gram2233_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2233_run0_eq : (box27686_25_gram2231_right.bind (run row27686Orientation.signs 32 0x409898b69675957197418621762184a082a061a58193827321738073a65398439143904363525371403184a0327043a732a787a384935273a073a07275a1a471a37143717031)) = box27686_25_gram2233_run0 := by decide +kernel

private def box27686_25_gram2233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2233_run0.bind (run row27686Orientation.signs 3 0x409898b69675))).map Grid.toRows)
private def box27686_25_gram2233_run32 : Option (Grid 12) := box27686_25_gram2233_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2233_run32_eq : (box27686_25_gram2233_run0.bind (run row27686Orientation.signs 3 0x409898b69675)) = box27686_25_gram2233_run32 := by decide +kernel

private theorem box27686_25_gram2233_run : box27686_25_gram2231_right.bind (run row27686Orientation.signs 35 0x409898b69675957197418621762184a082a061a58193827321738073a65398439143904363525371403184a0327043a732a787a384935273a073a07275a1a471a37143717031) = box27686_25_gram2233_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x409898b69675957197418621762184a082a061a58193827321738073a65398439143904363525371403184a0327043a732a787a384935273a073a07275a1a471a37143717031 box27686_25_gram2233_run0_eq (box27686_25_gram2233_run32_eq)

def box27686_25_gram2233 : Tree 12 := .close 35 0x409898b69675957197418621762184a082a061a58193827321738073a65398439143904363525371403184a0327043a732a787a384935273a073a07275a1a471a37143717031
private theorem box27686_25_gram2233_checked : box27686_25_gram2233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2231_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2233_run (by decide +kernel)

def box27686_25_gram2231 : Tree 12 := .split 10 0x63727653637298408073327032a7a37153717031 1 7 (-55487416472573) box27686_25_gram2232 box27686_25_gram2233
private theorem box27686_25_gram2231_checked : box27686_25_gram2231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2230_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2231_run box27686_25_gram2231_left_eq box27686_25_gram2231_right_eq box27686_25_gram2232_checked box27686_25_gram2233_checked

private def box27686_25_gram2234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2230_right.bind (run row27686Orientation.signs 16 0x637284a084938073765363723270984043a732a787a3a0738073a37153717031))).map Grid.toRows)
private def box27686_25_gram2234_run0 : Option (Grid 12) := box27686_25_gram2234_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2234_run0_eq : (box27686_25_gram2230_right.bind (run row27686Orientation.signs 16 0x637284a084938073765363723270984043a732a787a3a0738073a37153717031)) = box27686_25_gram2234_run0 := by decide +kernel

private theorem box27686_25_gram2234_run : box27686_25_gram2230_right.bind (run row27686Orientation.signs 16 0x637284a084938073765363723270984043a732a787a3a0738073a37153717031) = box27686_25_gram2234_run0 :=
  box27686_25_gram2234_run0_eq

private def box27686_25_gram2234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2234_run0 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram2234_left : Option (Grid 12) := box27686_25_gram2234_leftRows.map Grid.ofRows
private theorem box27686_25_gram2234_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2234_run0 0 0 1 7 (-55487416472573) false = box27686_25_gram2234_left := by decide +kernel

private def box27686_25_gram2234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2234_run0 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram2234_right : Option (Grid 12) := box27686_25_gram2234_rightRows.map Grid.ofRows
private theorem box27686_25_gram2234_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2234_run0 0 0 1 7 (-55487416472573) true = box27686_25_gram2234_right := by decide +kernel

private def box27686_25_gram2235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2234_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a1957197418621762184a082a0213061a5819382738073a65395439143635287a1957154715371327043a781935273a0739843914375a1a471a3715371437132717031))).map Grid.toRows)
private def box27686_25_gram2235_run0 : Option (Grid 12) := box27686_25_gram2235_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2235_run0_eq : (box27686_25_gram2234_left.bind (run row27686Orientation.signs 32 0x98b696759783984387a1957197418621762184a082a0213061a5819382738073a65395439143635287a1957154715371327043a781935273a0739843914375a1a471a3715371437132717031)) = box27686_25_gram2235_run0 := by decide +kernel

private def box27686_25_gram2235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2235_run0.bind (run row27686Orientation.signs 6 0x98b696759783984387a19571))).map Grid.toRows)
private def box27686_25_gram2235_run32 : Option (Grid 12) := box27686_25_gram2235_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2235_run32_eq : (box27686_25_gram2235_run0.bind (run row27686Orientation.signs 6 0x98b696759783984387a19571)) = box27686_25_gram2235_run32 := by decide +kernel

private theorem box27686_25_gram2235_run : box27686_25_gram2234_left.bind (run row27686Orientation.signs 38 0x98b696759783984387a1957197418621762184a082a0213061a5819382738073a65395439143635287a1957154715371327043a781935273a0739843914375a1a471a3715371437132717031) = box27686_25_gram2235_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x98b696759783984387a1957197418621762184a082a0213061a5819382738073a65395439143635287a1957154715371327043a781935273a0739843914375a1a471a3715371437132717031 box27686_25_gram2235_run0_eq (box27686_25_gram2235_run32_eq)

def box27686_25_gram2235 : Tree 12 := .close 38 0x98b696759783984387a1957197418621762184a082a0213061a5819382738073a65395439143635287a1957154715371327043a781935273a0739843914375a1a471a3715371437132717031
private theorem box27686_25_gram2235_checked : box27686_25_gram2235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2234_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2235_run (by decide +kernel)

private def box27686_25_gram2236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2234_right.bind (run row27686Orientation.signs 32 0x409898b696759843957197418621762184a082a0213061a5819382738073a653984391439043635252a153713270213043a732a787a35273a073a07275a1a471a3717031))).map Grid.toRows)
private def box27686_25_gram2236_run0 : Option (Grid 12) := box27686_25_gram2236_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2236_run0_eq : (box27686_25_gram2234_right.bind (run row27686Orientation.signs 32 0x409898b696759843957197418621762184a082a0213061a5819382738073a653984391439043635252a153713270213043a732a787a35273a073a07275a1a471a3717031)) = box27686_25_gram2236_run0 := by decide +kernel

private def box27686_25_gram2236_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2236_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_25_gram2236_run32 : Option (Grid 12) := box27686_25_gram2236_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2236_run32_eq : (box27686_25_gram2236_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_25_gram2236_run32 := by decide +kernel

private theorem box27686_25_gram2236_run : box27686_25_gram2234_right.bind (run row27686Orientation.signs 34 0x409898b696759843957197418621762184a082a0213061a5819382738073a653984391439043635252a153713270213043a732a787a35273a073a07275a1a471a3717031) = box27686_25_gram2236_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b696759843957197418621762184a082a0213061a5819382738073a653984391439043635252a153713270213043a732a787a35273a073a07275a1a471a3717031 box27686_25_gram2236_run0_eq (box27686_25_gram2236_run32_eq)

def box27686_25_gram2236 : Tree 12 := .close 34 0x409898b696759843957197418621762184a082a0213061a5819382738073a653984391439043635252a153713270213043a732a787a35273a073a07275a1a471a3717031
private theorem box27686_25_gram2236_checked : box27686_25_gram2236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2234_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2236_run (by decide +kernel)

def box27686_25_gram2234 : Tree 12 := .split 16 0x637284a084938073765363723270984043a732a787a3a0738073a37153717031 1 7 (-55487416472573) box27686_25_gram2235 box27686_25_gram2236
private theorem box27686_25_gram2234_checked : box27686_25_gram2234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2230_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2234_run box27686_25_gram2234_left_eq box27686_25_gram2234_right_eq box27686_25_gram2235_checked box27686_25_gram2236_checked

def box27686_25_gram2230 : Tree 12 := .split 7 0x403184a743a787a375a1a471a371 3 7 (96427529165306) box27686_25_gram2231 box27686_25_gram2234
private theorem box27686_25_gram2230_checked : box27686_25_gram2230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2229_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2230_run box27686_25_gram2230_left_eq box27686_25_gram2230_right_eq box27686_25_gram2231_checked box27686_25_gram2234_checked

private def box27686_25_gram2237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2229_right.bind (run row27686Orientation.signs 12 0x765363727653637232705371705132a775a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram2237_run0 : Option (Grid 12) := box27686_25_gram2237_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2237_run0_eq : (box27686_25_gram2229_right.bind (run row27686Orientation.signs 12 0x765363727653637232705371705132a775a154a1a471a371)) = box27686_25_gram2237_run0 := by decide +kernel

private theorem box27686_25_gram2237_run : box27686_25_gram2229_right.bind (run row27686Orientation.signs 12 0x765363727653637232705371705132a775a154a1a471a371) = box27686_25_gram2237_run0 :=
  box27686_25_gram2237_run0_eq

private def box27686_25_gram2237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2237_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram2237_left : Option (Grid 12) := box27686_25_gram2237_leftRows.map Grid.ofRows
private theorem box27686_25_gram2237_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2237_run0 0 0 3 7 (96427529165306) false = box27686_25_gram2237_left := by decide +kernel

private def box27686_25_gram2237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2237_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram2237_right : Option (Grid 12) := box27686_25_gram2237_rightRows.map Grid.ofRows
private theorem box27686_25_gram2237_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2237_run0 0 0 3 7 (96427529165306) true = box27686_25_gram2237_right := by decide +kernel

private def box27686_25_gram2238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2237_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b9967561757621984061a58493819395719731a62198a084a0a94097402130a2738273807376539543914361529571a0515431503140313270213084a743a732a787a3527397539143a371437170313270))).map Grid.toRows)
private def box27686_25_gram2238_run0 : Option (Grid 12) := box27686_25_gram2238_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2238_run0_eq : (box27686_25_gram2237_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762186b9967561757621984061a58493819395719731a62198a084a0a94097402130a2738273807376539543914361529571a0515431503140313270213084a743a732a787a3527397539143a371437170313270)) = box27686_25_gram2238_run0 := by decide +kernel

private def box27686_25_gram2238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2238_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6637596718621762186b9967561757621984061a5849381939571))).map Grid.toRows)
private def box27686_25_gram2238_run32 : Option (Grid 12) := box27686_25_gram2238_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2238_run32_eq : (box27686_25_gram2238_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b6637596718621762186b9967561757621984061a5849381939571)) = box27686_25_gram2238_run32 := by decide +kernel

private theorem box27686_25_gram2238_run : box27686_25_gram2237_left.bind (run row27686Orientation.signs 49 0x63b996b8b39898b6637596718621762186b9967561757621984061a58493819395719731a62198a084a0a94097402130a2738273807376539543914361529571a0515431503140313270213084a743a732a787a3527397539143a371437170313270) = box27686_25_gram2238_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b6637596718621762186b9967561757621984061a58493819395719731a62198a084a0a94097402130a2738273807376539543914361529571a0515431503140313270213084a743a732a787a3527397539143a371437170313270 box27686_25_gram2238_run0_eq (box27686_25_gram2238_run32_eq)

def box27686_25_gram2238 : Tree 12 := .close 49 0x63b996b8b39898b6637596718621762186b9967561757621984061a58493819395719731a62198a084a0a94097402130a2738273807376539543914361529571a0515431503140313270213084a743a732a787a3527397539143a371437170313270
private theorem box27686_25_gram2238_checked : box27686_25_gram2238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2237_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2238_run (by decide +kernel)

private def box27686_25_gram2239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2237_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586217621984086b996756175849381939571762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031))).map Grid.toRows)
private def box27686_25_gram2239_run0 : Option (Grid 12) := box27686_25_gram2239_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2239_run0_eq : (box27686_25_gram2237_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586217621984086b996756175849381939571762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031)) = box27686_25_gram2239_run0 := by decide +kernel

private def box27686_25_gram2239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2239_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967586217621984086b9967561758493819395717621))).map Grid.toRows)
private def box27686_25_gram2239_run32 : Option (Grid 12) := box27686_25_gram2239_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2239_run32_eq : (box27686_25_gram2239_run0.bind (run row27686Orientation.signs 14 0x86b996b898b6967586217621984086b9967561758493819395717621)) = box27686_25_gram2239_run32 := by decide +kernel

private theorem box27686_25_gram2239_run : box27686_25_gram2237_right.bind (run row27686Orientation.signs 46 0x86b996b898b6967586217621984086b996756175849381939571762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031) = box27686_25_gram2239_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b6967586217621984086b996756175849381939571762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031 box27686_25_gram2239_run0_eq (box27686_25_gram2239_run32_eq)

def box27686_25_gram2239 : Tree 12 := .close 46 0x86b996b898b6967586217621984086b996756175849381939571762198a084a0a940213061a5827380739753a653765395439143635252a19571a05140313270213084a743a732a787a35273a073975391436372a371537143717031
private theorem box27686_25_gram2239_checked : box27686_25_gram2239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2237_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2239_run (by decide +kernel)

def box27686_25_gram2237 : Tree 12 := .split 12 0x765363727653637232705371705132a775a154a1a471a371 3 7 (96427529165306) box27686_25_gram2238 box27686_25_gram2239
private theorem box27686_25_gram2237_checked : box27686_25_gram2237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2229_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2237_run box27686_25_gram2237_left_eq box27686_25_gram2237_right_eq box27686_25_gram2238_checked box27686_25_gram2239_checked

def box27686_25_gram2229 : Tree 12 := .split 2 0x50737031 1 10 (129203739988456) box27686_25_gram2230 box27686_25_gram2237
private theorem box27686_25_gram2229_checked : box27686_25_gram2229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2223_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2229_run box27686_25_gram2229_left_eq box27686_25_gram2229_right_eq box27686_25_gram2230_checked box27686_25_gram2237_checked

def box27686_25_gram2223 : Tree 12 := .split 3 0x954154314371 1 7 (-61157902896872) box27686_25_gram2224 box27686_25_gram2229
private theorem box27686_25_gram2223_checked : box27686_25_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2222_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2223_run box27686_25_gram2223_left_eq box27686_25_gram2223_right_eq box27686_25_gram2224_checked box27686_25_gram2229_checked

private def box27686_25_gram2240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2222_right.bind (run row27686Orientation.signs 5 0xa2735073a37153713271))).map Grid.toRows)
private def box27686_25_gram2240_run0 : Option (Grid 12) := box27686_25_gram2240_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2240_run0_eq : (box27686_25_gram2222_right.bind (run row27686Orientation.signs 5 0xa2735073a37153713271)) = box27686_25_gram2240_run0 := by decide +kernel

private theorem box27686_25_gram2240_run : box27686_25_gram2222_right.bind (run row27686Orientation.signs 5 0xa2735073a37153713271) = box27686_25_gram2240_run0 :=
  box27686_25_gram2240_run0_eq

private def box27686_25_gram2240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2240_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram2240_left : Option (Grid 12) := box27686_25_gram2240_leftRows.map Grid.ofRows
private theorem box27686_25_gram2240_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2240_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram2240_left := by decide +kernel

private def box27686_25_gram2240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2240_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram2240_right : Option (Grid 12) := box27686_25_gram2240_rightRows.map Grid.ofRows
private theorem box27686_25_gram2240_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2240_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram2240_right := by decide +kernel

private def box27686_25_gram2241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2240_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531))).map Grid.toRows)
private def box27686_25_gram2241_run0 : Option (Grid 12) := box27686_25_gram2241_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2241_run0_eq : (box27686_25_gram2240_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531)) = box27686_25_gram2241_run0 := by decide +kernel

private theorem box27686_25_gram2241_run : box27686_25_gram2240_left.bind (run row27686Orientation.signs 4 0x71a5753171a57531) = box27686_25_gram2241_run0 :=
  box27686_25_gram2241_run0_eq

def box27686_25_gram2241 : Tree 12 := .close 4 0x71a5753171a57531
private theorem box27686_25_gram2241_checked : box27686_25_gram2241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2240_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2241_run (by decide +kernel)

private def box27686_25_gram2242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2240_right.bind (run row27686Orientation.signs 10 0x32707051954154315031807375a1537143717031))).map Grid.toRows)
private def box27686_25_gram2242_run0 : Option (Grid 12) := box27686_25_gram2242_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2242_run0_eq : (box27686_25_gram2240_right.bind (run row27686Orientation.signs 10 0x32707051954154315031807375a1537143717031)) = box27686_25_gram2242_run0 := by decide +kernel

private theorem box27686_25_gram2242_run : box27686_25_gram2240_right.bind (run row27686Orientation.signs 10 0x32707051954154315031807375a1537143717031) = box27686_25_gram2242_run0 :=
  box27686_25_gram2242_run0_eq

private def box27686_25_gram2242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2242_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2242_left : Option (Grid 12) := box27686_25_gram2242_leftRows.map Grid.ofRows
private theorem box27686_25_gram2242_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2242_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2242_left := by decide +kernel

private def box27686_25_gram2242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2242_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2242_right : Option (Grid 12) := box27686_25_gram2242_rightRows.map Grid.ofRows
private theorem box27686_25_gram2242_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2242_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2242_right := by decide +kernel

private def box27686_25_gram2243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2242_left.bind (run row27686Orientation.signs 21 0x804384a0804384a08493a051503198a03270a9408073547153717051403143a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_25_gram2243_run0 : Option (Grid 12) := box27686_25_gram2243_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2243_run0_eq : (box27686_25_gram2242_left.bind (run row27686Orientation.signs 21 0x804384a0804384a08493a051503198a03270a9408073547153717051403143a787a375a1a471a371a051)) = box27686_25_gram2243_run0 := by decide +kernel

private theorem box27686_25_gram2243_run : box27686_25_gram2242_left.bind (run row27686Orientation.signs 21 0x804384a0804384a08493a051503198a03270a9408073547153717051403143a787a375a1a471a371a051) = box27686_25_gram2243_run0 :=
  box27686_25_gram2243_run0_eq

private def box27686_25_gram2243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2243_run0 0 0 3 7 (108234162929868) false).map Grid.toRows)
private def box27686_25_gram2243_left : Option (Grid 12) := box27686_25_gram2243_leftRows.map Grid.ofRows
private theorem box27686_25_gram2243_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2243_run0 0 0 3 7 (108234162929868) false = box27686_25_gram2243_left := by decide +kernel

private def box27686_25_gram2243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2243_run0 0 0 3 7 (108234162929868) true).map Grid.toRows)
private def box27686_25_gram2243_right : Option (Grid 12) := box27686_25_gram2243_rightRows.map Grid.ofRows
private theorem box27686_25_gram2243_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2243_run0 0 0 3 7 (108234162929868) true = box27686_25_gram2243_right := by decide +kernel

private def box27686_25_gram2244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2243_left.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b896756175984380438621762184a082a061a5804376a295719741a62184a0954391438043615252a1a271403184a03270213043a732a75273a0738043a37153714371703184a03270))).map Grid.toRows)
private def box27686_25_gram2244_run0 : Option (Grid 12) := box27686_25_gram2244_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2244_run0_eq : (box27686_25_gram2243_left.bind (run row27686Orientation.signs 32 0x81628132826182a086b996b896756175984380438621762184a082a061a5804376a295719741a62184a0954391438043615252a1a271403184a03270213043a732a75273a0738043a37153714371703184a03270)) = box27686_25_gram2244_run0 := by decide +kernel

private def box27686_25_gram2244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2244_run0.bind (run row27686Orientation.signs 10 0x81628132826182a086b996b89675617598438043))).map Grid.toRows)
private def box27686_25_gram2244_run32 : Option (Grid 12) := box27686_25_gram2244_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2244_run32_eq : (box27686_25_gram2244_run0.bind (run row27686Orientation.signs 10 0x81628132826182a086b996b89675617598438043)) = box27686_25_gram2244_run32 := by decide +kernel

private theorem box27686_25_gram2244_run : box27686_25_gram2243_left.bind (run row27686Orientation.signs 42 0x81628132826182a086b996b896756175984380438621762184a082a061a5804376a295719741a62184a0954391438043615252a1a271403184a03270213043a732a75273a0738043a37153714371703184a03270) = box27686_25_gram2244_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x81628132826182a086b996b896756175984380438621762184a082a061a5804376a295719741a62184a0954391438043615252a1a271403184a03270213043a732a75273a0738043a37153714371703184a03270 box27686_25_gram2244_run0_eq (box27686_25_gram2244_run32_eq)

def box27686_25_gram2244 : Tree 12 := .close 42 0x81628132826182a086b996b896756175984380438621762184a082a061a5804376a295719741a62184a0954391438043615252a1a271403184a03270213043a732a75273a0738043a37153714371703184a03270
private theorem box27686_25_gram2244_checked : box27686_25_gram2244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2243_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2244_run (by decide +kernel)

private def box27686_25_gram2245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2243_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a7914380436152a271a4515431403184a03270213043a732a75273a0739753765380436372a3715371437132717531703184a0))).map Grid.toRows)
private def box27686_25_gram2245_run0 : Option (Grid 12) := box27686_25_gram2245_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2245_run0_eq : (box27686_25_gram2243_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a7914380436152a271a4515431403184a03270213043a732a75273a0739753765380436372a3715371437132717531703184a0)) = box27686_25_gram2245_run0 := by decide +kernel

private def box27686_25_gram2245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2245_run0.bind (run row27686Orientation.signs 11 0x862182a086b996b89675617597539843954380439571))).map Grid.toRows)
private def box27686_25_gram2245_run32 : Option (Grid 12) := box27686_25_gram2245_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2245_run32_eq : (box27686_25_gram2245_run0.bind (run row27686Orientation.signs 11 0x862182a086b996b89675617597539843954380439571)) = box27686_25_gram2245_run32 := by decide +kernel

private theorem box27686_25_gram2245_run : box27686_25_gram2243_right.bind (run row27686Orientation.signs 43 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a7914380436152a271a4515431403184a03270213043a732a75273a0739753765380436372a3715371437132717531703184a0) = box27686_25_gram2245_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a7914380436152a271a4515431403184a03270213043a732a75273a0739753765380436372a3715371437132717531703184a0 box27686_25_gram2245_run0_eq (box27686_25_gram2245_run32_eq)

def box27686_25_gram2245 : Tree 12 := .close 43 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a7914380436152a271a4515431403184a03270213043a732a75273a0739753765380436372a3715371437132717531703184a0
private theorem box27686_25_gram2245_checked : box27686_25_gram2245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2243_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2245_run (by decide +kernel)

def box27686_25_gram2243 : Tree 12 := .split 21 0x804384a0804384a08493a051503198a03270a9408073547153717051403143a787a375a1a471a371a051 3 7 (108234162929868) box27686_25_gram2244 box27686_25_gram2245
private theorem box27686_25_gram2243_checked : box27686_25_gram2243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2242_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2243_run box27686_25_gram2243_left_eq box27686_25_gram2243_right_eq box27686_25_gram2244_checked box27686_25_gram2245_checked

private def box27686_25_gram2246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2242_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a28132826186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954061759571a27140317621213032a761a5a3514351a0515031a6213270914376a2615252a154715371a27152717051213032a775a1a471a371))).map Grid.toRows)
private def box27686_25_gram2246_run0 : Option (Grid 12) := box27686_25_gram2246_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2246_run0_eq : (box27686_25_gram2242_right.bind (run row27686Orientation.signs 32 0x1083807387a281a280a28132826186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954061759571a27140317621213032a761a5a3514351a0515031a6213270914376a2615252a154715371a27152717051213032a775a1a471a371)) = box27686_25_gram2246_run0 := by decide +kernel

private def box27686_25_gram2246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2246_run0.bind (run row27686Orientation.signs 24 0x1083807387a281a280a28132826186b996b898b661a5a67196718621762186b998b661a596759753a671826186217621))).map Grid.toRows)
private def box27686_25_gram2246_run32 : Option (Grid 12) := box27686_25_gram2246_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2246_run32_eq : (box27686_25_gram2246_run0.bind (run row27686Orientation.signs 24 0x1083807387a281a280a28132826186b996b898b661a5a67196718621762186b998b661a596759753a671826186217621)) = box27686_25_gram2246_run32 := by decide +kernel

private theorem box27686_25_gram2246_run : box27686_25_gram2242_right.bind (run row27686Orientation.signs 56 0x1083807387a281a280a28132826186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954061759571a27140317621213032a761a5a3514351a0515031a6213270914376a2615252a154715371a27152717051213032a775a1a471a371) = box27686_25_gram2246_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x1083807387a281a280a28132826186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954061759571a27140317621213032a761a5a3514351a0515031a6213270914376a2615252a154715371a27152717051213032a775a1a471a371 box27686_25_gram2246_run0_eq (box27686_25_gram2246_run32_eq)

def box27686_25_gram2246 : Tree 12 := .close 56 0x1083807387a281a280a28132826186b996b898b661a5a67196718621762186b998b661a596759753a67182618621762198a082a0a940954061759571a27140317621213032a761a5a3514351a0515031a6213270914376a2615252a154715371a27152717051213032a775a1a471a371
private theorem box27686_25_gram2246_checked : box27686_25_gram2246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2242_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2246_run (by decide +kernel)

def box27686_25_gram2242 : Tree 12 := .split 10 0x32707051954154315031807375a1537143717031 1 10 (129203739988456) box27686_25_gram2243 box27686_25_gram2246
private theorem box27686_25_gram2242_checked : box27686_25_gram2242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2240_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2242_run box27686_25_gram2242_left_eq box27686_25_gram2242_right_eq box27686_25_gram2243_checked box27686_25_gram2246_checked

def box27686_25_gram2240 : Tree 12 := .split 5 0xa2735073a37153713271 1 7 (-61157902896872) box27686_25_gram2241 box27686_25_gram2242
private theorem box27686_25_gram2240_checked : box27686_25_gram2240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2222_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2240_run box27686_25_gram2240_left_eq box27686_25_gram2240_right_eq box27686_25_gram2241_checked box27686_25_gram2242_checked

def box27686_25_gram2222 : Tree 12 := .split 1 0x75a1 3 7 (102330846047587) box27686_25_gram2223 box27686_25_gram2240
theorem box27686_25_gram2222_checked : box27686_25_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2221_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2222_run box27686_25_gram2222_left_eq box27686_25_gram2222_right_eq box27686_25_gram2223_checked box27686_25_gram2240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

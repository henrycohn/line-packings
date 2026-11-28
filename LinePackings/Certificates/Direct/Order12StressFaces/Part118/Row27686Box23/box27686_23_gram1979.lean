module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1978_left.bind (run row27686Orientation.signs 3 0x954154314371))).map Grid.toRows)
private def box27686_23_gram1979_run0 : Option (Grid 12) := box27686_23_gram1979_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1979_run0_eq : (box27686_23_gram1978_left.bind (run row27686Orientation.signs 3 0x954154314371)) = box27686_23_gram1979_run0 := by decide +kernel

private theorem box27686_23_gram1979_run : box27686_23_gram1978_left.bind (run row27686Orientation.signs 3 0x954154314371) = box27686_23_gram1979_run0 :=
  box27686_23_gram1979_run0_eq

private def box27686_23_gram1979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1979_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1979_left : Option (Grid 12) := box27686_23_gram1979_leftRows.map Grid.ofRows
private theorem box27686_23_gram1979_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1979_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1979_left := by decide +kernel

private def box27686_23_gram1979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1979_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1979_right : Option (Grid 12) := box27686_23_gram1979_rightRows.map Grid.ofRows
private theorem box27686_23_gram1979_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1979_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1979_right := by decide +kernel

private def box27686_23_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1979_left.bind (run row27686Orientation.signs 5 0x80735073327175317031))).map Grid.toRows)
private def box27686_23_gram1980_run0 : Option (Grid 12) := box27686_23_gram1980_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1980_run0_eq : (box27686_23_gram1979_left.bind (run row27686Orientation.signs 5 0x80735073327175317031)) = box27686_23_gram1980_run0 := by decide +kernel

private theorem box27686_23_gram1980_run : box27686_23_gram1979_left.bind (run row27686Orientation.signs 5 0x80735073327175317031) = box27686_23_gram1980_run0 :=
  box27686_23_gram1980_run0_eq

private def box27686_23_gram1980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1980_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1980_left : Option (Grid 12) := box27686_23_gram1980_leftRows.map Grid.ofRows
private theorem box27686_23_gram1980_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1980_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1980_left := by decide +kernel

private def box27686_23_gram1980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1980_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1980_right : Option (Grid 12) := box27686_23_gram1980_rightRows.map Grid.ofRows
private theorem box27686_23_gram1980_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1980_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1980_right := by decide +kernel

private def box27686_23_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1980_left.bind (run row27686Orientation.signs 14 0x7653637298a03270a94054717051403143a7a07375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1981_run0 : Option (Grid 12) := box27686_23_gram1981_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1981_run0_eq : (box27686_23_gram1980_left.bind (run row27686Orientation.signs 14 0x7653637298a03270a94054717051403143a7a07375a1a471a371a051)) = box27686_23_gram1981_run0 := by decide +kernel

private theorem box27686_23_gram1981_run : box27686_23_gram1980_left.bind (run row27686Orientation.signs 14 0x7653637298a03270a94054717051403143a7a07375a1a471a371a051) = box27686_23_gram1981_run0 :=
  box27686_23_gram1981_run0_eq

private def box27686_23_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1981_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1981_left : Option (Grid 12) := box27686_23_gram1981_leftRows.map Grid.ofRows
private theorem box27686_23_gram1981_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1981_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1981_left := by decide +kernel

private def box27686_23_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1981_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1981_right : Option (Grid 12) := box27686_23_gram1981_rightRows.map Grid.ofRows
private theorem box27686_23_gram1981_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1981_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1981_right := by decide +kernel

private def box27686_23_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1981_left.bind (run row27686Orientation.signs 32 0x98b696758621762196b861a5a621862161a57653a621984061a5a62184a0978382738073615287a19571874184a097402130849381939783a27352738073914387a1327043a787a381939143a371537143717031))).map Grid.toRows)
private def box27686_23_gram1982_run0 : Option (Grid 12) := box27686_23_gram1982_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1982_run0_eq : (box27686_23_gram1981_left.bind (run row27686Orientation.signs 32 0x98b696758621762196b861a5a621862161a57653a621984061a5a62184a0978382738073615287a19571874184a097402130849381939783a27352738073914387a1327043a787a381939143a371537143717031)) = box27686_23_gram1982_run0 := by decide +kernel

private def box27686_23_gram1982_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1982_run0.bind (run row27686Orientation.signs 10 0x98b696758621762196b861a5a621862161a57653))).map Grid.toRows)
private def box27686_23_gram1982_run32 : Option (Grid 12) := box27686_23_gram1982_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1982_run32_eq : (box27686_23_gram1982_run0.bind (run row27686Orientation.signs 10 0x98b696758621762196b861a5a621862161a57653)) = box27686_23_gram1982_run32 := by decide +kernel

private theorem box27686_23_gram1982_run : box27686_23_gram1981_left.bind (run row27686Orientation.signs 42 0x98b696758621762196b861a5a621862161a57653a621984061a5a62184a0978382738073615287a19571874184a097402130849381939783a27352738073914387a1327043a787a381939143a371537143717031) = box27686_23_gram1982_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x98b696758621762196b861a5a621862161a57653a621984061a5a62184a0978382738073615287a19571874184a097402130849381939783a27352738073914387a1327043a787a381939143a371537143717031 box27686_23_gram1982_run0_eq (box27686_23_gram1982_run32_eq)

def box27686_23_gram1982 : Tree 12 := .close 42 0x98b696758621762196b861a5a621862161a57653a621984061a5a62184a0978382738073615287a19571874184a097402130849381939783a27352738073914387a1327043a787a381939143a371537143717031
private theorem box27686_23_gram1982_checked : box27686_23_gram1982.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1981_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1982_run (by decide +kernel)

private def box27686_23_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1981_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617596a39783807398438621762187a084a082a0a940213061a5849381938073a6537653954391436352a27195413270213043a7a67587a3a2735273a0736372a37163715371327175317031))).map Grid.toRows)
private def box27686_23_gram1983_run0 : Option (Grid 12) := box27686_23_gram1983_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1983_run0_eq : (box27686_23_gram1981_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617596a39783807398438621762187a084a082a0a940213061a5849381938073a6537653954391436352a27195413270213043a7a67587a3a2735273a0736372a37163715371327175317031)) = box27686_23_gram1983_run0 := by decide +kernel

private def box27686_23_gram1983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1983_run0.bind (run row27686Orientation.signs 11 0x862182a086b996b89675617596a39783807398438621))).map Grid.toRows)
private def box27686_23_gram1983_run32 : Option (Grid 12) := box27686_23_gram1983_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1983_run32_eq : (box27686_23_gram1983_run0.bind (run row27686Orientation.signs 11 0x862182a086b996b89675617596a39783807398438621)) = box27686_23_gram1983_run32 := by decide +kernel

private theorem box27686_23_gram1983_run : box27686_23_gram1981_right.bind (run row27686Orientation.signs 43 0x862182a086b996b89675617596a39783807398438621762187a084a082a0a940213061a5849381938073a6537653954391436352a27195413270213043a7a67587a3a2735273a0736372a37163715371327175317031) = box27686_23_gram1983_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862182a086b996b89675617596a39783807398438621762187a084a082a0a940213061a5849381938073a6537653954391436352a27195413270213043a7a67587a3a2735273a0736372a37163715371327175317031 box27686_23_gram1983_run0_eq (box27686_23_gram1983_run32_eq)

def box27686_23_gram1983 : Tree 12 := .close 43 0x862182a086b996b89675617596a39783807398438621762187a084a082a0a940213061a5849381938073a6537653954391436352a27195413270213043a7a67587a3a2735273a0736372a37163715371327175317031
private theorem box27686_23_gram1983_checked : box27686_23_gram1983.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1981_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1983_run (by decide +kernel)

def box27686_23_gram1981 : Tree 12 := .split 14 0x7653637298a03270a94054717051403143a7a07375a1a471a371a051 3 7 (95777438773705) box27686_23_gram1982 box27686_23_gram1983
private theorem box27686_23_gram1981_checked : box27686_23_gram1981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1980_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1981_run box27686_23_gram1981_left_eq box27686_23_gram1981_right_eq box27686_23_gram1982_checked box27686_23_gram1983_checked

private def box27686_23_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1980_right.bind (run row27686Orientation.signs 32 0x804384a08043637284a0765380436372403184a0804384a043a7765380436372a4515431403184a0804384a0804343a75273a451a3514351a05154315031403184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1984_run0 : Option (Grid 12) := box27686_23_gram1984_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1984_run0_eq : (box27686_23_gram1980_right.bind (run row27686Orientation.signs 32 0x804384a08043637284a0765380436372403184a0804384a043a7765380436372a4515431403184a0804384a0804343a75273a451a3514351a05154315031403184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051)) = box27686_23_gram1984_run0 := by decide +kernel

private def box27686_23_gram1984_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1984_run0.bind (run row27686Orientation.signs 18 0x804384a08043637284a0765380436372403184a0804384a043a7765380436372a4515431))).map Grid.toRows)
private def box27686_23_gram1984_run32 : Option (Grid 12) := box27686_23_gram1984_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1984_run32_eq : (box27686_23_gram1984_run0.bind (run row27686Orientation.signs 18 0x804384a08043637284a0765380436372403184a0804384a043a7765380436372a4515431)) = box27686_23_gram1984_run32 := by decide +kernel

private theorem box27686_23_gram1984_run : box27686_23_gram1980_right.bind (run row27686Orientation.signs 50 0x804384a08043637284a0765380436372403184a0804384a043a7765380436372a4515431403184a0804384a0804343a75273a451a3514351a05154315031403184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051) = box27686_23_gram1984_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x804384a08043637284a0765380436372403184a0804384a043a7765380436372a4515431403184a0804384a0804343a75273a451a3514351a05154315031403184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051 box27686_23_gram1984_run0_eq (box27686_23_gram1984_run32_eq)

private def box27686_23_gram1984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1984_run32 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1984_left : Option (Grid 12) := box27686_23_gram1984_leftRows.map Grid.ofRows
private theorem box27686_23_gram1984_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1984_run32 0 0 3 7 (95777438773705) false = box27686_23_gram1984_left := by decide +kernel

private def box27686_23_gram1984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1984_run32 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1984_right : Option (Grid 12) := box27686_23_gram1984_rightRows.map Grid.ofRows
private theorem box27686_23_gram1984_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1984_run32 0 0 3 7 (95777438773705) true = box27686_23_gram1984_right := by decide +kernel

private def box27686_23_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1984_left.bind (run row27686Orientation.signs 32 0x826182a086b996b89675617580739843954387a1957197418621762187a084a082a0213061a58193a273a65376539843914380436352403184a0327043a75273a37153717031))).map Grid.toRows)
private def box27686_23_gram1985_run0 : Option (Grid 12) := box27686_23_gram1985_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1985_run0_eq : (box27686_23_gram1984_left.bind (run row27686Orientation.signs 32 0x826182a086b996b89675617580739843954387a1957197418621762187a084a082a0213061a58193a273a65376539843914380436352403184a0327043a75273a37153717031)) = box27686_23_gram1985_run0 := by decide +kernel

private def box27686_23_gram1985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1985_run0.bind (run row27686Orientation.signs 3 0x826182a086b9))).map Grid.toRows)
private def box27686_23_gram1985_run32 : Option (Grid 12) := box27686_23_gram1985_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1985_run32_eq : (box27686_23_gram1985_run0.bind (run row27686Orientation.signs 3 0x826182a086b9)) = box27686_23_gram1985_run32 := by decide +kernel

private theorem box27686_23_gram1985_run : box27686_23_gram1984_left.bind (run row27686Orientation.signs 35 0x826182a086b996b89675617580739843954387a1957197418621762187a084a082a0213061a58193a273a65376539843914380436352403184a0327043a75273a37153717031) = box27686_23_gram1985_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826182a086b996b89675617580739843954387a1957197418621762187a084a082a0213061a58193a273a65376539843914380436352403184a0327043a75273a37153717031 box27686_23_gram1985_run0_eq (box27686_23_gram1985_run32_eq)

def box27686_23_gram1985 : Tree 12 := .close 35 0x826182a086b996b89675617580739843954387a1957197418621762187a084a082a0213061a58193a273a65376539843914380436352403184a0327043a75273a37153717031
private theorem box27686_23_gram1985_checked : box27686_23_gram1985.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1984_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1985_run (by decide +kernel)

private def box27686_23_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1984_right.bind (run row27686Orientation.signs 32 0x826182a0213086b996b832a796756175975481938673a273a0739753984395439143804363529571a3515431762187a084a03270213043a761a5a3755273a07380739753a6537653914363525471a371637153713271a451705175315431703187a0))).map Grid.toRows)
private def box27686_23_gram1986_run0 : Option (Grid 12) := box27686_23_gram1986_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1986_run0_eq : (box27686_23_gram1984_right.bind (run row27686Orientation.signs 32 0x826182a0213086b996b832a796756175975481938673a273a0739753984395439143804363529571a3515431762187a084a03270213043a761a5a3755273a07380739753a6537653914363525471a371637153713271a451705175315431703187a0)) = box27686_23_gram1986_run0 := by decide +kernel

private def box27686_23_gram1986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1986_run0.bind (run row27686Orientation.signs 17 0x826182a0213086b996b832a796756175975481938673a273a0739753984395439143))).map Grid.toRows)
private def box27686_23_gram1986_run32 : Option (Grid 12) := box27686_23_gram1986_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1986_run32_eq : (box27686_23_gram1986_run0.bind (run row27686Orientation.signs 17 0x826182a0213086b996b832a796756175975481938673a273a0739753984395439143)) = box27686_23_gram1986_run32 := by decide +kernel

private theorem box27686_23_gram1986_run : box27686_23_gram1984_right.bind (run row27686Orientation.signs 49 0x826182a0213086b996b832a796756175975481938673a273a0739753984395439143804363529571a3515431762187a084a03270213043a761a5a3755273a07380739753a6537653914363525471a371637153713271a451705175315431703187a0) = box27686_23_gram1986_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826182a0213086b996b832a796756175975481938673a273a0739753984395439143804363529571a3515431762187a084a03270213043a761a5a3755273a07380739753a6537653914363525471a371637153713271a451705175315431703187a0 box27686_23_gram1986_run0_eq (box27686_23_gram1986_run32_eq)

def box27686_23_gram1986 : Tree 12 := .close 49 0x826182a0213086b996b832a796756175975481938673a273a0739753984395439143804363529571a3515431762187a084a03270213043a761a5a3755273a07380739753a6537653914363525471a371637153713271a451705175315431703187a0
private theorem box27686_23_gram1986_checked : box27686_23_gram1986.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1984_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1986_run (by decide +kernel)

def box27686_23_gram1984 : Tree 12 := .split 50 0x804384a08043637284a0765380436372403184a0804384a043a7765380436372a4515431403184a0804384a0804343a75273a451a3514351a05154315031403184a0327043a7849354715371a45170515431403198a0a94043a7a07375a1a471a371a051 3 7 (95777438773705) box27686_23_gram1985 box27686_23_gram1986
private theorem box27686_23_gram1984_checked : box27686_23_gram1984.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1980_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1984_run box27686_23_gram1984_left_eq box27686_23_gram1984_right_eq box27686_23_gram1985_checked box27686_23_gram1986_checked

def box27686_23_gram1980 : Tree 12 := .split 5 0x80735073327175317031 1 10 (128517674419536) box27686_23_gram1981 box27686_23_gram1984
private theorem box27686_23_gram1980_checked : box27686_23_gram1980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1979_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1980_run box27686_23_gram1980_left_eq box27686_23_gram1980_right_eq box27686_23_gram1981_checked box27686_23_gram1984_checked

private def box27686_23_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1979_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_23_gram1987_run0 : Option (Grid 12) := box27686_23_gram1987_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1987_run0_eq : (box27686_23_gram1979_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_23_gram1987_run0 := by decide +kernel

private theorem box27686_23_gram1987_run : box27686_23_gram1979_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_23_gram1987_run0 :=
  box27686_23_gram1987_run0_eq

private def box27686_23_gram1987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1987_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1987_left : Option (Grid 12) := box27686_23_gram1987_leftRows.map Grid.ofRows
private theorem box27686_23_gram1987_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1987_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1987_left := by decide +kernel

private def box27686_23_gram1987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1987_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1987_right : Option (Grid 12) := box27686_23_gram1987_rightRows.map Grid.ofRows
private theorem box27686_23_gram1987_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1987_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1987_right := by decide +kernel

private def box27686_23_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1987_left.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a787a380a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1988_run0 : Option (Grid 12) := box27686_23_gram1988_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1988_run0_eq : (box27686_23_gram1987_left.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a787a380a3a07375a1a471a371a051)) = box27686_23_gram1988_run0 := by decide +kernel

private theorem box27686_23_gram1988_run : box27686_23_gram1987_left.bind (run row27686Orientation.signs 13 0x98a0a940a9838073984084a787a380a3a07375a1a471a371a051) = box27686_23_gram1988_run0 :=
  box27686_23_gram1988_run0_eq

private def box27686_23_gram1988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1988_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1988_left : Option (Grid 12) := box27686_23_gram1988_leftRows.map Grid.ofRows
private theorem box27686_23_gram1988_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1988_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1988_left := by decide +kernel

private def box27686_23_gram1988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1988_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1988_right : Option (Grid 12) := box27686_23_gram1988_rightRows.map Grid.ofRows
private theorem box27686_23_gram1988_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1988_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1988_right := by decide +kernel

private def box27686_23_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1988_left.bind (run row27686Orientation.signs 27 0x6372b18376536372b398b0839840b39884a09840807387a184a0a94084938193807391434031327043a732a787a3a073a072a3717031))).map Grid.toRows)
private def box27686_23_gram1989_run0 : Option (Grid 12) := box27686_23_gram1989_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1989_run0_eq : (box27686_23_gram1988_left.bind (run row27686Orientation.signs 27 0x6372b18376536372b398b0839840b39884a09840807387a184a0a94084938193807391434031327043a732a787a3a073a072a3717031)) = box27686_23_gram1989_run0 := by decide +kernel

private theorem box27686_23_gram1989_run : box27686_23_gram1988_left.bind (run row27686Orientation.signs 27 0x6372b18376536372b398b0839840b39884a09840807387a184a0a94084938193807391434031327043a732a787a3a073a072a3717031) = box27686_23_gram1989_run0 :=
  box27686_23_gram1989_run0_eq

private def box27686_23_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1989_run0 0 0 1 7 (-54507337646095) false).map Grid.toRows)
private def box27686_23_gram1989_left : Option (Grid 12) := box27686_23_gram1989_leftRows.map Grid.ofRows
private theorem box27686_23_gram1989_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1989_run0 0 0 1 7 (-54507337646095) false = box27686_23_gram1989_left := by decide +kernel

private def box27686_23_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1989_run0 0 0 1 7 (-54507337646095) true).map Grid.toRows)
private def box27686_23_gram1989_right : Option (Grid 12) := box27686_23_gram1989_rightRows.map Grid.ofRows
private theorem box27686_23_gram1989_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1989_run0 0 0 1 7 (-54507337646095) true = box27686_23_gram1989_right := by decide +kernel

private def box27686_23_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1989_left.bind (run row27686Orientation.signs 32 0xb1766175b753b562b162b781b2817621b398b19882a7b19761a59783b183827352732173a65398439143635287a1b7819731873184a03270b740b09843a7b18487a3849381935273a07380737653984391439043a07287a175a1a4718471a3715371437132717031))).map Grid.toRows)
private def box27686_23_gram1990_run0 : Option (Grid 12) := box27686_23_gram1990_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1990_run0_eq : (box27686_23_gram1989_left.bind (run row27686Orientation.signs 32 0xb1766175b753b562b162b781b2817621b398b19882a7b19761a59783b183827352732173a65398439143635287a1b7819731873184a03270b740b09843a7b18487a3849381935273a07380737653984391439043a07287a175a1a4718471a3715371437132717031)) = box27686_23_gram1990_run0 := by decide +kernel

private def box27686_23_gram1990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1990_run0.bind (run row27686Orientation.signs 20 0xb1766175b753b562b162b781b2817621b398b19882a7b19761a59783b183827352732173a6539843))).map Grid.toRows)
private def box27686_23_gram1990_run32 : Option (Grid 12) := box27686_23_gram1990_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1990_run32_eq : (box27686_23_gram1990_run0.bind (run row27686Orientation.signs 20 0xb1766175b753b562b162b781b2817621b398b19882a7b19761a59783b183827352732173a6539843)) = box27686_23_gram1990_run32 := by decide +kernel

private theorem box27686_23_gram1990_run : box27686_23_gram1989_left.bind (run row27686Orientation.signs 52 0xb1766175b753b562b162b781b2817621b398b19882a7b19761a59783b183827352732173a65398439143635287a1b7819731873184a03270b740b09843a7b18487a3849381935273a07380737653984391439043a07287a175a1a4718471a3715371437132717031) = box27686_23_gram1990_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb1766175b753b562b162b781b2817621b398b19882a7b19761a59783b183827352732173a65398439143635287a1b7819731873184a03270b740b09843a7b18487a3849381935273a07380737653984391439043a07287a175a1a4718471a3715371437132717031 box27686_23_gram1990_run0_eq (box27686_23_gram1990_run32_eq)

def box27686_23_gram1990 : Tree 12 := .close 52 0xb1766175b753b562b162b781b2817621b398b19882a7b19761a59783b183827352732173a65398439143635287a1b7819731873184a03270b740b09843a7b18487a3849381935273a07380737653984391439043a07287a175a1a4718471a3715371437132717031
private theorem box27686_23_gram1990_checked : box27686_23_gram1990.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1989_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1990_run (by decide +kernel)

private def box27686_23_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1989_right.bind (run row27686Orientation.signs 32 0x21b66175b162b2817621b198b19761a59783b1832173a65398439143635287a1b7815371973184a082a03270b740b398b09843a732a7b18498a387a384938193a2735273a0738073765391439043a07275a1a471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1991_run0 : Option (Grid 12) := box27686_23_gram1991_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1991_run0_eq : (box27686_23_gram1989_right.bind (run row27686Orientation.signs 32 0x21b66175b162b2817621b198b19761a59783b1832173a65398439143635287a1b7815371973184a082a03270b740b398b09843a732a7b18498a387a384938193a2735273a0738073765391439043a07275a1a471a371537143717031)) = box27686_23_gram1991_run0 := by decide +kernel

private def box27686_23_gram1991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1991_run0.bind (run row27686Orientation.signs 14 0x21b66175b162b2817621b198b19761a59783b1832173a65398439143))).map Grid.toRows)
private def box27686_23_gram1991_run32 : Option (Grid 12) := box27686_23_gram1991_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1991_run32_eq : (box27686_23_gram1991_run0.bind (run row27686Orientation.signs 14 0x21b66175b162b2817621b198b19761a59783b1832173a65398439143)) = box27686_23_gram1991_run32 := by decide +kernel

private theorem box27686_23_gram1991_run : box27686_23_gram1989_right.bind (run row27686Orientation.signs 46 0x21b66175b162b2817621b198b19761a59783b1832173a65398439143635287a1b7815371973184a082a03270b740b398b09843a732a7b18498a387a384938193a2735273a0738073765391439043a07275a1a471a371537143717031) = box27686_23_gram1991_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x21b66175b162b2817621b198b19761a59783b1832173a65398439143635287a1b7815371973184a082a03270b740b398b09843a732a7b18498a387a384938193a2735273a0738073765391439043a07275a1a471a371537143717031 box27686_23_gram1991_run0_eq (box27686_23_gram1991_run32_eq)

def box27686_23_gram1991 : Tree 12 := .close 46 0x21b66175b162b2817621b198b19761a59783b1832173a65398439143635287a1b7815371973184a082a03270b740b398b09843a732a7b18498a387a384938193a2735273a0738073765391439043a07275a1a471a371537143717031
private theorem box27686_23_gram1991_checked : box27686_23_gram1991.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1989_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1991_run (by decide +kernel)

def box27686_23_gram1989 : Tree 12 := .split 27 0x6372b18376536372b398b0839840b39884a09840807387a184a0a94084938193807391434031327043a732a787a3a073a072a3717031 1 7 (-54507337646095) box27686_23_gram1990 box27686_23_gram1991
private theorem box27686_23_gram1989_checked : box27686_23_gram1989.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1988_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1989_run box27686_23_gram1989_left_eq box27686_23_gram1989_right_eq box27686_23_gram1990_checked box27686_23_gram1991_checked

private def box27686_23_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1988_right.bind (run row27686Orientation.signs 14 0x637284a080737653637284934031327043a732a787a3a073a3717031))).map Grid.toRows)
private def box27686_23_gram1992_run0 : Option (Grid 12) := box27686_23_gram1992_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1992_run0_eq : (box27686_23_gram1988_right.bind (run row27686Orientation.signs 14 0x637284a080737653637284934031327043a732a787a3a073a3717031)) = box27686_23_gram1992_run0 := by decide +kernel

private theorem box27686_23_gram1992_run : box27686_23_gram1988_right.bind (run row27686Orientation.signs 14 0x637284a080737653637284934031327043a732a787a3a073a3717031) = box27686_23_gram1992_run0 :=
  box27686_23_gram1992_run0_eq

private def box27686_23_gram1992_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1992_run0 0 0 1 7 (-54507337646095) false).map Grid.toRows)
private def box27686_23_gram1992_left : Option (Grid 12) := box27686_23_gram1992_leftRows.map Grid.ofRows
private theorem box27686_23_gram1992_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1992_run0 0 0 1 7 (-54507337646095) false = box27686_23_gram1992_left := by decide +kernel

private def box27686_23_gram1992_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1992_run0 0 0 1 7 (-54507337646095) true).map Grid.toRows)
private def box27686_23_gram1992_right : Option (Grid 12) := box27686_23_gram1992_rightRows.map Grid.ofRows
private theorem box27686_23_gram1992_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1992_run0 0 0 1 7 (-54507337646095) true = box27686_23_gram1992_right := by decide +kernel

private def box27686_23_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1992_left.bind (run row27686Orientation.signs 32 0x81b6b17661758193b1839843b162b781b28187318621762184a02130b39861a5b793b19381939783b1838273a6537653984391438043635287a184a082a03270b39843a732a781935273a0739843914375a1a471a3715371437132717031))).map Grid.toRows)
private def box27686_23_gram1993_run0 : Option (Grid 12) := box27686_23_gram1993_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1993_run0_eq : (box27686_23_gram1992_left.bind (run row27686Orientation.signs 32 0x81b6b17661758193b1839843b162b781b28187318621762184a02130b39861a5b793b19381939783b1838273a6537653984391438043635287a184a082a03270b39843a732a781935273a0739843914375a1a471a3715371437132717031)) = box27686_23_gram1993_run0 := by decide +kernel

private def box27686_23_gram1993_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1993_run0.bind (run row27686Orientation.signs 15 0x81b6b17661758193b1839843b162b781b28187318621762184a02130b398))).map Grid.toRows)
private def box27686_23_gram1993_run32 : Option (Grid 12) := box27686_23_gram1993_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1993_run32_eq : (box27686_23_gram1993_run0.bind (run row27686Orientation.signs 15 0x81b6b17661758193b1839843b162b781b28187318621762184a02130b398)) = box27686_23_gram1993_run32 := by decide +kernel

private theorem box27686_23_gram1993_run : box27686_23_gram1992_left.bind (run row27686Orientation.signs 47 0x81b6b17661758193b1839843b162b781b28187318621762184a02130b39861a5b793b19381939783b1838273a6537653984391438043635287a184a082a03270b39843a732a781935273a0739843914375a1a471a3715371437132717031) = box27686_23_gram1993_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x81b6b17661758193b1839843b162b781b28187318621762184a02130b39861a5b793b19381939783b1838273a6537653984391438043635287a184a082a03270b39843a732a781935273a0739843914375a1a471a3715371437132717031 box27686_23_gram1993_run0_eq (box27686_23_gram1993_run32_eq)

def box27686_23_gram1993 : Tree 12 := .close 47 0x81b6b17661758193b1839843b162b781b28187318621762184a02130b39861a5b793b19381939783b1838273a6537653984391438043635287a184a082a03270b39843a732a781935273a0739843914375a1a471a3715371437132717031
private theorem box27686_23_gram1993_checked : box27686_23_gram1993.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1992_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1993_run (by decide +kernel)

private def box27686_23_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1992_right.bind (run row27686Orientation.signs 27 0x98b696759843957197418621762184a0213061a5819382738073a65391436352327043a732a787a35273a07275a1a371537143717031))).map Grid.toRows)
private def box27686_23_gram1994_run0 : Option (Grid 12) := box27686_23_gram1994_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1994_run0_eq : (box27686_23_gram1992_right.bind (run row27686Orientation.signs 27 0x98b696759843957197418621762184a0213061a5819382738073a65391436352327043a732a787a35273a07275a1a371537143717031)) = box27686_23_gram1994_run0 := by decide +kernel

private theorem box27686_23_gram1994_run : box27686_23_gram1992_right.bind (run row27686Orientation.signs 27 0x98b696759843957197418621762184a0213061a5819382738073a65391436352327043a732a787a35273a07275a1a371537143717031) = box27686_23_gram1994_run0 :=
  box27686_23_gram1994_run0_eq

def box27686_23_gram1994 : Tree 12 := .close 27 0x98b696759843957197418621762184a0213061a5819382738073a65391436352327043a732a787a35273a07275a1a371537143717031
private theorem box27686_23_gram1994_checked : box27686_23_gram1994.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1992_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1994_run (by decide +kernel)

def box27686_23_gram1992 : Tree 12 := .split 14 0x637284a080737653637284934031327043a732a787a3a073a3717031 1 7 (-54507337646095) box27686_23_gram1993 box27686_23_gram1994
private theorem box27686_23_gram1992_checked : box27686_23_gram1992.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1988_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1992_run box27686_23_gram1992_left_eq box27686_23_gram1992_right_eq box27686_23_gram1993_checked box27686_23_gram1994_checked

def box27686_23_gram1988 : Tree 12 := .split 13 0x98a0a940a9838073984084a787a380a3a07375a1a471a371a051 3 7 (95777438773705) box27686_23_gram1989 box27686_23_gram1992
private theorem box27686_23_gram1988_checked : box27686_23_gram1988.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1987_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1988_run box27686_23_gram1988_left_eq box27686_23_gram1988_right_eq box27686_23_gram1989_checked box27686_23_gram1992_checked

private def box27686_23_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1987_right.bind (run row27686Orientation.signs 16 0x76536372765363723270547153717051403143a732a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1995_run0 : Option (Grid 12) := box27686_23_gram1995_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1995_run0_eq : (box27686_23_gram1987_right.bind (run row27686Orientation.signs 16 0x76536372765363723270547153717051403143a732a787a375a1a471a371a051)) = box27686_23_gram1995_run0 := by decide +kernel

private theorem box27686_23_gram1995_run : box27686_23_gram1987_right.bind (run row27686Orientation.signs 16 0x76536372765363723270547153717051403143a732a787a375a1a471a371a051) = box27686_23_gram1995_run0 :=
  box27686_23_gram1995_run0_eq

private def box27686_23_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1995_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram1995_left : Option (Grid 12) := box27686_23_gram1995_leftRows.map Grid.ofRows
private theorem box27686_23_gram1995_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1995_run0 0 0 3 7 (95777438773705) false = box27686_23_gram1995_left := by decide +kernel

private def box27686_23_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1995_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram1995_right : Option (Grid 12) := box27686_23_gram1995_rightRows.map Grid.ofRows
private theorem box27686_23_gram1995_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1995_run0 0 0 3 7 (95777438773705) true = box27686_23_gram1995_right := by decide +kernel

private def box27686_23_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1995_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967561758621762161a58193984395719731a62198a084a021308493a27382738073954391436152957197313270a9409740213043a732a787a35273a0739143a072a371537170313270))).map Grid.toRows)
private def box27686_23_gram1996_run0 : Option (Grid 12) := box27686_23_gram1996_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1996_run0_eq : (box27686_23_gram1995_left.bind (run row27686Orientation.signs 32 0x98b696758621762186b996b8967561758621762161a58193984395719731a62198a084a021308493a27382738073954391436152957197313270a9409740213043a732a787a35273a0739143a072a371537170313270)) = box27686_23_gram1996_run0 := by decide +kernel

private def box27686_23_gram1996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1996_run0.bind (run row27686Orientation.signs 11 0x98b696758621762186b996b8967561758621762161a5))).map Grid.toRows)
private def box27686_23_gram1996_run32 : Option (Grid 12) := box27686_23_gram1996_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1996_run32_eq : (box27686_23_gram1996_run0.bind (run row27686Orientation.signs 11 0x98b696758621762186b996b8967561758621762161a5)) = box27686_23_gram1996_run32 := by decide +kernel

private theorem box27686_23_gram1996_run : box27686_23_gram1995_left.bind (run row27686Orientation.signs 43 0x98b696758621762186b996b8967561758621762161a58193984395719731a62198a084a021308493a27382738073954391436152957197313270a9409740213043a732a787a35273a0739143a072a371537170313270) = box27686_23_gram1996_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696758621762186b996b8967561758621762161a58193984395719731a62198a084a021308493a27382738073954391436152957197313270a9409740213043a732a787a35273a0739143a072a371537170313270 box27686_23_gram1996_run0_eq (box27686_23_gram1996_run32_eq)

def box27686_23_gram1996 : Tree 12 := .close 43 0x98b696758621762186b996b8967561758621762161a58193984395719731a62198a084a021308493a27382738073954391436152957197313270a9409740213043a732a787a35273a0739143a072a371537170313270
private theorem box27686_23_gram1996_checked : box27686_23_gram1996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1995_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1996_run (by decide +kernel)

private def box27686_23_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1995_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a3857380a2a382a67187618261762186b99675617598439571a271762184a09740213061a584938193a273827380739753a653765395439143635252a19571a05154315031403198a03270a940213043a732a787a35273a0738073975391436372a371537170313270))).map Grid.toRows)
private def box27686_23_gram1997_run0 : Option (Grid 12) := box27686_23_gram1997_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1997_run0_eq : (box27686_23_gram1995_right.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a3857380a2a382a67187618261762186b99675617598439571a271762184a09740213061a584938193a273827380739753a653765395439143635252a19571a05154315031403198a03270a940213043a732a787a35273a0738073975391436372a371537170313270)) = box27686_23_gram1997_run0 := by decide +kernel

private def box27686_23_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1997_run0.bind (run row27686Orientation.signs 26 0x409884a798b686a5967587a3857380a2a382a67187618261762186b99675617598439571a271762184a09740213061a584938193))).map Grid.toRows)
private def box27686_23_gram1997_run32 : Option (Grid 12) := box27686_23_gram1997_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1997_run32_eq : (box27686_23_gram1997_run0.bind (run row27686Orientation.signs 26 0x409884a798b686a5967587a3857380a2a382a67187618261762186b99675617598439571a271762184a09740213061a584938193)) = box27686_23_gram1997_run32 := by decide +kernel

private theorem box27686_23_gram1997_run : box27686_23_gram1995_right.bind (run row27686Orientation.signs 58 0x409884a798b686a5967587a3857380a2a382a67187618261762186b99675617598439571a271762184a09740213061a584938193a273827380739753a653765395439143635252a19571a05154315031403198a03270a940213043a732a787a35273a0738073975391436372a371537170313270) = box27686_23_gram1997_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409884a798b686a5967587a3857380a2a382a67187618261762186b99675617598439571a271762184a09740213061a584938193a273827380739753a653765395439143635252a19571a05154315031403198a03270a940213043a732a787a35273a0738073975391436372a371537170313270 box27686_23_gram1997_run0_eq (box27686_23_gram1997_run32_eq)

def box27686_23_gram1997 : Tree 12 := .close 58 0x409884a798b686a5967587a3857380a2a382a67187618261762186b99675617598439571a271762184a09740213061a584938193a273827380739753a653765395439143635252a19571a05154315031403198a03270a940213043a732a787a35273a0738073975391436372a371537170313270
private theorem box27686_23_gram1997_checked : box27686_23_gram1997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1995_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1997_run (by decide +kernel)

def box27686_23_gram1995 : Tree 12 := .split 16 0x76536372765363723270547153717051403143a732a787a375a1a471a371a051 3 7 (95777438773705) box27686_23_gram1996 box27686_23_gram1997
private theorem box27686_23_gram1995_checked : box27686_23_gram1995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1987_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1995_run box27686_23_gram1995_left_eq box27686_23_gram1995_right_eq box27686_23_gram1996_checked box27686_23_gram1997_checked

def box27686_23_gram1987 : Tree 12 := .split 2 0x50737031 1 10 (128517674419536) box27686_23_gram1988 box27686_23_gram1995
private theorem box27686_23_gram1987_checked : box27686_23_gram1987.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1979_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1987_run box27686_23_gram1987_left_eq box27686_23_gram1987_right_eq box27686_23_gram1988_checked box27686_23_gram1995_checked

def box27686_23_gram1979 : Tree 12 := .split 3 0x954154314371 1 7 (-60200440474821) box27686_23_gram1980 box27686_23_gram1987
theorem box27686_23_gram1979_checked : box27686_23_gram1979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1978_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1979_run box27686_23_gram1979_left_eq box27686_23_gram1979_right_eq box27686_23_gram1980_checked box27686_23_gram1987_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

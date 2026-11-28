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
private def box27686_23_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1978_right.bind (run row27686Orientation.signs 11 0x321021303210213032102130a2735073a37153713271))).map Grid.toRows)
private def box27686_23_gram1998_run0 : Option (Grid 12) := box27686_23_gram1998_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1998_run0_eq : (box27686_23_gram1978_right.bind (run row27686Orientation.signs 11 0x321021303210213032102130a2735073a37153713271)) = box27686_23_gram1998_run0 := by decide +kernel

private theorem box27686_23_gram1998_run : box27686_23_gram1978_right.bind (run row27686Orientation.signs 11 0x321021303210213032102130a2735073a37153713271) = box27686_23_gram1998_run0 :=
  box27686_23_gram1998_run0_eq

private def box27686_23_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1998_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1998_left : Option (Grid 12) := box27686_23_gram1998_leftRows.map Grid.ofRows
private theorem box27686_23_gram1998_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1998_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1998_left := by decide +kernel

private def box27686_23_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1998_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1998_right : Option (Grid 12) := box27686_23_gram1998_rightRows.map Grid.ofRows
private theorem box27686_23_gram1998_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1998_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1998_right := by decide +kernel

private def box27686_23_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1998_left.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a05154314031a62198a0a9402130321043a7a375a17587a3a07380736372615275a1a471a27152714351a0512130a375a175504375a15471a37153714371327175317031))).map Grid.toRows)
private def box27686_23_gram1999_run0 : Option (Grid 12) := box27686_23_gram1999_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1999_run0_eq : (box27686_23_gram1998_left.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a05154314031a62198a0a9402130321043a7a375a17587a3a07380736372615275a1a471a27152714351a0512130a375a175504375a15471a37153714371327175317031)) = box27686_23_gram1999_run0 := by decide +kernel

private def box27686_23_gram1999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1999_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a0515431))).map Grid.toRows)
private def box27686_23_gram1999_run32 : Option (Grid 12) := box27686_23_gram1999_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1999_run32_eq : (box27686_23_gram1999_run0.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a0515431)) = box27686_23_gram1999_run32 := by decide +kernel

private def box27686_23_gram1999_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1999_run32.bind (run row27686Orientation.signs 6 0x862182a086b996b896756175))).map Grid.toRows)
private def box27686_23_gram1999_run64 : Option (Grid 12) := box27686_23_gram1999_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1999_run64_eq : (box27686_23_gram1999_run32.bind (run row27686Orientation.signs 6 0x862182a086b996b896756175)) = box27686_23_gram1999_run64 := by decide +kernel

private theorem box27686_23_gram1999_run : box27686_23_gram1998_left.bind (run row27686Orientation.signs 70 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a05154314031a62198a0a9402130321043a7a375a17587a3a07380736372615275a1a471a27152714351a0512130a375a175504375a15471a37153714371327175317031) = box27686_23_gram1999_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a05154314031a62198a0a9402130321043a7a375a17587a3a07380736372615275a1a471a27152714351a0512130a375a175504375a15471a37153714371327175317031 box27686_23_gram1999_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a0515431 box27686_23_gram1999_run32_eq (box27686_23_gram1999_run64_eq))

def box27686_23_gram1999 : Tree 12 := .close 70 0x862182a086b996b8967561758193a0739753984395439143804375a14351a051954154318621762184a082a02130321043a761a5a17584938073765375a1a47154715371a271a451a05154314031a62198a0a9402130321043a7a375a17587a3a07380736372615275a1a471a27152714351a0512130a375a175504375a15471a37153714371327175317031
private theorem box27686_23_gram1999_checked : box27686_23_gram1999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1998_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1999_run (by decide +kernel)

private def box27686_23_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1998_right.bind (run row27686Orientation.signs 9 0x3270705195415031807375a1547153717031))).map Grid.toRows)
private def box27686_23_gram2000_run0 : Option (Grid 12) := box27686_23_gram2000_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2000_run0_eq : (box27686_23_gram1998_right.bind (run row27686Orientation.signs 9 0x3270705195415031807375a1547153717031)) = box27686_23_gram2000_run0 := by decide +kernel

private theorem box27686_23_gram2000_run : box27686_23_gram1998_right.bind (run row27686Orientation.signs 9 0x3270705195415031807375a1547153717031) = box27686_23_gram2000_run0 :=
  box27686_23_gram2000_run0_eq

private def box27686_23_gram2000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2000_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram2000_left : Option (Grid 12) := box27686_23_gram2000_leftRows.map Grid.ofRows
private theorem box27686_23_gram2000_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2000_run0 0 0 1 10 (128517674419536) false = box27686_23_gram2000_left := by decide +kernel

private def box27686_23_gram2000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2000_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram2000_right : Option (Grid 12) := box27686_23_gram2000_rightRows.map Grid.ofRows
private theorem box27686_23_gram2000_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2000_run0 0 0 1 10 (128517674419536) true = box27686_23_gram2000_right := by decide +kernel

private def box27686_23_gram2001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2000_left.bind (run row27686Orientation.signs 15 0x503184a03270807354715371705184a743a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram2001_run0 : Option (Grid 12) := box27686_23_gram2001_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2001_run0_eq : (box27686_23_gram2000_left.bind (run row27686Orientation.signs 15 0x503184a03270807354715371705184a743a787a3a07375a1a471a371a051)) = box27686_23_gram2001_run0 := by decide +kernel

private theorem box27686_23_gram2001_run : box27686_23_gram2000_left.bind (run row27686Orientation.signs 15 0x503184a03270807354715371705184a743a787a3a07375a1a471a371a051) = box27686_23_gram2001_run0 :=
  box27686_23_gram2001_run0_eq

private def box27686_23_gram2001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2001_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram2001_left : Option (Grid 12) := box27686_23_gram2001_leftRows.map Grid.ofRows
private theorem box27686_23_gram2001_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2001_run0 0 0 3 7 (107613615115600) false = box27686_23_gram2001_left := by decide +kernel

private def box27686_23_gram2001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2001_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram2001_right : Option (Grid 12) := box27686_23_gram2001_rightRows.map Grid.ofRows
private theorem box27686_23_gram2001_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2001_run0 0 0 3 7 (107613615115600) true = box27686_23_gram2001_right := by decide +kernel

private def box27686_23_gram2002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2001_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896756175984380438621762184a082a061a58193804376a29741a62184a0954391438043615252a19571a2715431403184a0213043a732a784935273a07391438043a37153714371703132709840))).map Grid.toRows)
private def box27686_23_gram2002_run0 : Option (Grid 12) := box27686_23_gram2002_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2002_run0_eq : (box27686_23_gram2001_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896756175984380438621762184a082a061a58193804376a29741a62184a0954391438043615252a19571a2715431403184a0213043a732a784935273a07391438043a37153714371703132709840)) = box27686_23_gram2002_run0 := by decide +kernel

private def box27686_23_gram2002_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2002_run0.bind (run row27686Orientation.signs 11 0x826182a086b996b896756175984380438621762184a0))).map Grid.toRows)
private def box27686_23_gram2002_run32 : Option (Grid 12) := box27686_23_gram2002_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2002_run32_eq : (box27686_23_gram2002_run0.bind (run row27686Orientation.signs 11 0x826182a086b996b896756175984380438621762184a0)) = box27686_23_gram2002_run32 := by decide +kernel

private theorem box27686_23_gram2002_run : box27686_23_gram2001_left.bind (run row27686Orientation.signs 43 0x826182a086b996b896756175984380438621762184a082a061a58193804376a29741a62184a0954391438043615252a19571a2715431403184a0213043a732a784935273a07391438043a37153714371703132709840) = box27686_23_gram2002_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826182a086b996b896756175984380438621762184a082a061a58193804376a29741a62184a0954391438043615252a19571a2715431403184a0213043a732a784935273a07391438043a37153714371703132709840 box27686_23_gram2002_run0_eq (box27686_23_gram2002_run32_eq)

def box27686_23_gram2002 : Tree 12 := .close 43 0x826182a086b996b896756175984380438621762184a082a061a58193804376a29741a62184a0954391438043615252a19571a2715431403184a0213043a732a784935273a07391438043a37153714371703132709840
private theorem box27686_23_gram2002_checked : box27686_23_gram2002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2001_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2002_run (by decide +kernel)

private def box27686_23_gram2003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2001_right.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193975398439543804395718621762184a082a0213061a584938193a653765391438043635252a1a271403184a0327098402130632043a732a760755273a0738043a37153713271973175317031))).map Grid.toRows)
private def box27686_23_gram2003_run0 : Option (Grid 12) := box27686_23_gram2003_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2003_run0_eq : (box27686_23_gram2001_right.bind (run row27686Orientation.signs 32 0x862182a086b996b8967561758193975398439543804395718621762184a082a0213061a584938193a653765391438043635252a1a271403184a0327098402130632043a732a760755273a0738043a37153713271973175317031)) = box27686_23_gram2003_run0 := by decide +kernel

private def box27686_23_gram2003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2003_run0.bind (run row27686Orientation.signs 13 0x862182a086b996b8967561758193975398439543804395718621))).map Grid.toRows)
private def box27686_23_gram2003_run32 : Option (Grid 12) := box27686_23_gram2003_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2003_run32_eq : (box27686_23_gram2003_run0.bind (run row27686Orientation.signs 13 0x862182a086b996b8967561758193975398439543804395718621)) = box27686_23_gram2003_run32 := by decide +kernel

private theorem box27686_23_gram2003_run : box27686_23_gram2001_right.bind (run row27686Orientation.signs 45 0x862182a086b996b8967561758193975398439543804395718621762184a082a0213061a584938193a653765391438043635252a1a271403184a0327098402130632043a732a760755273a0738043a37153713271973175317031) = box27686_23_gram2003_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862182a086b996b8967561758193975398439543804395718621762184a082a0213061a584938193a653765391438043635252a1a271403184a0327098402130632043a732a760755273a0738043a37153713271973175317031 box27686_23_gram2003_run0_eq (box27686_23_gram2003_run32_eq)

def box27686_23_gram2003 : Tree 12 := .close 45 0x862182a086b996b8967561758193975398439543804395718621762184a082a0213061a584938193a653765391438043635252a1a271403184a0327098402130632043a732a760755273a0738043a37153713271973175317031
private theorem box27686_23_gram2003_checked : box27686_23_gram2003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2001_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2003_run (by decide +kernel)

def box27686_23_gram2001 : Tree 12 := .split 15 0x503184a03270807354715371705184a743a787a3a07375a1a471a371a051 3 7 (107613615115600) box27686_23_gram2002 box27686_23_gram2003
private theorem box27686_23_gram2001_checked : box27686_23_gram2001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2000_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2001_run box27686_23_gram2001_left_eq box27686_23_gram2001_right_eq box27686_23_gram2002_checked box27686_23_gram2003_checked

private def box27686_23_gram2004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2000_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198a082a0a94086b996b898b661a596758073a6719571826140318621762182a086b99675617587a397539143a3729571a271762198a0a9409540213032a761a5a3514351a0515031a62132709753914376a26372615252a154715371a271527170514031213043a732a775a1a471a371))).map Grid.toRows)
private def box27686_23_gram2004_run0 : Option (Grid 12) := box27686_23_gram2004_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2004_run0_eq : (box27686_23_gram2000_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198a082a0a94086b996b898b661a596758073a6719571826140318621762182a086b99675617587a397539143a3729571a271762198a0a9409540213032a761a5a3514351a0515031a62132709753914376a26372615252a154715371a271527170514031213043a732a775a1a471a371)) = box27686_23_gram2004_run0 := by decide +kernel

private def box27686_23_gram2004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2004_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198a082a0a94086b996b898b661a596758073a6719571826140318621762182a086b99675617587a397539143a3729571))).map Grid.toRows)
private def box27686_23_gram2004_run32 : Option (Grid 12) := box27686_23_gram2004_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2004_run32_eq : (box27686_23_gram2004_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198a082a0a94086b996b898b661a596758073a6719571826140318621762182a086b99675617587a397539143a3729571)) = box27686_23_gram2004_run32 := by decide +kernel

private theorem box27686_23_gram2004_run : box27686_23_gram2000_right.bind (run row27686Orientation.signs 64 0x63b996b8b39898b6637596718621762198a082a0a94086b996b898b661a596758073a6719571826140318621762182a086b99675617587a397539143a3729571a271762198a0a9409540213032a761a5a3514351a0515031a62132709753914376a26372615252a154715371a271527170514031213043a732a775a1a471a371) = box27686_23_gram2004_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x63b996b8b39898b6637596718621762198a082a0a94086b996b898b661a596758073a6719571826140318621762182a086b99675617587a397539143a3729571a271762198a0a9409540213032a761a5a3514351a0515031a62132709753914376a26372615252a154715371a271527170514031213043a732a775a1a471a371 box27686_23_gram2004_run0_eq (box27686_23_gram2004_run32_eq)

def box27686_23_gram2004 : Tree 12 := .close 64 0x63b996b8b39898b6637596718621762198a082a0a94086b996b898b661a596758073a6719571826140318621762182a086b99675617587a397539143a3729571a271762198a0a9409540213032a761a5a3514351a0515031a62132709753914376a26372615252a154715371a271527170514031213043a732a775a1a471a371
private theorem box27686_23_gram2004_checked : box27686_23_gram2004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2000_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2004_run (by decide +kernel)

def box27686_23_gram2000 : Tree 12 := .split 9 0x3270705195415031807375a1547153717031 1 10 (128517674419536) box27686_23_gram2001 box27686_23_gram2004
private theorem box27686_23_gram2000_checked : box27686_23_gram2000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1998_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2000_run box27686_23_gram2000_left_eq box27686_23_gram2000_right_eq box27686_23_gram2001_checked box27686_23_gram2004_checked

def box27686_23_gram1998 : Tree 12 := .split 11 0x321021303210213032102130a2735073a37153713271 1 7 (-60200440474821) box27686_23_gram1999 box27686_23_gram2000
theorem box27686_23_gram1998_checked : box27686_23_gram1998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1978_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1998_run box27686_23_gram1998_left_eq box27686_23_gram1998_right_eq box27686_23_gram1999_checked box27686_23_gram2000_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

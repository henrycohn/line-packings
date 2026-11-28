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
private theorem box27686_31_gram3134_run : box27686_31_gram3133_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3133_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3133_left

private def box27686_31_gram3134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3133_left 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3134_left : Option (Grid 12) := box27686_31_gram3134_leftRows.map Grid.ofRows
private theorem box27686_31_gram3134_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3133_left 0 0 1 7 (-63048999460579) false = box27686_31_gram3134_left := by decide +kernel

private def box27686_31_gram3134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3133_left 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3134_right : Option (Grid 12) := box27686_31_gram3134_rightRows.map Grid.ofRows
private theorem box27686_31_gram3134_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3133_left 0 0 1 7 (-63048999460579) true = box27686_31_gram3134_right := by decide +kernel

private def box27686_31_gram3135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3134_left.bind (run row27686Orientation.signs 16 0x84a098408073a0517051403184a743a787a3507375a1a471a371637132717031))).map Grid.toRows)
private def box27686_31_gram3135_run0 : Option (Grid 12) := box27686_31_gram3135_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3135_run0_eq : (box27686_31_gram3134_left.bind (run row27686Orientation.signs 16 0x84a098408073a0517051403184a743a787a3507375a1a471a371637132717031)) = box27686_31_gram3135_run0 := by decide +kernel

private theorem box27686_31_gram3135_run : box27686_31_gram3134_left.bind (run row27686Orientation.signs 16 0x84a098408073a0517051403184a743a787a3507375a1a471a371637132717031) = box27686_31_gram3135_run0 :=
  box27686_31_gram3135_run0_eq

private def box27686_31_gram3135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3135_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3135_left : Option (Grid 12) := box27686_31_gram3135_leftRows.map Grid.ofRows
private theorem box27686_31_gram3135_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3135_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3135_left := by decide +kernel

private def box27686_31_gram3135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3135_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3135_right : Option (Grid 12) := box27686_31_gram3135_rightRows.map Grid.ofRows
private theorem box27686_31_gram3135_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3135_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3135_right := by decide +kernel

private def box27686_31_gram3136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3135_left.bind (run row27686Orientation.signs 17 0x637284a0819380737653914332709840213043a787a384936372a371537170313270))).map Grid.toRows)
private def box27686_31_gram3136_run0 : Option (Grid 12) := box27686_31_gram3136_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3136_run0_eq : (box27686_31_gram3135_left.bind (run row27686Orientation.signs 17 0x637284a0819380737653914332709840213043a787a384936372a371537170313270)) = box27686_31_gram3136_run0 := by decide +kernel

private theorem box27686_31_gram3136_run : box27686_31_gram3135_left.bind (run row27686Orientation.signs 17 0x637284a0819380737653914332709840213043a787a384936372a371537170313270) = box27686_31_gram3136_run0 :=
  box27686_31_gram3136_run0_eq

private def box27686_31_gram3136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3136_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3136_left : Option (Grid 12) := box27686_31_gram3136_leftRows.map Grid.ofRows
private theorem box27686_31_gram3136_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3136_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3136_left := by decide +kernel

private def box27686_31_gram3136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3136_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3136_right : Option (Grid 12) := box27686_31_gram3136_rightRows.map Grid.ofRows
private theorem box27686_31_gram3136_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3136_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3136_right := by decide +kernel

private def box27686_31_gram3137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3136_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617596718621762182a021a098406175978382738073763287a1a051503184a0974061a584938193a6537653954391439043635295715371403143a79783a2735273a0738073984387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3137_run0 : Option (Grid 12) := box27686_31_gram3137_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3137_run0_eq : (box27686_31_gram3136_left.bind (run row27686Orientation.signs 32 0x862186b996b89675617596718621762182a021a098406175978382738073763287a1a051503184a0974061a584938193a6537653954391439043635295715371403143a79783a2735273a0738073984387a175a154a1a471a371a051)) = box27686_31_gram3137_run0 := by decide +kernel

private def box27686_31_gram3137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3137_run0.bind (run row27686Orientation.signs 14 0x862186b996b89675617596718621762182a021a09840617597838273))).map Grid.toRows)
private def box27686_31_gram3137_run32 : Option (Grid 12) := box27686_31_gram3137_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3137_run32_eq : (box27686_31_gram3137_run0.bind (run row27686Orientation.signs 14 0x862186b996b89675617596718621762182a021a09840617597838273)) = box27686_31_gram3137_run32 := by decide +kernel

private theorem box27686_31_gram3137_run : box27686_31_gram3136_left.bind (run row27686Orientation.signs 46 0x862186b996b89675617596718621762182a021a098406175978382738073763287a1a051503184a0974061a584938193a6537653954391439043635295715371403143a79783a2735273a0738073984387a175a154a1a471a371a051) = box27686_31_gram3137_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862186b996b89675617596718621762182a021a098406175978382738073763287a1a051503184a0974061a584938193a6537653954391439043635295715371403143a79783a2735273a0738073984387a175a154a1a471a371a051 box27686_31_gram3137_run0_eq (box27686_31_gram3137_run32_eq)

def box27686_31_gram3137 : Tree 12 := .close 46 0x862186b996b89675617596718621762182a021a098406175978382738073763287a1a051503184a0974061a584938193a6537653954391439043635295715371403143a79783a2735273a0738073984387a175a154a1a471a371a051
private theorem box27686_31_gram3137_checked : box27686_31_gram3137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3136_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3137_run (by decide +kernel)

private def box27686_31_gram3138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3136_right.bind (run row27686Orientation.signs 32 0x862186b996b89675617598438621762184a021a06175978382738073763287a19571a0515031974061a58193a6537653914363525371403143a79783a273527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3138_run0 : Option (Grid 12) := box27686_31_gram3138_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3138_run0_eq : (box27686_31_gram3136_right.bind (run row27686Orientation.signs 32 0x862186b996b89675617598438621762184a021a06175978382738073763287a19571a0515031974061a58193a6537653914363525371403143a79783a273527375a182a1a471a371)) = box27686_31_gram3138_run0 := by decide +kernel

private def box27686_31_gram3138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3138_run0.bind (run row27686Orientation.signs 4 0x862186b996b89675))).map Grid.toRows)
private def box27686_31_gram3138_run32 : Option (Grid 12) := box27686_31_gram3138_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3138_run32_eq : (box27686_31_gram3138_run0.bind (run row27686Orientation.signs 4 0x862186b996b89675)) = box27686_31_gram3138_run32 := by decide +kernel

private theorem box27686_31_gram3138_run : box27686_31_gram3136_right.bind (run row27686Orientation.signs 36 0x862186b996b89675617598438621762184a021a06175978382738073763287a19571a0515031974061a58193a6537653914363525371403143a79783a273527375a182a1a471a371) = box27686_31_gram3138_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x862186b996b89675617598438621762184a021a06175978382738073763287a19571a0515031974061a58193a6537653914363525371403143a79783a273527375a182a1a471a371 box27686_31_gram3138_run0_eq (box27686_31_gram3138_run32_eq)

def box27686_31_gram3138 : Tree 12 := .close 36 0x862186b996b89675617598438621762184a021a06175978382738073763287a19571a0515031974061a58193a6537653914363525371403143a79783a273527375a182a1a471a371
private theorem box27686_31_gram3138_checked : box27686_31_gram3138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3136_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3138_run (by decide +kernel)

def box27686_31_gram3136 : Tree 12 := .split 17 0x637284a0819380737653914332709840213043a787a384936372a371537170313270 1 10 (125664754436259) box27686_31_gram3137 box27686_31_gram3138
private theorem box27686_31_gram3136_checked : box27686_31_gram3136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3135_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3136_run box27686_31_gram3136_left_eq box27686_31_gram3136_right_eq box27686_31_gram3137_checked box27686_31_gram3138_checked

private def box27686_31_gram3139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3135_right.bind (run row27686Orientation.signs 22 0x637276536372984021308193527380737653914363723270984043a787a384939753a3716371537132717031))).map Grid.toRows)
private def box27686_31_gram3139_run0 : Option (Grid 12) := box27686_31_gram3139_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3139_run0_eq : (box27686_31_gram3135_right.bind (run row27686Orientation.signs 22 0x637276536372984021308193527380737653914363723270984043a787a384939753a3716371537132717031)) = box27686_31_gram3139_run0 := by decide +kernel

private theorem box27686_31_gram3139_run : box27686_31_gram3135_right.bind (run row27686Orientation.signs 22 0x637276536372984021308193527380737653914363723270984043a787a384939753a3716371537132717031) = box27686_31_gram3139_run0 :=
  box27686_31_gram3139_run0_eq

private def box27686_31_gram3139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3139_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3139_left : Option (Grid 12) := box27686_31_gram3139_leftRows.map Grid.ofRows
private theorem box27686_31_gram3139_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3139_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3139_left := by decide +kernel

private def box27686_31_gram3139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3139_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3139_right : Option (Grid 12) := box27686_31_gram3139_rightRows.map Grid.ofRows
private theorem box27686_31_gram3139_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3139_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3139_right := by decide +kernel

private def box27686_31_gram3140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3139_left.bind (run row27686Orientation.signs 32 0x81628261213086b996b89675617597838273984387a18621762184a03270974061758193954391436152763295717051403182a043a79783a2735273a07380737653635287a175a154a152a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3140_run0 : Option (Grid 12) := box27686_31_gram3140_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3140_run0_eq : (box27686_31_gram3139_left.bind (run row27686Orientation.signs 32 0x81628261213086b996b89675617597838273984387a18621762184a03270974061758193954391436152763295717051403182a043a79783a2735273a07380737653635287a175a154a152a1a471a371a051)) = box27686_31_gram3140_run0 := by decide +kernel

private def box27686_31_gram3140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3140_run0.bind (run row27686Orientation.signs 9 0x81628261213086b996b89675617597838273))).map Grid.toRows)
private def box27686_31_gram3140_run32 : Option (Grid 12) := box27686_31_gram3140_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3140_run32_eq : (box27686_31_gram3140_run0.bind (run row27686Orientation.signs 9 0x81628261213086b996b89675617597838273)) = box27686_31_gram3140_run32 := by decide +kernel

private theorem box27686_31_gram3140_run : box27686_31_gram3139_left.bind (run row27686Orientation.signs 41 0x81628261213086b996b89675617597838273984387a18621762184a03270974061758193954391436152763295717051403182a043a79783a2735273a07380737653635287a175a154a152a1a471a371a051) = box27686_31_gram3140_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628261213086b996b89675617597838273984387a18621762184a03270974061758193954391436152763295717051403182a043a79783a2735273a07380737653635287a175a154a152a1a471a371a051 box27686_31_gram3140_run0_eq (box27686_31_gram3140_run32_eq)

def box27686_31_gram3140 : Tree 12 := .close 41 0x81628261213086b996b89675617597838273984387a18621762184a03270974061758193954391436152763295717051403182a043a79783a2735273a07380737653635287a175a154a152a1a471a371a051
private theorem box27686_31_gram3140_checked : box27686_31_gram3140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3139_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3140_run (by decide +kernel)

private def box27686_31_gram3141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3139_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0213086b99675617582738073984387a19571762184a03270974061a581938073a653765391439043635253717051403143a787a35273a07375a152a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3141_run0 : Option (Grid 12) := box27686_31_gram3141_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3141_run0_eq : (box27686_31_gram3139_right.bind (run row27686Orientation.signs 32 0x98b6967598438621762184a082a0213086b99675617582738073984387a19571762184a03270974061a581938073a653765391439043635253717051403143a787a35273a07375a152a1a471a371a051)) = box27686_31_gram3141_run0 := by decide +kernel

private def box27686_31_gram3141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3141_run0.bind (run row27686Orientation.signs 8 0x98b6967598438621762184a082a02130))).map Grid.toRows)
private def box27686_31_gram3141_run32 : Option (Grid 12) := box27686_31_gram3141_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3141_run32_eq : (box27686_31_gram3141_run0.bind (run row27686Orientation.signs 8 0x98b6967598438621762184a082a02130)) = box27686_31_gram3141_run32 := by decide +kernel

private theorem box27686_31_gram3141_run : box27686_31_gram3139_right.bind (run row27686Orientation.signs 40 0x98b6967598438621762184a082a0213086b99675617582738073984387a19571762184a03270974061a581938073a653765391439043635253717051403143a787a35273a07375a152a1a471a371a051) = box27686_31_gram3141_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b6967598438621762184a082a0213086b99675617582738073984387a19571762184a03270974061a581938073a653765391439043635253717051403143a787a35273a07375a152a1a471a371a051 box27686_31_gram3141_run0_eq (box27686_31_gram3141_run32_eq)

def box27686_31_gram3141 : Tree 12 := .close 40 0x98b6967598438621762184a082a0213086b99675617582738073984387a19571762184a03270974061a581938073a653765391439043635253717051403143a787a35273a07375a152a1a471a371a051
private theorem box27686_31_gram3141_checked : box27686_31_gram3141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3139_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3141_run (by decide +kernel)

def box27686_31_gram3139 : Tree 12 := .split 22 0x637276536372984021308193527380737653914363723270984043a787a384939753a3716371537132717031 1 10 (125664754436259) box27686_31_gram3140 box27686_31_gram3141
private theorem box27686_31_gram3139_checked : box27686_31_gram3139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3135_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3139_run box27686_31_gram3139_left_eq box27686_31_gram3139_right_eq box27686_31_gram3140_checked box27686_31_gram3141_checked

def box27686_31_gram3135 : Tree 12 := .split 16 0x84a098408073a0517051403184a743a787a3507375a1a471a371637132717031 3 7 (86676767153146) box27686_31_gram3136 box27686_31_gram3139
private theorem box27686_31_gram3135_checked : box27686_31_gram3135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3134_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3135_run box27686_31_gram3135_left_eq box27686_31_gram3135_right_eq box27686_31_gram3136_checked box27686_31_gram3139_checked

private def box27686_31_gram3142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3134_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031))).map Grid.toRows)
private def box27686_31_gram3142_run0 : Option (Grid 12) := box27686_31_gram3142_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3142_run0_eq : (box27686_31_gram3134_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031)) = box27686_31_gram3142_run0 := by decide +kernel

private theorem box27686_31_gram3142_run : box27686_31_gram3134_right.bind (run row27686Orientation.signs 4 0x507375a1a4717031) = box27686_31_gram3142_run0 :=
  box27686_31_gram3142_run0_eq

private def box27686_31_gram3142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3142_run0 0 0 3 7 (86676767153146) false).map Grid.toRows)
private def box27686_31_gram3142_left : Option (Grid 12) := box27686_31_gram3142_leftRows.map Grid.ofRows
private theorem box27686_31_gram3142_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3142_run0 0 0 3 7 (86676767153146) false = box27686_31_gram3142_left := by decide +kernel

private def box27686_31_gram3142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3142_run0 0 0 3 7 (86676767153146) true).map Grid.toRows)
private def box27686_31_gram3142_right : Option (Grid 12) := box27686_31_gram3142_rightRows.map Grid.ofRows
private theorem box27686_31_gram3142_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3142_run0 0 0 3 7 (86676767153146) true = box27686_31_gram3142_right := by decide +kernel

private def box27686_31_gram3143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3142_left.bind (run row27686Orientation.signs 20 0x6372765363728471819384a098402173807391434031327084a743a787a3a073a072a37153717031))).map Grid.toRows)
private def box27686_31_gram3143_run0 : Option (Grid 12) := box27686_31_gram3143_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3143_run0_eq : (box27686_31_gram3142_left.bind (run row27686Orientation.signs 20 0x6372765363728471819384a098402173807391434031327084a743a787a3a073a072a37153717031)) = box27686_31_gram3143_run0 := by decide +kernel

private theorem box27686_31_gram3143_run : box27686_31_gram3142_left.bind (run row27686Orientation.signs 20 0x6372765363728471819384a098402173807391434031327084a743a787a3a073a072a37153717031) = box27686_31_gram3143_run0 :=
  box27686_31_gram3143_run0_eq

private def box27686_31_gram3143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3143_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3143_left : Option (Grid 12) := box27686_31_gram3143_leftRows.map Grid.ofRows
private theorem box27686_31_gram3143_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3143_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3143_left := by decide +kernel

private def box27686_31_gram3143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3143_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3143_right : Option (Grid 12) := box27686_31_gram3143_rightRows.map Grid.ofRows
private theorem box27686_31_gram3143_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3143_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3143_right := by decide +kernel

private def box27686_31_gram3144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3143_left.bind (run row27686Orientation.signs 32 0x98b698a396718621762186b996b89675617596718621762161a59571a621a94061a598a397838273765387a195419731a62161a58193a273a65398439143904363525371403132a0a94043a75273a07375a184a154a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3144_run0 : Option (Grid 12) := box27686_31_gram3144_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3144_run0_eq : (box27686_31_gram3143_left.bind (run row27686Orientation.signs 32 0x98b698a396718621762186b996b89675617596718621762161a59571a621a94061a598a397838273765387a195419731a62161a58193a273a65398439143904363525371403132a0a94043a75273a07375a184a154a182a1a471a371)) = box27686_31_gram3144_run0 := by decide +kernel

private def box27686_31_gram3144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3144_run0.bind (run row27686Orientation.signs 14 0x98b698a396718621762186b996b89675617596718621762161a59571))).map Grid.toRows)
private def box27686_31_gram3144_run32 : Option (Grid 12) := box27686_31_gram3144_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3144_run32_eq : (box27686_31_gram3144_run0.bind (run row27686Orientation.signs 14 0x98b698a396718621762186b996b89675617596718621762161a59571)) = box27686_31_gram3144_run32 := by decide +kernel

private theorem box27686_31_gram3144_run : box27686_31_gram3143_left.bind (run row27686Orientation.signs 46 0x98b698a396718621762186b996b89675617596718621762161a59571a621a94061a598a397838273765387a195419731a62161a58193a273a65398439143904363525371403132a0a94043a75273a07375a184a154a182a1a471a371) = box27686_31_gram3144_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b698a396718621762186b996b89675617596718621762161a59571a621a94061a598a397838273765387a195419731a62161a58193a273a65398439143904363525371403132a0a94043a75273a07375a184a154a182a1a471a371 box27686_31_gram3144_run0_eq (box27686_31_gram3144_run32_eq)

def box27686_31_gram3144 : Tree 12 := .close 46 0x98b698a396718621762186b996b89675617596718621762161a59571a621a94061a598a397838273765387a195419731a62161a58193a273a65398439143904363525371403132a0a94043a75273a07375a184a154a182a1a471a371
private theorem box27686_31_gram3144_checked : box27686_31_gram3144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3143_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3144_run (by decide +kernel)

private def box27686_31_gram3145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3143_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762121a086b996b89675617598a3a2738621762132a021a0a94061a582737653984387a184a19571a05197415031a62161a58193a273a653914390436352537143a732a7527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3145_run0 : Option (Grid 12) := box27686_31_gram3145_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3145_run0_eq : (box27686_31_gram3143_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762121a086b996b89675617598a3a2738621762132a021a0a94061a582737653984387a184a19571a05197415031a62161a58193a273a653914390436352537143a732a7527375a182a1a471a371)) = box27686_31_gram3145_run0 := by decide +kernel

private def box27686_31_gram3145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3145_run0.bind (run row27686Orientation.signs 11 0x96b898b696718621762121a086b996b89675617598a3))).map Grid.toRows)
private def box27686_31_gram3145_run32 : Option (Grid 12) := box27686_31_gram3145_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3145_run32_eq : (box27686_31_gram3145_run0.bind (run row27686Orientation.signs 11 0x96b898b696718621762121a086b996b89675617598a3)) = box27686_31_gram3145_run32 := by decide +kernel

private theorem box27686_31_gram3145_run : box27686_31_gram3143_right.bind (run row27686Orientation.signs 43 0x96b898b696718621762121a086b996b89675617598a3a2738621762132a021a0a94061a582737653984387a184a19571a05197415031a62161a58193a273a653914390436352537143a732a7527375a182a1a471a371) = box27686_31_gram3145_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b696718621762121a086b996b89675617598a3a2738621762132a021a0a94061a582737653984387a184a19571a05197415031a62161a58193a273a653914390436352537143a732a7527375a182a1a471a371 box27686_31_gram3145_run0_eq (box27686_31_gram3145_run32_eq)

def box27686_31_gram3145 : Tree 12 := .close 43 0x96b898b696718621762121a086b996b89675617598a3a2738621762132a021a0a94061a582737653984387a184a19571a05197415031a62161a58193a273a653914390436352537143a732a7527375a182a1a471a371
private theorem box27686_31_gram3145_checked : box27686_31_gram3145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3143_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3145_run (by decide +kernel)

def box27686_31_gram3143 : Tree 12 := .split 20 0x6372765363728471819384a098402173807391434031327084a743a787a3a073a072a37153717031 1 10 (125664754436259) box27686_31_gram3144 box27686_31_gram3145
private theorem box27686_31_gram3143_checked : box27686_31_gram3143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3142_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3143_run box27686_31_gram3143_left_eq box27686_31_gram3143_right_eq box27686_31_gram3144_checked box27686_31_gram3145_checked

private def box27686_31_gram3146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3142_right.bind (run row27686Orientation.signs 18 0x6372765398402173807363724031327084a743a787a376536372a3715371327170313270))).map Grid.toRows)
private def box27686_31_gram3146_run0 : Option (Grid 12) := box27686_31_gram3146_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3146_run0_eq : (box27686_31_gram3142_right.bind (run row27686Orientation.signs 18 0x6372765398402173807363724031327084a743a787a376536372a3715371327170313270)) = box27686_31_gram3146_run0 := by decide +kernel

private theorem box27686_31_gram3146_run : box27686_31_gram3142_right.bind (run row27686Orientation.signs 18 0x6372765398402173807363724031327084a743a787a376536372a3715371327170313270) = box27686_31_gram3146_run0 :=
  box27686_31_gram3146_run0_eq

private def box27686_31_gram3146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3146_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3146_left : Option (Grid 12) := box27686_31_gram3146_leftRows.map Grid.ofRows
private theorem box27686_31_gram3146_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3146_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3146_left := by decide +kernel

private def box27686_31_gram3146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3146_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3146_right : Option (Grid 12) := box27686_31_gram3146_rightRows.map Grid.ofRows
private theorem box27686_31_gram3146_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3146_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3146_right := by decide +kernel

private def box27686_31_gram3147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3146_left.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073765387a19571a051974195415031a62161a58193a653914390436352537121a043a7a2735273a07375a154a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3147_run0 : Option (Grid 12) := box27686_31_gram3147_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3147_run0_eq : (box27686_31_gram3146_left.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073765387a19571a051974195415031a62161a58193a653914390436352537121a043a7a2735273a07375a154a182a1a471a371a051)) = box27686_31_gram3147_run0 := by decide +kernel

private def box27686_31_gram3147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3147_run0.bind (run row27686Orientation.signs 14 0x409898b696718621762186b996b8967561758621762161a59843a621))).map Grid.toRows)
private def box27686_31_gram3147_run32 : Option (Grid 12) := box27686_31_gram3147_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3147_run32_eq : (box27686_31_gram3147_run0.bind (run row27686Orientation.signs 14 0x409898b696718621762186b996b8967561758621762161a59843a621)) = box27686_31_gram3147_run32 := by decide +kernel

private theorem box27686_31_gram3147_run : box27686_31_gram3146_left.bind (run row27686Orientation.signs 46 0x409898b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073765387a19571a051974195415031a62161a58193a653914390436352537121a043a7a2735273a07375a154a182a1a471a371a051) = box27686_31_gram3147_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073765387a19571a051974195415031a62161a58193a653914390436352537121a043a7a2735273a07375a154a182a1a471a371a051 box27686_31_gram3147_run0_eq (box27686_31_gram3147_run32_eq)

def box27686_31_gram3147 : Tree 12 := .close 46 0x409898b696718621762186b996b8967561758621762161a59843a62184a021a061a5978382738073765387a19571a051974195415031a62161a58193a653914390436352537121a043a7a2735273a07375a154a182a1a471a371a051
private theorem box27686_31_gram3147_checked : box27686_31_gram3147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3146_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3147_run (by decide +kernel)

private def box27686_31_gram3148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3146_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b99675617598a3762121a0a94061a598439571a05197415031a62184a0974061a58193a27382738073a6537653914390436352537143a732a787a35273a07375a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3148_run0 : Option (Grid 12) := box27686_31_gram3148_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3148_run0_eq : (box27686_31_gram3146_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b99675617598a3762121a0a94061a598439571a05197415031a62184a0974061a58193a27382738073a6537653914390436352537143a732a787a35273a07375a182a1a471a371a051)) = box27686_31_gram3148_run0 := by decide +kernel

private def box27686_31_gram3148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3148_run0.bind (run row27686Orientation.signs 10 0x96b898b696718621762186b99675617598a37621))).map Grid.toRows)
private def box27686_31_gram3148_run32 : Option (Grid 12) := box27686_31_gram3148_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3148_run32_eq : (box27686_31_gram3148_run0.bind (run row27686Orientation.signs 10 0x96b898b696718621762186b99675617598a37621)) = box27686_31_gram3148_run32 := by decide +kernel

private theorem box27686_31_gram3148_run : box27686_31_gram3146_right.bind (run row27686Orientation.signs 42 0x96b898b696718621762186b99675617598a3762121a0a94061a598439571a05197415031a62184a0974061a58193a27382738073a6537653914390436352537143a732a787a35273a07375a182a1a471a371a051) = box27686_31_gram3148_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b696718621762186b99675617598a3762121a0a94061a598439571a05197415031a62184a0974061a58193a27382738073a6537653914390436352537143a732a787a35273a07375a182a1a471a371a051 box27686_31_gram3148_run0_eq (box27686_31_gram3148_run32_eq)

def box27686_31_gram3148 : Tree 12 := .close 42 0x96b898b696718621762186b99675617598a3762121a0a94061a598439571a05197415031a62184a0974061a58193a27382738073a6537653914390436352537143a732a787a35273a07375a182a1a471a371a051
private theorem box27686_31_gram3148_checked : box27686_31_gram3148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3146_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3148_run (by decide +kernel)

def box27686_31_gram3146 : Tree 12 := .split 18 0x6372765398402173807363724031327084a743a787a376536372a3715371327170313270 1 10 (125664754436259) box27686_31_gram3147 box27686_31_gram3148
private theorem box27686_31_gram3146_checked : box27686_31_gram3146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3142_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3146_run box27686_31_gram3146_left_eq box27686_31_gram3146_right_eq box27686_31_gram3147_checked box27686_31_gram3148_checked

def box27686_31_gram3142 : Tree 12 := .split 4 0x507375a1a4717031 3 7 (86676767153146) box27686_31_gram3143 box27686_31_gram3146
private theorem box27686_31_gram3142_checked : box27686_31_gram3142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3134_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3142_run box27686_31_gram3142_left_eq box27686_31_gram3142_right_eq box27686_31_gram3143_checked box27686_31_gram3146_checked

def box27686_31_gram3134 : Tree 12 := .split 0 0x0 1 7 (-63048999460579) box27686_31_gram3135 box27686_31_gram3142
theorem box27686_31_gram3134_checked : box27686_31_gram3134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3133_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3134_run box27686_31_gram3134_left_eq box27686_31_gram3134_right_eq box27686_31_gram3135_checked box27686_31_gram3142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

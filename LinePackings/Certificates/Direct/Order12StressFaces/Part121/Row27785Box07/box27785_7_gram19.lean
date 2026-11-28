module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

/-! # Gram checks for row 27785 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram18_left.bind (run row27785Orientation.signs 6 0xa784b384b0838043b4816481))).map Grid.toRows)
private def box27785_7_gram19_run0 : Option (Grid 12) := box27785_7_gram19_run0Rows.map Grid.ofRows
private theorem box27785_7_gram19_run0_eq : (box27785_7_gram18_left.bind (run row27785Orientation.signs 6 0xa784b384b0838043b4816481)) = box27785_7_gram19_run0 := by decide +kernel

private theorem box27785_7_gram19_run : box27785_7_gram18_left.bind (run row27785Orientation.signs 6 0xa784b384b0838043b4816481) = box27785_7_gram19_run0 :=
  box27785_7_gram19_run0_eq

private def box27785_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram19_run0 0 0 3 4 (105720512636041) false).map Grid.toRows)
private def box27785_7_gram19_left : Option (Grid 12) := box27785_7_gram19_leftRows.map Grid.ofRows
private theorem box27785_7_gram19_left_eq : splitChild? row27785Orientation.signs box27785_7_gram19_run0 0 0 3 4 (105720512636041) false = box27785_7_gram19_left := by decide +kernel

private def box27785_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram19_run0 0 0 3 4 (105720512636041) true).map Grid.toRows)
private def box27785_7_gram19_right : Option (Grid 12) := box27785_7_gram19_rightRows.map Grid.ofRows
private theorem box27785_7_gram19_right_eq : splitChild? row27785Orientation.signs box27785_7_gram19_run0 0 0 3 4 (105720512636041) true = box27785_7_gram19_right := by decide +kernel

private def box27785_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram19_left.bind (run row27785Orientation.signs 13 0xa043a051b0435043a18454a3b493b193a1939143904354314031))).map Grid.toRows)
private def box27785_7_gram20_run0 : Option (Grid 12) := box27785_7_gram20_run0Rows.map Grid.ofRows
private theorem box27785_7_gram20_run0_eq : (box27785_7_gram19_left.bind (run row27785Orientation.signs 13 0xa043a051b0435043a18454a3b493b193a1939143904354314031)) = box27785_7_gram20_run0 := by decide +kernel

private theorem box27785_7_gram20_run : box27785_7_gram19_left.bind (run row27785Orientation.signs 13 0xa043a051b0435043a18454a3b493b193a1939143904354314031) = box27785_7_gram20_run0 :=
  box27785_7_gram20_run0_eq

private def box27785_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram20_run0 0 0 4 8 (-96846743170692) false).map Grid.toRows)
private def box27785_7_gram20_left : Option (Grid 12) := box27785_7_gram20_leftRows.map Grid.ofRows
private theorem box27785_7_gram20_left_eq : splitChild? row27785Orientation.signs box27785_7_gram20_run0 0 0 4 8 (-96846743170692) false = box27785_7_gram20_left := by decide +kernel

private def box27785_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram20_run0 0 0 4 8 (-96846743170692) true).map Grid.toRows)
private def box27785_7_gram20_right : Option (Grid 12) := box27785_7_gram20_rightRows.map Grid.ofRows
private theorem box27785_7_gram20_right_eq : splitChild? row27785Orientation.signs box27785_7_gram20_run0 0 0 4 8 (-96846743170692) true = box27785_7_gram20_right := by decide +kernel

private def box27785_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram20_left.bind (run row27785Orientation.signs 32 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276ba7476b2b072b490b270b7a870a4ba74a043b0726072b4903270a3b8b7a870a4ba84ba74b193b083b781a051b49075a471a4a784b3847384b184a184b0848043))).map Grid.toRows)
private def box27785_7_gram21_run0 : Option (Grid 12) := box27785_7_gram21_run0Rows.map Grid.ofRows
private theorem box27785_7_gram21_run0_eq : (box27785_7_gram20_left.bind (run row27785Orientation.signs 32 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276ba7476b2b072b490b270b7a870a4ba74a043b0726072b4903270a3b8b7a870a4ba84ba74b193b083b781a051b49075a471a4a784b3847384b184a184b0848043)) = box27785_7_gram21_run0 := by decide +kernel

private def box27785_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram21_run0.bind (run row27785Orientation.signs 32 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276))).map Grid.toRows)
private def box27785_7_gram21_run32 : Option (Grid 12) := box27785_7_gram21_run32Rows.map Grid.ofRows
private theorem box27785_7_gram21_run32_eq : (box27785_7_gram21_run0.bind (run row27785Orientation.signs 32 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276)) = box27785_7_gram21_run32 := by decide +kernel

private def box27785_7_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram21_run32.bind (run row27785Orientation.signs 16 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253))).map Grid.toRows)
private def box27785_7_gram21_run64 : Option (Grid 12) := box27785_7_gram21_run64Rows.map Grid.ofRows
private theorem box27785_7_gram21_run64_eq : (box27785_7_gram21_run32.bind (run row27785Orientation.signs 16 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253)) = box27785_7_gram21_run64 := by decide +kernel

private theorem box27785_7_gram21_run : box27785_7_gram20_left.bind (run row27785Orientation.signs 80 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276ba7476b2b072b490b270b7a870a4ba74a043b0726072b4903270a3b8b7a870a4ba84ba74b193b083b781a051b49075a471a4a784b3847384b184a184b0848043) = box27785_7_gram21_run64 :=
  run_from_eq row27785Orientation.signs 32 48 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276ba7476b2b072b490b270b7a870a4ba74a043b0726072b4903270a3b8b7a870a4ba84ba74b193b083b781a051b49075a471a4a784b3847384b184a184b0848043 box27785_7_gram21_run0_eq (run_from_eq row27785Orientation.signs 32 16 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276 box27785_7_gram21_run32_eq (box27785_7_gram21_run64_eq))

def box27785_7_gram21 : Tree 12 := .close 80 0x7652753276b13240b7a842b752b6b276617575a471a4ba7454a352a3a273a253b543a14375325341b490b24032407620a3b8b7a842b761b752b673b460b470a4ba7454a3a2735273a043b072b57142b0b490b2403240a3b8b7a864b742b7b276ba7476b2b072b490b270b7a870a4ba74a043b0726072b4903270a3b8b7a870a4ba84ba74b193b083b781a051b49075a471a4a784b3847384b184a184b0848043
private theorem box27785_7_gram21_checked : box27785_7_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram21_run (by decide +kernel)

private def box27785_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram20_right.bind (run row27785Orientation.signs 4 0x71a4a784b184a184))).map Grid.toRows)
private def box27785_7_gram22_run0 : Option (Grid 12) := box27785_7_gram22_run0Rows.map Grid.ofRows
private theorem box27785_7_gram22_run0_eq : (box27785_7_gram20_right.bind (run row27785Orientation.signs 4 0x71a4a784b184a184)) = box27785_7_gram22_run0 := by decide +kernel

private theorem box27785_7_gram22_run : box27785_7_gram20_right.bind (run row27785Orientation.signs 4 0x71a4a784b184a184) = box27785_7_gram22_run0 :=
  box27785_7_gram22_run0_eq

private def box27785_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram22_run0 0 0 3 4 (95769567130437) false).map Grid.toRows)
private def box27785_7_gram22_left : Option (Grid 12) := box27785_7_gram22_leftRows.map Grid.ofRows
private theorem box27785_7_gram22_left_eq : splitChild? row27785Orientation.signs box27785_7_gram22_run0 0 0 3 4 (95769567130437) false = box27785_7_gram22_left := by decide +kernel

private def box27785_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram22_run0 0 0 3 4 (95769567130437) true).map Grid.toRows)
private def box27785_7_gram22_right : Option (Grid 12) := box27785_7_gram22_rightRows.map Grid.ofRows
private theorem box27785_7_gram22_right_eq : splitChild? row27785Orientation.signs box27785_7_gram22_run0 0 0 3 4 (95769567130437) true = box27785_7_gram22_right := by decide +kernel

private def box27785_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram22_left.bind (run row27785Orientation.signs 19 0x21b6617575a454a376b2b781b28182712180827061a570a4a384b19391438143804354314031))).map Grid.toRows)
private def box27785_7_gram23_run0 : Option (Grid 12) := box27785_7_gram23_run0Rows.map Grid.ofRows
private theorem box27785_7_gram23_run0_eq : (box27785_7_gram22_left.bind (run row27785Orientation.signs 19 0x21b6617575a454a376b2b781b28182712180827061a570a4a384b19391438143804354314031)) = box27785_7_gram23_run0 := by decide +kernel

private theorem box27785_7_gram23_run : box27785_7_gram22_left.bind (run row27785Orientation.signs 19 0x21b6617575a454a376b2b781b28182712180827061a570a4a384b19391438143804354314031) = box27785_7_gram23_run0 :=
  box27785_7_gram23_run0_eq

def box27785_7_gram23 : Tree 12 := .close 19 0x21b6617575a454a376b2b781b28182712180827061a570a4a384b19391438143804354314031
private theorem box27785_7_gram23_checked : box27785_7_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram23_run (by decide +kernel)

private def box27785_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram22_right.bind (run row27785Orientation.signs 32 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0b490ba40b240762064b742b7b27660b475a473a470a4a043b072a3b8b7a8ba84b193607242b0b4903270ba4070a4b3847384b0849143b043a043904380434031))).map Grid.toRows)
private def box27785_7_gram24_run0 : Option (Grid 12) := box27785_7_gram24_run0Rows.map Grid.ofRows
private theorem box27785_7_gram24_run0_eq : (box27785_7_gram22_right.bind (run row27785Orientation.signs 32 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0b490ba40b240762064b742b7b27660b475a473a470a4a043b072a3b8b7a8ba84b193607242b0b4903270ba4070a4b3847384b0849143b043a043904380434031)) = box27785_7_gram24_run0 := by decide +kernel

private def box27785_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram24_run0.bind (run row27785Orientation.signs 32 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0))).map Grid.toRows)
private def box27785_7_gram24_run32 : Option (Grid 12) := box27785_7_gram24_run32Rows.map Grid.ofRows
private theorem box27785_7_gram24_run32_eq : (box27785_7_gram24_run0.bind (run row27785Orientation.signs 32 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0)) = box27785_7_gram24_run32 := by decide +kernel

private def box27785_7_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram24_run32.bind (run row27785Orientation.signs 6 0x765276b175617620b7a861b7))).map Grid.toRows)
private def box27785_7_gram24_run64 : Option (Grid 12) := box27785_7_gram24_run64Rows.map Grid.ofRows
private theorem box27785_7_gram24_run64_eq : (box27785_7_gram24_run32.bind (run row27785Orientation.signs 6 0x765276b175617620b7a861b7)) = box27785_7_gram24_run64 := by decide +kernel

private theorem box27785_7_gram24_run : box27785_7_gram22_right.bind (run row27785Orientation.signs 70 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0b490ba40b240762064b742b7b27660b475a473a470a4a043b072a3b8b7a8ba84b193607242b0b4903270ba4070a4b3847384b0849143b043a043904380434031) = box27785_7_gram24_run64 :=
  run_from_eq row27785Orientation.signs 32 38 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0b490ba40b240762064b742b7b27660b475a473a470a4a043b072a3b8b7a8ba84b193607242b0b4903270ba4070a4b3847384b0849143b043a043904380434031 box27785_7_gram24_run0_eq (run_from_eq row27785Orientation.signs 32 6 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0 box27785_7_gram24_run32_eq (box27785_7_gram24_run64_eq))

def box27785_7_gram24 : Tree 12 := .close 70 0x765276b175617620b7a861b752b6617560b475a470a454a352a3a273a253a0437532b571b490ba40b24032407620a3b8b7a864b742b775b652b6b27661a560b4a2735273b0726072b54142b0b490ba40b240762064b742b7b27660b475a473a470a4a043b072a3b8b7a8ba84b193607242b0b4903270ba4070a4b3847384b0849143b043a043904380434031
private theorem box27785_7_gram24_checked : box27785_7_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram24_run (by decide +kernel)

def box27785_7_gram22 : Tree 12 := .split 4 0x71a4a784b184a184 3 4 (95769567130437) box27785_7_gram23 box27785_7_gram24
private theorem box27785_7_gram22_checked : box27785_7_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram22_run box27785_7_gram22_left_eq box27785_7_gram22_right_eq box27785_7_gram23_checked box27785_7_gram24_checked

def box27785_7_gram20 : Tree 12 := .split 13 0xa043a051b0435043a18454a3b493b193a1939143904354314031 4 8 (-96846743170692) box27785_7_gram21 box27785_7_gram22
private theorem box27785_7_gram20_checked : box27785_7_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram20_run box27785_7_gram20_left_eq box27785_7_gram20_right_eq box27785_7_gram21_checked box27785_7_gram22_checked

private def box27785_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram19_right.bind (run row27785Orientation.signs 16 0xa041b490a184b193b083ba73a19797b4b38473849143b043a043904380434031))).map Grid.toRows)
private def box27785_7_gram25_run0 : Option (Grid 12) := box27785_7_gram25_run0Rows.map Grid.ofRows
private theorem box27785_7_gram25_run0_eq : (box27785_7_gram19_right.bind (run row27785Orientation.signs 16 0xa041b490a184b193b083ba73a19797b4b38473849143b043a043904380434031)) = box27785_7_gram25_run0 := by decide +kernel

private theorem box27785_7_gram25_run : box27785_7_gram19_right.bind (run row27785Orientation.signs 16 0xa041b490a184b193b083ba73a19797b4b38473849143b043a043904380434031) = box27785_7_gram25_run0 :=
  box27785_7_gram25_run0_eq

private def box27785_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram25_run0 0 0 4 8 (-96846743170692) false).map Grid.toRows)
private def box27785_7_gram25_left : Option (Grid 12) := box27785_7_gram25_leftRows.map Grid.ofRows
private theorem box27785_7_gram25_left_eq : splitChild? row27785Orientation.signs box27785_7_gram25_run0 0 0 4 8 (-96846743170692) false = box27785_7_gram25_left := by decide +kernel

private def box27785_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram25_run0 0 0 4 8 (-96846743170692) true).map Grid.toRows)
private def box27785_7_gram25_right : Option (Grid 12) := box27785_7_gram25_rightRows.map Grid.ofRows
private theorem box27785_7_gram25_right_eq : splitChild? row27785Orientation.signs box27785_7_gram25_run0 0 0 4 8 (-96846743170692) true = box27785_7_gram25_right := by decide +kernel

private def box27785_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram25_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b5415431b240324043b9a3b8b7a842b752b6b276739497847384ba7498b397a354a352a3b493b193a27398439143b043b5714031b270327043b9a3b873b8b7a875a471a470a4ba84a784b3847384a184b084a0848043))).map Grid.toRows)
private def box27785_7_gram26_run0 : Option (Grid 12) := box27785_7_gram26_run0Rows.map Grid.ofRows
private theorem box27785_7_gram26_run0_eq : (box27785_7_gram25_left.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b5627532b5415431b240324043b9a3b8b7a842b752b6b276739497847384ba7498b397a354a352a3b493b193a27398439143b043b5714031b270327043b9a3b873b8b7a875a471a470a4ba84a784b3847384a184b084a0848043)) = box27785_7_gram26_run0 := by decide +kernel

private def box27785_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram26_run0.bind (run row27785Orientation.signs 19 0xb275b26575a352a3a273a253b5627532b5415431b240324043b9a3b8b7a842b752b6b2767394))).map Grid.toRows)
private def box27785_7_gram26_run32 : Option (Grid 12) := box27785_7_gram26_run32Rows.map Grid.ofRows
private theorem box27785_7_gram26_run32_eq : (box27785_7_gram26_run0.bind (run row27785Orientation.signs 19 0xb275b26575a352a3a273a253b5627532b5415431b240324043b9a3b8b7a842b752b6b2767394)) = box27785_7_gram26_run32 := by decide +kernel

private theorem box27785_7_gram26_run : box27785_7_gram25_left.bind (run row27785Orientation.signs 51 0xb275b26575a352a3a273a253b5627532b5415431b240324043b9a3b8b7a842b752b6b276739497847384ba7498b397a354a352a3b493b193a27398439143b043b5714031b270327043b9a3b873b8b7a875a471a470a4ba84a784b3847384a184b084a0848043) = box27785_7_gram26_run32 :=
  run_from_eq row27785Orientation.signs 32 19 0xb275b26575a352a3a273a253b5627532b5415431b240324043b9a3b8b7a842b752b6b276739497847384ba7498b397a354a352a3b493b193a27398439143b043b5714031b270327043b9a3b873b8b7a875a471a470a4ba84a784b3847384a184b084a0848043 box27785_7_gram26_run0_eq (box27785_7_gram26_run32_eq)

def box27785_7_gram26 : Tree 12 := .close 51 0xb275b26575a352a3a273a253b5627532b5415431b240324043b9a3b8b7a842b752b6b276739497847384ba7498b397a354a352a3b493b193a27398439143b043b5714031b270327043b9a3b873b8b7a875a471a470a4ba84a784b3847384a184b084a0848043
private theorem box27785_7_gram26_checked : box27785_7_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram26_run (by decide +kernel)

private def box27785_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram25_right.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a27373523240213042b7428752b6b26552a3a273a253b571b271827132a0213052b6a2737532b571b27132a0213052b6a273a2537532b27132a0213052b652a3a273b27132a02130a27332a0a273b57132a075a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084))).map Grid.toRows)
private def box27785_7_gram27_run0 : Option (Grid 12) := box27785_7_gram27_run0Rows.map Grid.ofRows
private theorem box27785_7_gram27_run0_eq : (box27785_7_gram25_right.bind (run row27785Orientation.signs 32 0x21b721a5b26552a3a27373523240213042b7428752b6b26552a3a273a253b571b271827132a0213052b6a2737532b571b27132a0213052b6a273a2537532b27132a0213052b652a3a273b27132a02130a27332a0a273b57132a075a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084)) = box27785_7_gram27_run0 := by decide +kernel

private def box27785_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram27_run0.bind (run row27785Orientation.signs 27 0x21b721a5b26552a3a27373523240213042b7428752b6b26552a3a273a253b571b271827132a0213052b6a2737532b571b27132a02130))).map Grid.toRows)
private def box27785_7_gram27_run32 : Option (Grid 12) := box27785_7_gram27_run32Rows.map Grid.ofRows
private theorem box27785_7_gram27_run32_eq : (box27785_7_gram27_run0.bind (run row27785Orientation.signs 27 0x21b721a5b26552a3a27373523240213042b7428752b6b26552a3a273a253b571b271827132a0213052b6a2737532b571b27132a02130)) = box27785_7_gram27_run32 := by decide +kernel

private theorem box27785_7_gram27_run : box27785_7_gram25_right.bind (run row27785Orientation.signs 59 0x21b721a5b26552a3a27373523240213042b7428752b6b26552a3a273a253b571b271827132a0213052b6a2737532b571b27132a0213052b6a273a2537532b27132a0213052b652a3a273b27132a02130a27332a0a273b57132a075a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084) = box27785_7_gram27_run32 :=
  run_from_eq row27785Orientation.signs 32 27 0x21b721a5b26552a3a27373523240213042b7428752b6b26552a3a273a253b571b271827132a0213052b6a2737532b571b27132a0213052b6a273a2537532b27132a0213052b652a3a273b27132a02130a27332a0a273b57132a075a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084 box27785_7_gram27_run0_eq (box27785_7_gram27_run32_eq)

def box27785_7_gram27 : Tree 12 := .close 59 0x21b721a5b26552a3a27373523240213042b7428752b6b26552a3a273a253b571b271827132a0213052b6a2737532b571b27132a0213052b6a273a2537532b27132a0213052b652a3a273b27132a02130a27332a0a273b57132a075a3a2733270a3b8b7a8a28775a471a470a4ba84a7847384a184a084
private theorem box27785_7_gram27_checked : box27785_7_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram27_run (by decide +kernel)

def box27785_7_gram25 : Tree 12 := .split 16 0xa041b490a184b193b083ba73a19797b4b38473849143b043a043904380434031 4 8 (-96846743170692) box27785_7_gram26 box27785_7_gram27
private theorem box27785_7_gram25_checked : box27785_7_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram25_run box27785_7_gram25_left_eq box27785_7_gram25_right_eq box27785_7_gram26_checked box27785_7_gram27_checked

def box27785_7_gram19 : Tree 12 := .split 6 0xa784b384b0838043b4816481 3 4 (105720512636041) box27785_7_gram20 box27785_7_gram25
theorem box27785_7_gram19_checked : box27785_7_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram19_run box27785_7_gram19_left_eq box27785_7_gram19_right_eq box27785_7_gram20_checked box27785_7_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2031_right.bind (run row27686Orientation.signs 2 0x327075a1))).map Grid.toRows)
private def box27686_30_gram2041_run0 : Option (Grid 12) := box27686_30_gram2041_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2041_run0_eq : (box27686_30_gram2031_right.bind (run row27686Orientation.signs 2 0x327075a1)) = box27686_30_gram2041_run0 := by decide +kernel

private theorem box27686_30_gram2041_run : box27686_30_gram2031_right.bind (run row27686Orientation.signs 2 0x327075a1) = box27686_30_gram2041_run0 :=
  box27686_30_gram2041_run0_eq

private def box27686_30_gram2041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2041_run0 0 0 3 7 (109795548201526) false).map Grid.toRows)
private def box27686_30_gram2041_left : Option (Grid 12) := box27686_30_gram2041_leftRows.map Grid.ofRows
private theorem box27686_30_gram2041_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2041_run0 0 0 3 7 (109795548201526) false = box27686_30_gram2041_left := by decide +kernel

private def box27686_30_gram2041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2041_run0 0 0 3 7 (109795548201526) true).map Grid.toRows)
private def box27686_30_gram2041_right : Option (Grid 12) := box27686_30_gram2041_rightRows.map Grid.ofRows
private theorem box27686_30_gram2041_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2041_run0 0 0 3 7 (109795548201526) true = box27686_30_gram2041_right := by decide +kernel

private def box27686_30_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2041_left.bind (run row27686Orientation.signs 8 0x76536372327021735073765363727031))).map Grid.toRows)
private def box27686_30_gram2042_run0 : Option (Grid 12) := box27686_30_gram2042_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2042_run0_eq : (box27686_30_gram2041_left.bind (run row27686Orientation.signs 8 0x76536372327021735073765363727031)) = box27686_30_gram2042_run0 := by decide +kernel

private theorem box27686_30_gram2042_run : box27686_30_gram2041_left.bind (run row27686Orientation.signs 8 0x76536372327021735073765363727031) = box27686_30_gram2042_run0 :=
  box27686_30_gram2042_run0_eq

private def box27686_30_gram2042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2042_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram2042_left : Option (Grid 12) := box27686_30_gram2042_leftRows.map Grid.ofRows
private theorem box27686_30_gram2042_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2042_run0 0 0 1 10 (91626854615041) false = box27686_30_gram2042_left := by decide +kernel

private def box27686_30_gram2042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2042_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram2042_right : Option (Grid 12) := box27686_30_gram2042_rightRows.map Grid.ofRows
private theorem box27686_30_gram2042_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2042_run0 0 0 1 10 (91626854615041) true = box27686_30_gram2042_right := by decide +kernel

private def box27686_30_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2042_left.bind (run row27686Orientation.signs 19 0x4051503121a061758173765363725371a27121a0a0737653637287a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2043_run0 : Option (Grid 12) := box27686_30_gram2043_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2043_run0_eq : (box27686_30_gram2042_left.bind (run row27686Orientation.signs 19 0x4051503121a061758173765363725371a27121a0a0737653637287a175a154a1a471a371a271)) = box27686_30_gram2043_run0 := by decide +kernel

private theorem box27686_30_gram2043_run : box27686_30_gram2042_left.bind (run row27686Orientation.signs 19 0x4051503121a061758173765363725371a27121a0a0737653637287a175a154a1a471a371a271) = box27686_30_gram2043_run0 :=
  box27686_30_gram2043_run0_eq

private def box27686_30_gram2043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2043_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2043_left : Option (Grid 12) := box27686_30_gram2043_leftRows.map Grid.ofRows
private theorem box27686_30_gram2043_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2043_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2043_left := by decide +kernel

private def box27686_30_gram2043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2043_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2043_right : Option (Grid 12) := box27686_30_gram2043_rightRows.map Grid.ofRows
private theorem box27686_30_gram2043_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2043_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2043_right := by decide +kernel

private def box27686_30_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2043_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a0983043a7617581736173a073807391436372a072763287a175a154a1a4715471a37163714371a27132717031))).map Grid.toRows)
private def box27686_30_gram2044_run0 : Option (Grid 12) := box27686_30_gram2044_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2044_run0_eq : (box27686_30_gram2043_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a0983043a7617581736173a073807391436372a072763287a175a154a1a4715471a37163714371a27132717031)) = box27686_30_gram2044_run0 := by decide +kernel

private def box27686_30_gram2044_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2044_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867597839753))).map Grid.toRows)
private def box27686_30_gram2044_run32 : Option (Grid 12) := box27686_30_gram2044_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2044_run32_eq : (box27686_30_gram2044_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675867597839753)) = box27686_30_gram2044_run32 := by decide +kernel

private theorem box27686_30_gram2044_run : box27686_30_gram2043_left.bind (run row27686Orientation.signs 39 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a0983043a7617581736173a073807391436372a072763287a175a154a1a4715471a37163714371a27132717031) = box27686_30_gram2044_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a0983043a7617581736173a073807391436372a072763287a175a154a1a4715471a37163714371a27132717031 box27686_30_gram2044_run0_eq (box27686_30_gram2044_run32_eq)

def box27686_30_gram2044 : Tree 12 := .close 39 0x86b996b898b69675867597839753984387a185a15371437195418541762184a021a0983043a7617581736173a073807391436372a072763287a175a154a1a4715471a37163714371a27132717031
private theorem box27686_30_gram2044_checked : box27686_30_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2043_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2044_run (by decide +kernel)

private def box27686_30_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2043_right.bind (run row27686Orientation.signs 32 0xa09898b69675a97186719571762121a096b886756175978386738573763263715371a27132a021a06370327098306175607587a3a983a0738073507391439043a072607275a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram2045_run0 : Option (Grid 12) := box27686_30_gram2045_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2045_run0_eq : (box27686_30_gram2043_right.bind (run row27686Orientation.signs 32 0xa09898b69675a97186719571762121a096b886756175978386738573763263715371a27132a021a06370327098306175607587a3a983a0738073507391439043a072607275a1a371537143717031)) = box27686_30_gram2045_run0 := by decide +kernel

private def box27686_30_gram2045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2045_run0.bind (run row27686Orientation.signs 7 0xa09898b69675a971867195717621))).map Grid.toRows)
private def box27686_30_gram2045_run32 : Option (Grid 12) := box27686_30_gram2045_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2045_run32_eq : (box27686_30_gram2045_run0.bind (run row27686Orientation.signs 7 0xa09898b69675a971867195717621)) = box27686_30_gram2045_run32 := by decide +kernel

private theorem box27686_30_gram2045_run : box27686_30_gram2043_right.bind (run row27686Orientation.signs 39 0xa09898b69675a97186719571762121a096b886756175978386738573763263715371a27132a021a06370327098306175607587a3a983a0738073507391439043a072607275a1a371537143717031) = box27686_30_gram2045_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa09898b69675a97186719571762121a096b886756175978386738573763263715371a27132a021a06370327098306175607587a3a983a0738073507391439043a072607275a1a371537143717031 box27686_30_gram2045_run0_eq (box27686_30_gram2045_run32_eq)

def box27686_30_gram2045 : Tree 12 := .close 39 0xa09898b69675a97186719571762121a096b886756175978386738573763263715371a27132a021a06370327098306175607587a3a983a0738073507391439043a072607275a1a371537143717031
private theorem box27686_30_gram2045_checked : box27686_30_gram2045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2043_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2045_run (by decide +kernel)

def box27686_30_gram2043 : Tree 12 := .split 19 0x4051503121a061758173765363725371a27121a0a0737653637287a175a154a1a471a371a271 1 7 (-35352679045231) box27686_30_gram2044 box27686_30_gram2045
private theorem box27686_30_gram2043_checked : box27686_30_gram2043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2042_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2043_run box27686_30_gram2043_left_eq box27686_30_gram2043_right_eq box27686_30_gram2044_checked box27686_30_gram2045_checked

private def box27686_30_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2042_right.bind (run row27686Orientation.signs 32 0x76536372765363727653637276536372765321a09830914390436372a2714051503121a043908173807376539043637287a154715371a271405121a043a732a78173a073765387a175a154a1a471a371a271))).map Grid.toRows)
private def box27686_30_gram2046_run0 : Option (Grid 12) := box27686_30_gram2046_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2046_run0_eq : (box27686_30_gram2042_right.bind (run row27686Orientation.signs 32 0x76536372765363727653637276536372765321a09830914390436372a2714051503121a043908173807376539043637287a154715371a271405121a043a732a78173a073765387a175a154a1a471a371a271)) = box27686_30_gram2046_run0 := by decide +kernel

private def box27686_30_gram2046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2046_run0.bind (run row27686Orientation.signs 9 0x765363727653637276536372765363727653))).map Grid.toRows)
private def box27686_30_gram2046_run32 : Option (Grid 12) := box27686_30_gram2046_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2046_run32_eq : (box27686_30_gram2046_run0.bind (run row27686Orientation.signs 9 0x765363727653637276536372765363727653)) = box27686_30_gram2046_run32 := by decide +kernel

private theorem box27686_30_gram2046_run : box27686_30_gram2042_right.bind (run row27686Orientation.signs 41 0x76536372765363727653637276536372765321a09830914390436372a2714051503121a043908173807376539043637287a154715371a271405121a043a732a78173a073765387a175a154a1a471a371a271) = box27686_30_gram2046_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x76536372765363727653637276536372765321a09830914390436372a2714051503121a043908173807376539043637287a154715371a271405121a043a732a78173a073765387a175a154a1a471a371a271 box27686_30_gram2046_run0_eq (box27686_30_gram2046_run32_eq)

private def box27686_30_gram2046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2046_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2046_left : Option (Grid 12) := box27686_30_gram2046_leftRows.map Grid.ofRows
private theorem box27686_30_gram2046_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2046_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram2046_left := by decide +kernel

private def box27686_30_gram2046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2046_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2046_right : Option (Grid 12) := box27686_30_gram2046_rightRows.map Grid.ofRows
private theorem box27686_30_gram2046_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2046_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram2046_right := by decide +kernel

private def box27686_30_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2046_left.bind (run row27686Orientation.signs 32 0x856252a152718261862121a086b996b89675617597838673857382738173975398436352763252a1637153714371a2715271954184a032a021a06370327043a76175607587a3a0738073507376536372a072607287a175a154a1a4715471a3715371a27132717031))).map Grid.toRows)
private def box27686_30_gram2047_run0 : Option (Grid 12) := box27686_30_gram2047_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2047_run0_eq : (box27686_30_gram2046_left.bind (run row27686Orientation.signs 32 0x856252a152718261862121a086b996b89675617597838673857382738173975398436352763252a1637153714371a2715271954184a032a021a06370327043a76175607587a3a0738073507376536372a072607287a175a154a1a4715471a3715371a27132717031)) = box27686_30_gram2047_run0 := by decide +kernel

private def box27686_30_gram2047_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2047_run0.bind (run row27686Orientation.signs 20 0x856252a152718261862121a086b996b89675617597838673857382738173975398436352763252a1))).map Grid.toRows)
private def box27686_30_gram2047_run32 : Option (Grid 12) := box27686_30_gram2047_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2047_run32_eq : (box27686_30_gram2047_run0.bind (run row27686Orientation.signs 20 0x856252a152718261862121a086b996b89675617597838673857382738173975398436352763252a1)) = box27686_30_gram2047_run32 := by decide +kernel

private theorem box27686_30_gram2047_run : box27686_30_gram2046_left.bind (run row27686Orientation.signs 52 0x856252a152718261862121a086b996b89675617597838673857382738173975398436352763252a1637153714371a2715271954184a032a021a06370327043a76175607587a3a0738073507376536372a072607287a175a154a1a4715471a3715371a27132717031) = box27686_30_gram2047_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x856252a152718261862121a086b996b89675617597838673857382738173975398436352763252a1637153714371a2715271954184a032a021a06370327043a76175607587a3a0738073507376536372a072607287a175a154a1a4715471a3715371a27132717031 box27686_30_gram2047_run0_eq (box27686_30_gram2047_run32_eq)

def box27686_30_gram2047 : Tree 12 := .close 52 0x856252a152718261862121a086b996b89675617597838673857382738173975398436352763252a1637153714371a2715271954184a032a021a06370327043a76175607587a3a0738073507376536372a072607287a175a154a1a4715471a3715371a27132717031
private theorem box27686_30_gram2047_checked : box27686_30_gram2047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2046_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2047_run (by decide +kernel)

private def box27686_30_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2046_right.bind (run row27686Orientation.signs 32 0x819798b696759783867195719741762121a0983086b996b896758675617598a39783867385738173807391437632a971957163715371a271974121a043906370327032a76175607587a3a9839783a07350737653914390436372a072607287a175a1a37153714371a2717031))).map Grid.toRows)
private def box27686_30_gram2048_run0 : Option (Grid 12) := box27686_30_gram2048_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2048_run0_eq : (box27686_30_gram2046_right.bind (run row27686Orientation.signs 32 0x819798b696759783867195719741762121a0983086b996b896758675617598a39783867385738173807391437632a971957163715371a271974121a043906370327032a76175607587a3a9839783a07350737653914390436372a072607287a175a1a37153714371a2717031)) = box27686_30_gram2048_run0 := by decide +kernel

private def box27686_30_gram2048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2048_run0.bind (run row27686Orientation.signs 22 0x819798b696759783867195719741762121a0983086b996b896758675617598a3978386738573817380739143))).map Grid.toRows)
private def box27686_30_gram2048_run32 : Option (Grid 12) := box27686_30_gram2048_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2048_run32_eq : (box27686_30_gram2048_run0.bind (run row27686Orientation.signs 22 0x819798b696759783867195719741762121a0983086b996b896758675617598a3978386738573817380739143)) = box27686_30_gram2048_run32 := by decide +kernel

private theorem box27686_30_gram2048_run : box27686_30_gram2046_right.bind (run row27686Orientation.signs 54 0x819798b696759783867195719741762121a0983086b996b896758675617598a39783867385738173807391437632a971957163715371a271974121a043906370327032a76175607587a3a9839783a07350737653914390436372a072607287a175a1a37153714371a2717031) = box27686_30_gram2048_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x819798b696759783867195719741762121a0983086b996b896758675617598a39783867385738173807391437632a971957163715371a271974121a043906370327032a76175607587a3a9839783a07350737653914390436372a072607287a175a1a37153714371a2717031 box27686_30_gram2048_run0_eq (box27686_30_gram2048_run32_eq)

def box27686_30_gram2048 : Tree 12 := .close 54 0x819798b696759783867195719741762121a0983086b996b896758675617598a39783867385738173807391437632a971957163715371a271974121a043906370327032a76175607587a3a9839783a07350737653914390436372a072607287a175a1a37153714371a2717031
private theorem box27686_30_gram2048_checked : box27686_30_gram2048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2046_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2048_run (by decide +kernel)

def box27686_30_gram2046 : Tree 12 := .split 41 0x76536372765363727653637276536372765321a09830914390436372a2714051503121a043908173807376539043637287a154715371a271405121a043a732a78173a073765387a175a154a1a471a371a271 1 7 (-35352679045231) box27686_30_gram2047 box27686_30_gram2048
private theorem box27686_30_gram2046_checked : box27686_30_gram2046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2042_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2046_run box27686_30_gram2046_left_eq box27686_30_gram2046_right_eq box27686_30_gram2047_checked box27686_30_gram2048_checked

def box27686_30_gram2042 : Tree 12 := .split 8 0x76536372327021735073765363727031 1 10 (91626854615041) box27686_30_gram2043 box27686_30_gram2046
private theorem box27686_30_gram2042_checked : box27686_30_gram2042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2041_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2042_run box27686_30_gram2042_left_eq box27686_30_gram2042_right_eq box27686_30_gram2043_checked box27686_30_gram2046_checked

private def box27686_30_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2041_right.bind (run row27686Orientation.signs 8 0xa27132702173a073a0726072a3717031))).map Grid.toRows)
private def box27686_30_gram2049_run0 : Option (Grid 12) := box27686_30_gram2049_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2049_run0_eq : (box27686_30_gram2041_right.bind (run row27686Orientation.signs 8 0xa27132702173a073a0726072a3717031)) = box27686_30_gram2049_run0 := by decide +kernel

private theorem box27686_30_gram2049_run : box27686_30_gram2041_right.bind (run row27686Orientation.signs 8 0xa27132702173a073a0726072a3717031) = box27686_30_gram2049_run0 :=
  box27686_30_gram2049_run0_eq

private def box27686_30_gram2049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2049_run0 0 0 1 10 (91626854615041) false).map Grid.toRows)
private def box27686_30_gram2049_left : Option (Grid 12) := box27686_30_gram2049_leftRows.map Grid.ofRows
private theorem box27686_30_gram2049_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2049_run0 0 0 1 10 (91626854615041) false = box27686_30_gram2049_left := by decide +kernel

private def box27686_30_gram2049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2049_run0 0 0 1 10 (91626854615041) true).map Grid.toRows)
private def box27686_30_gram2049_right : Option (Grid 12) := box27686_30_gram2049_rightRows.map Grid.ofRows
private theorem box27686_30_gram2049_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2049_run0 0 0 1 10 (91626854615041) true = box27686_30_gram2049_right := by decide +kernel

private def box27686_30_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2049_left.bind (run row27686Orientation.signs 32 0x765363707653637060436453914363716370b398617576536370983076536043615252a121a04390637080737653a2715271403121a0637076539043604387a14390637081737653645390436472637287a142a1547163715371a2714031602121a043a76175a0737653637275a154a1a471a371a27121a0))).map Grid.toRows)
private def box27686_30_gram2050_run0 : Option (Grid 12) := box27686_30_gram2050_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2050_run0_eq : (box27686_30_gram2049_left.bind (run row27686Orientation.signs 32 0x765363707653637060436453914363716370b398617576536370983076536043615252a121a04390637080737653a2715271403121a0637076539043604387a14390637081737653645390436472637287a142a1547163715371a2714031602121a043a76175a0737653637275a154a1a471a371a27121a0)) = box27686_30_gram2050_run0 := by decide +kernel

private def box27686_30_gram2050_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2050_run0.bind (run row27686Orientation.signs 28 0x765363707653637060436453914363716370b398617576536370983076536043615252a121a04390637080737653a2715271403121a06370))).map Grid.toRows)
private def box27686_30_gram2050_run32 : Option (Grid 12) := box27686_30_gram2050_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2050_run32_eq : (box27686_30_gram2050_run0.bind (run row27686Orientation.signs 28 0x765363707653637060436453914363716370b398617576536370983076536043615252a121a04390637080737653a2715271403121a06370)) = box27686_30_gram2050_run32 := by decide +kernel

private theorem box27686_30_gram2050_run : box27686_30_gram2049_left.bind (run row27686Orientation.signs 60 0x765363707653637060436453914363716370b398617576536370983076536043615252a121a04390637080737653a2715271403121a0637076539043604387a14390637081737653645390436472637287a142a1547163715371a2714031602121a043a76175a0737653637275a154a1a471a371a27121a0) = box27686_30_gram2050_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x765363707653637060436453914363716370b398617576536370983076536043615252a121a04390637080737653a2715271403121a0637076539043604387a14390637081737653645390436472637287a142a1547163715371a2714031602121a043a76175a0737653637275a154a1a471a371a27121a0 box27686_30_gram2050_run0_eq (box27686_30_gram2050_run32_eq)

private def box27686_30_gram2050_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2050_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2050_left : Option (Grid 12) := box27686_30_gram2050_leftRows.map Grid.ofRows
private theorem box27686_30_gram2050_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2050_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram2050_left := by decide +kernel

private def box27686_30_gram2050_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2050_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2050_right : Option (Grid 12) := box27686_30_gram2050_rightRows.map Grid.ofRows
private theorem box27686_30_gram2050_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2050_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram2050_right := by decide +kernel

private def box27686_30_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2050_left.bind (run row27686Orientation.signs 32 0x409898b686a5a6759675978385a19541854197314031a621762184a021a0849096b843a7617586738173a0738073a0726352763287a175a154a1a4715471a3716371a271527132717031))).map Grid.toRows)
private def box27686_30_gram2051_run0 : Option (Grid 12) := box27686_30_gram2051_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2051_run0_eq : (box27686_30_gram2050_left.bind (run row27686Orientation.signs 32 0x409898b686a5a6759675978385a19541854197314031a621762184a021a0849096b843a7617586738173a0738073a0726352763287a175a154a1a4715471a3716371a271527132717031)) = box27686_30_gram2051_run0 := by decide +kernel

private def box27686_30_gram2051_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2051_run0.bind (run row27686Orientation.signs 5 0x409898b686a5a6759675))).map Grid.toRows)
private def box27686_30_gram2051_run32 : Option (Grid 12) := box27686_30_gram2051_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2051_run32_eq : (box27686_30_gram2051_run0.bind (run row27686Orientation.signs 5 0x409898b686a5a6759675)) = box27686_30_gram2051_run32 := by decide +kernel

private theorem box27686_30_gram2051_run : box27686_30_gram2050_left.bind (run row27686Orientation.signs 37 0x409898b686a5a6759675978385a19541854197314031a621762184a021a0849096b843a7617586738173a0738073a0726352763287a175a154a1a4715471a3716371a271527132717031) = box27686_30_gram2051_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b686a5a6759675978385a19541854197314031a621762184a021a0849096b843a7617586738173a0738073a0726352763287a175a154a1a4715471a3716371a271527132717031 box27686_30_gram2051_run0_eq (box27686_30_gram2051_run32_eq)

def box27686_30_gram2051 : Tree 12 := .close 37 0x409898b686a5a6759675978385a19541854197314031a621762184a021a0849096b843a7617586738173a0738073a0726352763287a175a154a1a4715471a3716371a271527132717031
private theorem box27686_30_gram2051_checked : box27686_30_gram2051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2050_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2051_run (by decide +kernel)

private def box27686_30_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2050_right.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17686a5a67596756175b79285a1b781a67195719731762192a021a0a940983096b8b197b175617587a3b7934093a983867385738173a0738073914390436372a07275a1a3714371a2719741973170317621))).map Grid.toRows)
private def box27686_30_gram2052_run0 : Option (Grid 12) := box27686_30_gram2052_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2052_run0_eq : (box27686_30_gram2050_right.bind (run row27686Orientation.signs 32 0x31b991b8b398b198b19798b6b17686a5a67596756175b79285a1b781a67195719731762192a021a0a940983096b8b197b175617587a3b7934093a983867385738173a0738073914390436372a07275a1a3714371a2719741973170317621)) = box27686_30_gram2052_run0 := by decide +kernel

private def box27686_30_gram2052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2052_run0.bind (run row27686Orientation.signs 15 0x31b991b8b398b198b19798b6b17686a5a67596756175b79285a1b781a671))).map Grid.toRows)
private def box27686_30_gram2052_run32 : Option (Grid 12) := box27686_30_gram2052_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2052_run32_eq : (box27686_30_gram2052_run0.bind (run row27686Orientation.signs 15 0x31b991b8b398b198b19798b6b17686a5a67596756175b79285a1b781a671)) = box27686_30_gram2052_run32 := by decide +kernel

private theorem box27686_30_gram2052_run : box27686_30_gram2050_right.bind (run row27686Orientation.signs 47 0x31b991b8b398b198b19798b6b17686a5a67596756175b79285a1b781a67195719731762192a021a0a940983096b8b197b175617587a3b7934093a983867385738173a0738073914390436372a07275a1a3714371a2719741973170317621) = box27686_30_gram2052_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x31b991b8b398b198b19798b6b17686a5a67596756175b79285a1b781a67195719731762192a021a0a940983096b8b197b175617587a3b7934093a983867385738173a0738073914390436372a07275a1a3714371a2719741973170317621 box27686_30_gram2052_run0_eq (box27686_30_gram2052_run32_eq)

def box27686_30_gram2052 : Tree 12 := .close 47 0x31b991b8b398b198b19798b6b17686a5a67596756175b79285a1b781a67195719731762192a021a0a940983096b8b197b175617587a3b7934093a983867385738173a0738073914390436372a07275a1a3714371a2719741973170317621
private theorem box27686_30_gram2052_checked : box27686_30_gram2052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2050_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2052_run (by decide +kernel)

def box27686_30_gram2050 : Tree 12 := .split 60 0x765363707653637060436453914363716370b398617576536370983076536043615252a121a04390637080737653a2715271403121a0637076539043604387a14390637081737653645390436472637287a142a1547163715371a2714031602121a043a76175a0737653637275a154a1a471a371a27121a0 1 7 (-35352679045231) box27686_30_gram2051 box27686_30_gram2052
private theorem box27686_30_gram2050_checked : box27686_30_gram2050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2049_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2050_run box27686_30_gram2050_left_eq box27686_30_gram2050_right_eq box27686_30_gram2051_checked box27686_30_gram2052_checked

private def box27686_30_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2049_right.bind (run row27686Orientation.signs 32 0x76534390983090436372615252a15271403121a0617576536372a27121a080737653637285a185738173765363725371a27121a043a732a7a0737653637287a175a1a471a371))).map Grid.toRows)
private def box27686_30_gram2053_run0 : Option (Grid 12) := box27686_30_gram2053_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2053_run0_eq : (box27686_30_gram2049_right.bind (run row27686Orientation.signs 32 0x76534390983090436372615252a15271403121a0617576536372a27121a080737653637285a185738173765363725371a27121a043a732a7a0737653637287a175a1a471a371)) = box27686_30_gram2053_run0 := by decide +kernel

private def box27686_30_gram2053_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2053_run0.bind (run row27686Orientation.signs 3 0x765343909830))).map Grid.toRows)
private def box27686_30_gram2053_run32 : Option (Grid 12) := box27686_30_gram2053_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2053_run32_eq : (box27686_30_gram2053_run0.bind (run row27686Orientation.signs 3 0x765343909830)) = box27686_30_gram2053_run32 := by decide +kernel

private theorem box27686_30_gram2053_run : box27686_30_gram2049_right.bind (run row27686Orientation.signs 35 0x76534390983090436372615252a15271403121a0617576536372a27121a080737653637285a185738173765363725371a27121a043a732a7a0737653637287a175a1a471a371) = box27686_30_gram2053_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x76534390983090436372615252a15271403121a0617576536372a27121a080737653637285a185738173765363725371a27121a043a732a7a0737653637287a175a1a471a371 box27686_30_gram2053_run0_eq (box27686_30_gram2053_run32_eq)

private def box27686_30_gram2053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2053_run32 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2053_left : Option (Grid 12) := box27686_30_gram2053_leftRows.map Grid.ofRows
private theorem box27686_30_gram2053_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2053_run32 0 0 1 7 (-35352679045231) false = box27686_30_gram2053_left := by decide +kernel

private def box27686_30_gram2053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2053_run32 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2053_right : Option (Grid 12) := box27686_30_gram2053_rightRows.map Grid.ofRows
private theorem box27686_30_gram2053_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2053_run32 0 0 1 7 (-35352679045231) true = box27686_30_gram2053_right := by decide +kernel

private def box27686_30_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2053_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b996b8967586756175978360739753984363715371a271954185418621762184a082a021a043a761a5a6758173a0738073a6539143a0726072635287a175a1a4715471a37153714371a271527132717031))).map Grid.toRows)
private def box27686_30_gram2054_run0 : Option (Grid 12) := box27686_30_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2054_run0_eq : (box27686_30_gram2053_left.bind (run row27686Orientation.signs 32 0x762121a07680618086b996b8967586756175978360739753984363715371a271954185418621762184a082a021a043a761a5a6758173a0738073a6539143a0726072635287a175a1a4715471a37153714371a271527132717031)) = box27686_30_gram2054_run0 := by decide +kernel

private def box27686_30_gram2054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2054_run0.bind (run row27686Orientation.signs 13 0x762121a07680618086b996b89675867561759783607397539843))).map Grid.toRows)
private def box27686_30_gram2054_run32 : Option (Grid 12) := box27686_30_gram2054_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2054_run32_eq : (box27686_30_gram2054_run0.bind (run row27686Orientation.signs 13 0x762121a07680618086b996b89675867561759783607397539843)) = box27686_30_gram2054_run32 := by decide +kernel

private theorem box27686_30_gram2054_run : box27686_30_gram2053_left.bind (run row27686Orientation.signs 45 0x762121a07680618086b996b8967586756175978360739753984363715371a271954185418621762184a082a021a043a761a5a6758173a0738073a6539143a0726072635287a175a1a4715471a37153714371a271527132717031) = box27686_30_gram2054_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x762121a07680618086b996b8967586756175978360739753984363715371a271954185418621762184a082a021a043a761a5a6758173a0738073a6539143a0726072635287a175a1a4715471a37153714371a271527132717031 box27686_30_gram2054_run0_eq (box27686_30_gram2054_run32_eq)

def box27686_30_gram2054 : Tree 12 := .close 45 0x762121a07680618086b996b8967586756175978360739753984363715371a271954185418621762184a082a021a043a761a5a6758173a0738073a6539143a0726072635287a175a1a4715471a37153714371a271527132717031
private theorem box27686_30_gram2054_checked : box27686_30_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2053_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2054_run (by decide +kernel)

private def box27686_30_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2053_right.bind (run row27686Orientation.signs 32 0xa09898b696759043a9718671957197419731762121a0983096b88675617587a3a98386738573a07380739143a07287a175a1a371637153714371a27170317621))).map Grid.toRows)
private def box27686_30_gram2055_run0 : Option (Grid 12) := box27686_30_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2055_run0_eq : (box27686_30_gram2053_right.bind (run row27686Orientation.signs 32 0xa09898b696759043a9718671957197419731762121a0983096b88675617587a3a98386738573a07380739143a07287a175a1a371637153714371a27170317621)) = box27686_30_gram2055_run0 := by decide +kernel

private theorem box27686_30_gram2055_run : box27686_30_gram2053_right.bind (run row27686Orientation.signs 32 0xa09898b696759043a9718671957197419731762121a0983096b88675617587a3a98386738573a07380739143a07287a175a1a371637153714371a27170317621) = box27686_30_gram2055_run0 :=
  box27686_30_gram2055_run0_eq

def box27686_30_gram2055 : Tree 12 := .close 32 0xa09898b696759043a9718671957197419731762121a0983096b88675617587a3a98386738573a07380739143a07287a175a1a371637153714371a27170317621
private theorem box27686_30_gram2055_checked : box27686_30_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2053_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2055_run (by decide +kernel)

def box27686_30_gram2053 : Tree 12 := .split 35 0x76534390983090436372615252a15271403121a0617576536372a27121a080737653637285a185738173765363725371a27121a043a732a7a0737653637287a175a1a471a371 1 7 (-35352679045231) box27686_30_gram2054 box27686_30_gram2055
private theorem box27686_30_gram2053_checked : box27686_30_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2049_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2053_run box27686_30_gram2053_left_eq box27686_30_gram2053_right_eq box27686_30_gram2054_checked box27686_30_gram2055_checked

def box27686_30_gram2049 : Tree 12 := .split 8 0xa27132702173a073a0726072a3717031 1 10 (91626854615041) box27686_30_gram2050 box27686_30_gram2053
private theorem box27686_30_gram2049_checked : box27686_30_gram2049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2041_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2049_run box27686_30_gram2049_left_eq box27686_30_gram2049_right_eq box27686_30_gram2050_checked box27686_30_gram2053_checked

def box27686_30_gram2041 : Tree 12 := .split 2 0x327075a1 3 7 (109795548201526) box27686_30_gram2042 box27686_30_gram2049
theorem box27686_30_gram2041_checked : box27686_30_gram2041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2031_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2041_run box27686_30_gram2041_left_eq box27686_30_gram2041_right_eq box27686_30_gram2042_checked box27686_30_gram2049_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

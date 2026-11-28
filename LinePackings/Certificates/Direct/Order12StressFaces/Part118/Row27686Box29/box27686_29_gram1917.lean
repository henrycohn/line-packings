module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1907_right.bind (run row27686Orientation.signs 5 0x9830807387a175a17031))).map Grid.toRows)
private def box27686_29_gram1917_run0 : Option (Grid 12) := box27686_29_gram1917_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1917_run0_eq : (box27686_29_gram1907_right.bind (run row27686Orientation.signs 5 0x9830807387a175a17031)) = box27686_29_gram1917_run0 := by decide +kernel

private theorem box27686_29_gram1917_run : box27686_29_gram1907_right.bind (run row27686Orientation.signs 5 0x9830807387a175a17031) = box27686_29_gram1917_run0 :=
  box27686_29_gram1917_run0_eq

private def box27686_29_gram1917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1917_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram1917_left : Option (Grid 12) := box27686_29_gram1917_leftRows.map Grid.ofRows
private theorem box27686_29_gram1917_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1917_run0 0 0 3 7 (109482124463586) false = box27686_29_gram1917_left := by decide +kernel

private def box27686_29_gram1917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1917_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram1917_right : Option (Grid 12) := box27686_29_gram1917_rightRows.map Grid.ofRows
private theorem box27686_29_gram1917_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1917_run0 0 0 3 7 (109482124463586) true = box27686_29_gram1917_right := by decide +kernel

private def box27686_29_gram1918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1917_left.bind (run row27686Orientation.signs 10 0x7653217363723270507376536372607270313270))).map Grid.toRows)
private def box27686_29_gram1918_run0 : Option (Grid 12) := box27686_29_gram1918_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1918_run0_eq : (box27686_29_gram1917_left.bind (run row27686Orientation.signs 10 0x7653217363723270507376536372607270313270)) = box27686_29_gram1918_run0 := by decide +kernel

private theorem box27686_29_gram1918_run : box27686_29_gram1917_left.bind (run row27686Orientation.signs 10 0x7653217363723270507376536372607270313270) = box27686_29_gram1918_run0 :=
  box27686_29_gram1918_run0_eq

private def box27686_29_gram1918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1918_run0 0 0 1 10 (91202914284630) false).map Grid.toRows)
private def box27686_29_gram1918_left : Option (Grid 12) := box27686_29_gram1918_leftRows.map Grid.ofRows
private theorem box27686_29_gram1918_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1918_run0 0 0 1 10 (91202914284630) false = box27686_29_gram1918_left := by decide +kernel

private def box27686_29_gram1918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1918_run0 0 0 1 10 (91202914284630) true).map Grid.toRows)
private def box27686_29_gram1918_right : Option (Grid 12) := box27686_29_gram1918_rightRows.map Grid.ofRows
private theorem box27686_29_gram1918_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1918_run0 0 0 1 10 (91202914284630) true = box27686_29_gram1918_right := by decide +kernel

private def box27686_29_gram1919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1918_left.bind (run row27686Orientation.signs 24 0x7653637076536370617576536370765391434051503121a05371a27143a7a9838173a073637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1919_run0 : Option (Grid 12) := box27686_29_gram1919_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1919_run0_eq : (box27686_29_gram1918_left.bind (run row27686Orientation.signs 24 0x7653637076536370617576536370765391434051503121a05371a27143a7a9838173a073637287a175a154a1a471a371)) = box27686_29_gram1919_run0 := by decide +kernel

private theorem box27686_29_gram1919_run : box27686_29_gram1918_left.bind (run row27686Orientation.signs 24 0x7653637076536370617576536370765391434051503121a05371a27143a7a9838173a073637287a175a154a1a471a371) = box27686_29_gram1919_run0 :=
  box27686_29_gram1919_run0_eq

private def box27686_29_gram1919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1919_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1919_left : Option (Grid 12) := box27686_29_gram1919_leftRows.map Grid.ofRows
private theorem box27686_29_gram1919_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1919_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1919_left := by decide +kernel

private def box27686_29_gram1919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1919_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1919_right : Option (Grid 12) := box27686_29_gram1919_rightRows.map Grid.ofRows
private theorem box27686_29_gram1919_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1919_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1919_right := by decide +kernel

private def box27686_29_gram1920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1919_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597839753984387a185a15371437195418541762184a021a096b843a7617598a3867381736173a07380736372a072763287a175a154a1a971a4715471a3716371a2713271973170316370))).map Grid.toRows)
private def box27686_29_gram1920_run0 : Option (Grid 12) := box27686_29_gram1920_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1920_run0_eq : (box27686_29_gram1919_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758675637597839753984387a185a15371437195418541762184a021a096b843a7617598a3867381736173a07380736372a072763287a175a154a1a971a4715471a3716371a2713271973170316370)) = box27686_29_gram1920_run0 := by decide +kernel

private def box27686_29_gram1920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1920_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696758675637597839753984387a185a1))).map Grid.toRows)
private def box27686_29_gram1920_run32 : Option (Grid 12) := box27686_29_gram1920_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1920_run32_eq : (box27686_29_gram1920_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b696758675637597839753984387a185a1)) = box27686_29_gram1920_run32 := by decide +kernel

private theorem box27686_29_gram1920_run : box27686_29_gram1919_left.bind (run row27686Orientation.signs 44 0x63b996b8b39898b696758675637597839753984387a185a15371437195418541762184a021a096b843a7617598a3867381736173a07380736372a072763287a175a154a1a971a4715471a3716371a2713271973170316370) = box27686_29_gram1920_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b696758675637597839753984387a185a15371437195418541762184a021a096b843a7617598a3867381736173a07380736372a072763287a175a154a1a971a4715471a3716371a2713271973170316370 box27686_29_gram1920_run0_eq (box27686_29_gram1920_run32_eq)

def box27686_29_gram1920 : Tree 12 := .close 44 0x63b996b8b39898b696758675637597839753984387a185a15371437195418541762184a021a096b843a7617598a3867381736173a07380736372a072763287a175a154a1a971a4715471a3716371a2713271973170316370
private theorem box27686_29_gram1920_checked : box27686_29_gram1920.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1919_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1920_run (by decide +kernel)

private def box27686_29_gram1921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1919_right.bind (run row27686Orientation.signs 32 0x409898b696759783904387a186719571405197415031762184a021a04390983096b88675617597838673857381738073914390437632547163715371a2714051503132a021a043906370327098306175607587a3a0738073507376539043a072607287a175a1a4715471a3715371437170316370))).map Grid.toRows)
private def box27686_29_gram1921_run0 : Option (Grid 12) := box27686_29_gram1921_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1921_run0_eq : (box27686_29_gram1919_right.bind (run row27686Orientation.signs 32 0x409898b696759783904387a186719571405197415031762184a021a04390983096b88675617597838673857381738073914390437632547163715371a2714051503132a021a043906370327098306175607587a3a0738073507376539043a072607287a175a1a4715471a3715371437170316370)) = box27686_29_gram1921_run0 := by decide +kernel

private def box27686_29_gram1921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1921_run0.bind (run row27686Orientation.signs 26 0x409898b696759783904387a186719571405197415031762184a021a04390983096b8867561759783867385738173807391439043))).map Grid.toRows)
private def box27686_29_gram1921_run32 : Option (Grid 12) := box27686_29_gram1921_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1921_run32_eq : (box27686_29_gram1921_run0.bind (run row27686Orientation.signs 26 0x409898b696759783904387a186719571405197415031762184a021a04390983096b8867561759783867385738173807391439043)) = box27686_29_gram1921_run32 := by decide +kernel

private theorem box27686_29_gram1921_run : box27686_29_gram1919_right.bind (run row27686Orientation.signs 58 0x409898b696759783904387a186719571405197415031762184a021a04390983096b88675617597838673857381738073914390437632547163715371a2714051503132a021a043906370327098306175607587a3a0738073507376539043a072607287a175a1a4715471a3715371437170316370) = box27686_29_gram1921_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x409898b696759783904387a186719571405197415031762184a021a04390983096b88675617597838673857381738073914390437632547163715371a2714051503132a021a043906370327098306175607587a3a0738073507376539043a072607287a175a1a4715471a3715371437170316370 box27686_29_gram1921_run0_eq (box27686_29_gram1921_run32_eq)

def box27686_29_gram1921 : Tree 12 := .close 58 0x409898b696759783904387a186719571405197415031762184a021a04390983096b88675617597838673857381738073914390437632547163715371a2714051503132a021a043906370327098306175607587a3a0738073507376539043a072607287a175a1a4715471a3715371437170316370
private theorem box27686_29_gram1921_checked : box27686_29_gram1921.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1919_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1921_run (by decide +kernel)

def box27686_29_gram1919 : Tree 12 := .split 24 0x7653637076536370617576536370765391434051503121a05371a27143a7a9838173a073637287a175a154a1a471a371 1 7 (-34842497851675) box27686_29_gram1920 box27686_29_gram1921
private theorem box27686_29_gram1919_checked : box27686_29_gram1919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1918_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1919_run box27686_29_gram1919_left_eq box27686_29_gram1919_right_eq box27686_29_gram1920_checked box27686_29_gram1921_checked

private def box27686_29_gram1922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1918_right.bind (run row27686Orientation.signs 29 0x76536370765363707653637076536370765363724051503121a04390983054715371a271405121a08173a0738073765375a154a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram1922_run0 : Option (Grid 12) := box27686_29_gram1922_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1922_run0_eq : (box27686_29_gram1918_right.bind (run row27686Orientation.signs 29 0x76536370765363707653637076536370765363724051503121a04390983054715371a271405121a08173a0738073765375a154a1a471a371a271)) = box27686_29_gram1922_run0 := by decide +kernel

private theorem box27686_29_gram1922_run : box27686_29_gram1918_right.bind (run row27686Orientation.signs 29 0x76536370765363707653637076536370765363724051503121a04390983054715371a271405121a08173a0738073765375a154a1a471a371a271) = box27686_29_gram1922_run0 :=
  box27686_29_gram1922_run0_eq

private def box27686_29_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1922_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1922_left : Option (Grid 12) := box27686_29_gram1922_leftRows.map Grid.ofRows
private theorem box27686_29_gram1922_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1922_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1922_left := by decide +kernel

private def box27686_29_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1922_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1922_right : Option (Grid 12) := box27686_29_gram1922_rightRows.map Grid.ofRows
private theorem box27686_29_gram1922_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1922_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1922_right := by decide +kernel

private def box27686_29_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1922_left.bind (run row27686Orientation.signs 32 0x80626081826186b996b89675617597838673827381738073975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370))).map Grid.toRows)
private def box27686_29_gram1923_run0 : Option (Grid 12) := box27686_29_gram1923_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1923_run0_eq : (box27686_29_gram1922_left.bind (run row27686Orientation.signs 32 0x80626081826186b996b89675617597838673827381738073975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370)) = box27686_29_gram1923_run0 := by decide +kernel

private def box27686_29_gram1923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1923_run0.bind (run row27686Orientation.signs 17 0x80626081826186b996b89675617597838673827381738073975398436352763252a1))).map Grid.toRows)
private def box27686_29_gram1923_run32 : Option (Grid 12) := box27686_29_gram1923_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1923_run32_eq : (box27686_29_gram1923_run0.bind (run row27686Orientation.signs 17 0x80626081826186b996b89675617597838673827381738073975398436352763252a1)) = box27686_29_gram1923_run32 := by decide +kernel

private theorem box27686_29_gram1923_run : box27686_29_gram1922_left.bind (run row27686Orientation.signs 49 0x80626081826186b996b89675617597838673827381738073975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370) = box27686_29_gram1923_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x80626081826186b996b89675617597838673827381738073975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370 box27686_29_gram1923_run0_eq (box27686_29_gram1923_run32_eq)

def box27686_29_gram1923 : Tree 12 := .close 49 0x80626081826186b996b89675617597838673827381738073975398436352763252a16371537143715271954184a032a021a06370327043a76175607587a3a0738073507376539143a072607287a175a154a1a4715471a37153714371a27170316370
private theorem box27686_29_gram1923_checked : box27686_29_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1922_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1923_run (by decide +kernel)

private def box27686_29_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1922_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a971867195719741762121a086b996b896758675617598a39783867385737632a9719571637153716370327032a76175607587a3a9839783a073507376539143a072607287a175a1a3715371437170316370))).map Grid.toRows)
private def box27686_29_gram1924_run0 : Option (Grid 12) := box27686_29_gram1924_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1924_run0_eq : (box27686_29_gram1922_right.bind (run row27686Orientation.signs 32 0x98b6967598a3a971867195719741762121a086b996b896758675617598a39783867385737632a9719571637153716370327032a76175607587a3a9839783a073507376539143a072607287a175a1a3715371437170316370)) = box27686_29_gram1924_run0 := by decide +kernel

private def box27686_29_gram1924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1924_run0.bind (run row27686Orientation.signs 12 0x98b6967598a3a971867195719741762121a086b996b89675))).map Grid.toRows)
private def box27686_29_gram1924_run32 : Option (Grid 12) := box27686_29_gram1924_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1924_run32_eq : (box27686_29_gram1924_run0.bind (run row27686Orientation.signs 12 0x98b6967598a3a971867195719741762121a086b996b89675)) = box27686_29_gram1924_run32 := by decide +kernel

private theorem box27686_29_gram1924_run : box27686_29_gram1922_right.bind (run row27686Orientation.signs 44 0x98b6967598a3a971867195719741762121a086b996b896758675617598a39783867385737632a9719571637153716370327032a76175607587a3a9839783a073507376539143a072607287a175a1a3715371437170316370) = box27686_29_gram1924_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x98b6967598a3a971867195719741762121a086b996b896758675617598a39783867385737632a9719571637153716370327032a76175607587a3a9839783a073507376539143a072607287a175a1a3715371437170316370 box27686_29_gram1924_run0_eq (box27686_29_gram1924_run32_eq)

def box27686_29_gram1924 : Tree 12 := .close 44 0x98b6967598a3a971867195719741762121a086b996b896758675617598a39783867385737632a9719571637153716370327032a76175607587a3a9839783a073507376539143a072607287a175a1a3715371437170316370
private theorem box27686_29_gram1924_checked : box27686_29_gram1924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1922_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1924_run (by decide +kernel)

def box27686_29_gram1922 : Tree 12 := .split 29 0x76536370765363707653637076536370765363724051503121a04390983054715371a271405121a08173a0738073765375a154a1a471a371a271 1 7 (-34842497851675) box27686_29_gram1923 box27686_29_gram1924
private theorem box27686_29_gram1922_checked : box27686_29_gram1922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1918_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1922_run box27686_29_gram1922_left_eq box27686_29_gram1922_right_eq box27686_29_gram1923_checked box27686_29_gram1924_checked

def box27686_29_gram1918 : Tree 12 := .split 10 0x7653217363723270507376536372607270313270 1 10 (91202914284630) box27686_29_gram1919 box27686_29_gram1922
private theorem box27686_29_gram1918_checked : box27686_29_gram1918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1917_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1918_run box27686_29_gram1918_left_eq box27686_29_gram1918_right_eq box27686_29_gram1919_checked box27686_29_gram1922_checked

private def box27686_29_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1917_right.bind (run row27686Orientation.signs 12 0xa2713270a9832173a0735073a0726072a371973170313270))).map Grid.toRows)
private def box27686_29_gram1925_run0 : Option (Grid 12) := box27686_29_gram1925_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1925_run0_eq : (box27686_29_gram1917_right.bind (run row27686Orientation.signs 12 0xa2713270a9832173a0735073a0726072a371973170313270)) = box27686_29_gram1925_run0 := by decide +kernel

private theorem box27686_29_gram1925_run : box27686_29_gram1917_right.bind (run row27686Orientation.signs 12 0xa2713270a9832173a0735073a0726072a371973170313270) = box27686_29_gram1925_run0 :=
  box27686_29_gram1925_run0_eq

private def box27686_29_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1925_run0 0 0 1 10 (91202914284630) false).map Grid.toRows)
private def box27686_29_gram1925_left : Option (Grid 12) := box27686_29_gram1925_leftRows.map Grid.ofRows
private theorem box27686_29_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1925_run0 0 0 1 10 (91202914284630) false = box27686_29_gram1925_left := by decide +kernel

private def box27686_29_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1925_run0 0 0 1 10 (91202914284630) true).map Grid.toRows)
private def box27686_29_gram1925_right : Option (Grid 12) := box27686_29_gram1925_rightRows.map Grid.ofRows
private theorem box27686_29_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1925_run0 0 0 1 10 (91202914284630) true = box27686_29_gram1925_right := by decide +kernel

private def box27686_29_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1925_left.bind (run row27686Orientation.signs 32 0x76536453604363716370617576536453604384906370765364536043439063707653645390436371439063709830807376539043647263724031602121a043904297617597838173765390436372615287a152a154715371a2715271403192a021a043a78173a0737653637287a175a154a1a971a471a371a27121a0))).map Grid.toRows)
private def box27686_29_gram1926_run0 : Option (Grid 12) := box27686_29_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1926_run0_eq : (box27686_29_gram1925_left.bind (run row27686Orientation.signs 32 0x76536453604363716370617576536453604384906370765364536043439063707653645390436371439063709830807376539043647263724031602121a043904297617597838173765390436372615287a152a154715371a2715271403192a021a043a78173a0737653637287a175a154a1a971a471a371a27121a0)) = box27686_29_gram1926_run0 := by decide +kernel

private def box27686_29_gram1926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1926_run0.bind (run row27686Orientation.signs 30 0x765364536043637163706175765364536043849063707653645360434390637076536453904363714390637098308073765390436472637240316021))).map Grid.toRows)
private def box27686_29_gram1926_run32 : Option (Grid 12) := box27686_29_gram1926_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1926_run32_eq : (box27686_29_gram1926_run0.bind (run row27686Orientation.signs 30 0x765364536043637163706175765364536043849063707653645360434390637076536453904363714390637098308073765390436472637240316021)) = box27686_29_gram1926_run32 := by decide +kernel

private theorem box27686_29_gram1926_run : box27686_29_gram1925_left.bind (run row27686Orientation.signs 62 0x76536453604363716370617576536453604384906370765364536043439063707653645390436371439063709830807376539043647263724031602121a043904297617597838173765390436372615287a152a154715371a2715271403192a021a043a78173a0737653637287a175a154a1a971a471a371a27121a0) = box27686_29_gram1926_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x76536453604363716370617576536453604384906370765364536043439063707653645390436371439063709830807376539043647263724031602121a043904297617597838173765390436372615287a152a154715371a2715271403192a021a043a78173a0737653637287a175a154a1a971a471a371a27121a0 box27686_29_gram1926_run0_eq (box27686_29_gram1926_run32_eq)

private def box27686_29_gram1926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1926_run32 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1926_left : Option (Grid 12) := box27686_29_gram1926_leftRows.map Grid.ofRows
private theorem box27686_29_gram1926_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1926_run32 0 0 1 7 (-34842497851675) false = box27686_29_gram1926_left := by decide +kernel

private def box27686_29_gram1926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1926_run32 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1926_right : Option (Grid 12) := box27686_29_gram1926_rightRows.map Grid.ofRows
private theorem box27686_29_gram1926_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1926_run32 0 0 1 7 (-34842497851675) true = box27686_29_gram1926_right := by decide +kernel

private def box27686_29_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1926_left.bind (run row27686Orientation.signs 32 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a7617586738173a073807398439143a0726352763287a175a184a154a1a4715471a371637153714371a271527132717031))).map Grid.toRows)
private def box27686_29_gram1927_run0 : Option (Grid 12) := box27686_29_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1927_run0_eq : (box27686_29_gram1926_left.bind (run row27686Orientation.signs 32 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a7617586738173a073807398439143a0726352763287a175a184a154a1a4715471a371637153714371a271527132717031)) = box27686_29_gram1927_run0 := by decide +kernel

private def box27686_29_gram1927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1927_run0.bind (run row27686Orientation.signs 9 0x98b686a5a675967597839753984387a185a1))).map Grid.toRows)
private def box27686_29_gram1927_run32 : Option (Grid 12) := box27686_29_gram1927_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1927_run32_eq : (box27686_29_gram1927_run0.bind (run row27686Orientation.signs 9 0x98b686a5a675967597839753984387a185a1)) = box27686_29_gram1927_run32 := by decide +kernel

private theorem box27686_29_gram1927_run : box27686_29_gram1926_left.bind (run row27686Orientation.signs 41 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a7617586738173a073807398439143a0726352763287a175a184a154a1a4715471a371637153714371a271527132717031) = box27686_29_gram1927_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a7617586738173a073807398439143a0726352763287a175a184a154a1a4715471a371637153714371a271527132717031 box27686_29_gram1927_run0_eq (box27686_29_gram1927_run32_eq)

def box27686_29_gram1927 : Tree 12 := .close 41 0x98b686a5a675967597839753984387a185a195418541a621762184a021a096b843a7617586738173a073807398439143a0726352763287a175a184a154a1a4715471a371637153714371a271527132717031
private theorem box27686_29_gram1927_checked : box27686_29_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1926_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1927_run (by decide +kernel)

private def box27686_29_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1926_right.bind (run row27686Orientation.signs 32 0x8753856285a152a18671527187618261762121a086b996b896756175867382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a07380737653914390436043a072607287a175a1a371637153714371a27170316370))).map Grid.toRows)
private def box27686_29_gram1928_run0 : Option (Grid 12) := box27686_29_gram1928_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1928_run0_eq : (box27686_29_gram1926_right.bind (run row27686Orientation.signs 32 0x8753856285a152a18671527187618261762121a086b996b896756175867382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a07380737653914390436043a072607287a175a1a371637153714371a27170316370)) = box27686_29_gram1928_run0 := by decide +kernel

private def box27686_29_gram1928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1928_run0.bind (run row27686Orientation.signs 19 0x8753856285a152a18671527187618261762121a086b996b896756175867382736352763287a1))).map Grid.toRows)
private def box27686_29_gram1928_run32 : Option (Grid 12) := box27686_29_gram1928_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1928_run32_eq : (box27686_29_gram1928_run0.bind (run row27686Orientation.signs 19 0x8753856285a152a18671527187618261762121a086b996b896756175867382736352763287a1)) = box27686_29_gram1928_run32 := by decide +kernel

private theorem box27686_29_gram1928_run : box27686_29_gram1926_right.bind (run row27686Orientation.signs 51 0x8753856285a152a18671527187618261762121a086b996b896756175867382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a07380737653914390436043a072607287a175a1a371637153714371a27170316370) = box27686_29_gram1928_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8753856285a152a18671527187618261762121a086b996b896756175867382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a07380737653914390436043a072607287a175a1a371637153714371a27170316370 box27686_29_gram1928_run0_eq (box27686_29_gram1928_run32_eq)

def box27686_29_gram1928 : Tree 12 := .close 51 0x8753856285a152a18671527187618261762121a086b996b896756175867382736352763287a152a1957163715371a27152719741973121a063703270983032a761758173a07380737653914390436043a072607287a175a1a371637153714371a27170316370
private theorem box27686_29_gram1928_checked : box27686_29_gram1928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1926_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1928_run (by decide +kernel)

def box27686_29_gram1926 : Tree 12 := .split 62 0x76536453604363716370617576536453604384906370765364536043439063707653645390436371439063709830807376539043647263724031602121a043904297617597838173765390436372615287a152a154715371a2715271403192a021a043a78173a0737653637287a175a154a1a971a471a371a27121a0 1 7 (-34842497851675) box27686_29_gram1927 box27686_29_gram1928
private theorem box27686_29_gram1926_checked : box27686_29_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1925_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1926_run box27686_29_gram1926_left_eq box27686_29_gram1926_right_eq box27686_29_gram1927_checked box27686_29_gram1928_checked

private def box27686_29_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1925_right.bind (run row27686Orientation.signs 23 0x9143637252a121a076536372a27121a043905371a271405121a043a732a7a0737653637275a154a150a1a471a371))).map Grid.toRows)
private def box27686_29_gram1929_run0 : Option (Grid 12) := box27686_29_gram1929_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1929_run0_eq : (box27686_29_gram1925_right.bind (run row27686Orientation.signs 23 0x9143637252a121a076536372a27121a043905371a271405121a043a732a7a0737653637275a154a150a1a471a371)) = box27686_29_gram1929_run0 := by decide +kernel

private theorem box27686_29_gram1929_run : box27686_29_gram1925_right.bind (run row27686Orientation.signs 23 0x9143637252a121a076536372a27121a043905371a271405121a043a732a7a0737653637275a154a150a1a471a371) = box27686_29_gram1929_run0 :=
  box27686_29_gram1929_run0_eq

private def box27686_29_gram1929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1929_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1929_left : Option (Grid 12) := box27686_29_gram1929_leftRows.map Grid.ofRows
private theorem box27686_29_gram1929_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1929_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1929_left := by decide +kernel

private def box27686_29_gram1929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1929_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1929_right : Option (Grid 12) := box27686_29_gram1929_rightRows.map Grid.ofRows
private theorem box27686_29_gram1929_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1929_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1929_right := by decide +kernel

private def box27686_29_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1929_left.bind (run row27686Orientation.signs 32 0x64a0a680a48064808460864086b996b8967586756084978380739753a65364539843635287a185a152a164716371954185414031762184a021a043a761a5a67561758173a0738073a65376536472a0726072635287a175a154a142a1a4715471a37153714371a271527132717031))).map Grid.toRows)
private def box27686_29_gram1930_run0 : Option (Grid 12) := box27686_29_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1930_run0_eq : (box27686_29_gram1929_left.bind (run row27686Orientation.signs 32 0x64a0a680a48064808460864086b996b8967586756084978380739753a65364539843635287a185a152a164716371954185414031762184a021a043a761a5a67561758173a0738073a65376536472a0726072635287a175a154a142a1a4715471a37153714371a271527132717031)) = box27686_29_gram1930_run0 := by decide +kernel

private def box27686_29_gram1930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1930_run0.bind (run row27686Orientation.signs 23 0x64a0a680a48064808460864086b996b8967586756084978380739753a65364539843635287a185a152a164716371))).map Grid.toRows)
private def box27686_29_gram1930_run32 : Option (Grid 12) := box27686_29_gram1930_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1930_run32_eq : (box27686_29_gram1930_run0.bind (run row27686Orientation.signs 23 0x64a0a680a48064808460864086b996b8967586756084978380739753a65364539843635287a185a152a164716371)) = box27686_29_gram1930_run32 := by decide +kernel

private theorem box27686_29_gram1930_run : box27686_29_gram1929_left.bind (run row27686Orientation.signs 55 0x64a0a680a48064808460864086b996b8967586756084978380739753a65364539843635287a185a152a164716371954185414031762184a021a043a761a5a67561758173a0738073a65376536472a0726072635287a175a154a142a1a4715471a37153714371a271527132717031) = box27686_29_gram1930_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x64a0a680a48064808460864086b996b8967586756084978380739753a65364539843635287a185a152a164716371954185414031762184a021a043a761a5a67561758173a0738073a65376536472a0726072635287a175a154a142a1a4715471a37153714371a271527132717031 box27686_29_gram1930_run0_eq (box27686_29_gram1930_run32_eq)

def box27686_29_gram1930 : Tree 12 := .close 55 0x64a0a680a48064808460864086b996b8967586756084978380739753a65364539843635287a185a152a164716371954185414031762184a021a043a761a5a67561758173a0738073a65376536472a0726072635287a175a154a142a1a4715471a37153714371a271527132717031
private theorem box27686_29_gram1930_checked : box27686_29_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1929_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1930_run (by decide +kernel)

private def box27686_29_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1929_right.bind (run row27686Orientation.signs 32 0x856252a18671826182a021a086b996b821a796756175978386738573527381738073635252a1957163715371a271527197419731762198a021a03270a94032a7617587a3a073807391439043a072615287a175a1a971a471a3714371a271527197317031))).map Grid.toRows)
private def box27686_29_gram1931_run0 : Option (Grid 12) := box27686_29_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1931_run0_eq : (box27686_29_gram1929_right.bind (run row27686Orientation.signs 32 0x856252a18671826182a021a086b996b821a796756175978386738573527381738073635252a1957163715371a271527197419731762198a021a03270a94032a7617587a3a073807391439043a072615287a175a1a971a471a3714371a271527197317031)) = box27686_29_gram1931_run0 := by decide +kernel

private def box27686_29_gram1931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1931_run0.bind (run row27686Orientation.signs 18 0x856252a18671826182a021a086b996b821a7967561759783867385735273817380736352))).map Grid.toRows)
private def box27686_29_gram1931_run32 : Option (Grid 12) := box27686_29_gram1931_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1931_run32_eq : (box27686_29_gram1931_run0.bind (run row27686Orientation.signs 18 0x856252a18671826182a021a086b996b821a7967561759783867385735273817380736352)) = box27686_29_gram1931_run32 := by decide +kernel

private theorem box27686_29_gram1931_run : box27686_29_gram1929_right.bind (run row27686Orientation.signs 50 0x856252a18671826182a021a086b996b821a796756175978386738573527381738073635252a1957163715371a271527197419731762198a021a03270a94032a7617587a3a073807391439043a072615287a175a1a971a471a3714371a271527197317031) = box27686_29_gram1931_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x856252a18671826182a021a086b996b821a796756175978386738573527381738073635252a1957163715371a271527197419731762198a021a03270a94032a7617587a3a073807391439043a072615287a175a1a971a471a3714371a271527197317031 box27686_29_gram1931_run0_eq (box27686_29_gram1931_run32_eq)

def box27686_29_gram1931 : Tree 12 := .close 50 0x856252a18671826182a021a086b996b821a796756175978386738573527381738073635252a1957163715371a271527197419731762198a021a03270a94032a7617587a3a073807391439043a072615287a175a1a971a471a3714371a271527197317031
private theorem box27686_29_gram1931_checked : box27686_29_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1929_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1931_run (by decide +kernel)

def box27686_29_gram1929 : Tree 12 := .split 23 0x9143637252a121a076536372a27121a043905371a271405121a043a732a7a0737653637275a154a150a1a471a371 1 7 (-34842497851675) box27686_29_gram1930 box27686_29_gram1931
private theorem box27686_29_gram1929_checked : box27686_29_gram1929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1925_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1929_run box27686_29_gram1929_left_eq box27686_29_gram1929_right_eq box27686_29_gram1930_checked box27686_29_gram1931_checked

def box27686_29_gram1925 : Tree 12 := .split 12 0xa2713270a9832173a0735073a0726072a371973170313270 1 10 (91202914284630) box27686_29_gram1926 box27686_29_gram1929
private theorem box27686_29_gram1925_checked : box27686_29_gram1925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1917_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1925_run box27686_29_gram1925_left_eq box27686_29_gram1925_right_eq box27686_29_gram1926_checked box27686_29_gram1929_checked

def box27686_29_gram1917 : Tree 12 := .split 5 0x9830807387a175a17031 3 7 (109482124463586) box27686_29_gram1918 box27686_29_gram1925
theorem box27686_29_gram1917_checked : box27686_29_gram1917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1907_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1917_run box27686_29_gram1917_left_eq box27686_29_gram1917_right_eq box27686_29_gram1918_checked box27686_29_gram1925_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

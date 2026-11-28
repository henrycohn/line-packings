module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1926_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_26_gram1950_run0 : Option (Grid 12) := box27686_26_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1950_run0_eq : (box27686_26_gram1926_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_26_gram1950_run0 := by decide +kernel

private theorem box27686_26_gram1950_run : box27686_26_gram1926_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_26_gram1950_run0 :=
  box27686_26_gram1950_run0_eq

private def box27686_26_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1950_run0 0 0 1 10 (129547090978453) false).map Grid.toRows)
private def box27686_26_gram1950_left : Option (Grid 12) := box27686_26_gram1950_leftRows.map Grid.ofRows
private theorem box27686_26_gram1950_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1950_run0 0 0 1 10 (129547090978453) false = box27686_26_gram1950_left := by decide +kernel

private def box27686_26_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1950_run0 0 0 1 10 (129547090978453) true).map Grid.toRows)
private def box27686_26_gram1950_right : Option (Grid 12) := box27686_26_gram1950_rightRows.map Grid.ofRows
private theorem box27686_26_gram1950_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1950_run0 0 0 1 10 (129547090978453) true = box27686_26_gram1950_right := by decide +kernel

private def box27686_26_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1950_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_26_gram1951_run0 : Option (Grid 12) := box27686_26_gram1951_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1951_run0_eq : (box27686_26_gram1950_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_26_gram1951_run0 := by decide +kernel

private theorem box27686_26_gram1951_run : box27686_26_gram1950_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_26_gram1951_run0 :=
  box27686_26_gram1951_run0_eq

private def box27686_26_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1951_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram1951_left : Option (Grid 12) := box27686_26_gram1951_leftRows.map Grid.ofRows
private theorem box27686_26_gram1951_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1951_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram1951_left := by decide +kernel

private def box27686_26_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1951_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram1951_right : Option (Grid 12) := box27686_26_gram1951_rightRows.map Grid.ofRows
private theorem box27686_26_gram1951_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1951_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram1951_right := by decide +kernel

private def box27686_26_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1951_left.bind (run row27686Orientation.signs 25 0x9840807387a1817370515041503187a352736372847154715371a3414031327084a7a67587a375a1a471a371637143717031))).map Grid.toRows)
private def box27686_26_gram1952_run0 : Option (Grid 12) := box27686_26_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1952_run0_eq : (box27686_26_gram1951_left.bind (run row27686Orientation.signs 25 0x9840807387a1817370515041503187a352736372847154715371a3414031327084a7a67587a375a1a471a371637143717031)) = box27686_26_gram1952_run0 := by decide +kernel

private theorem box27686_26_gram1952_run : box27686_26_gram1951_left.bind (run row27686Orientation.signs 25 0x9840807387a1817370515041503187a352736372847154715371a3414031327084a7a67587a375a1a471a371637143717031) = box27686_26_gram1952_run0 :=
  box27686_26_gram1952_run0_eq

private def box27686_26_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1952_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1952_left : Option (Grid 12) := box27686_26_gram1952_leftRows.map Grid.ofRows
private theorem box27686_26_gram1952_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1952_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1952_left := by decide +kernel

private def box27686_26_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1952_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1952_right : Option (Grid 12) := box27686_26_gram1952_rightRows.map Grid.ofRows
private theorem box27686_26_gram1952_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1952_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1952_right := by decide +kernel

private def box27686_26_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1952_left.bind (run row27686Orientation.signs 32 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a39783827381732173a07380735073765387a18471705197314031a6213270a94061a587a38493a983a27381732173a0735073a6539543914390436352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1953_run0 : Option (Grid 12) := box27686_26_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1953_run0_eq : (box27686_26_gram1952_left.bind (run row27686Orientation.signs 32 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a39783827381732173a07380735073765387a18471705197314031a6213270a94061a587a38493a983a27381732173a0735073a6539543914390436352a3715371437170313270)) = box27686_26_gram1953_run0 := by decide +kernel

private def box27686_26_gram1953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1953_run0.bind (run row27686Orientation.signs 32 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a3978382738173))).map Grid.toRows)
private def box27686_26_gram1953_run32 : Option (Grid 12) := box27686_26_gram1953_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1953_run32_eq : (box27686_26_gram1953_run0.bind (run row27686Orientation.signs 32 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a3978382738173)) = box27686_26_gram1953_run32 := by decide +kernel

private def box27686_26_gram1953_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1953_run32.bind (run row27686Orientation.signs 2 0x719696a5))).map Grid.toRows)
private def box27686_26_gram1953_run64 : Option (Grid 12) := box27686_26_gram1953_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1953_run64_eq : (box27686_26_gram1953_run32.bind (run row27686Orientation.signs 2 0x719696a5)) = box27686_26_gram1953_run64 := by decide +kernel

private theorem box27686_26_gram1953_run : box27686_26_gram1952_left.bind (run row27686Orientation.signs 66 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a39783827381732173a07380735073765387a18471705197314031a6213270a94061a587a38493a983a27381732173a0735073a6539543914390436352a3715371437170313270) = box27686_26_gram1953_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a39783827381732173a07380735073765387a18471705197314031a6213270a94061a587a38493a983a27381732173a0735073a6539543914390436352a3715371437170313270 box27686_26_gram1953_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a3978382738173 box27686_26_gram1953_run32_eq (box27686_26_gram1953_run64_eq))

def box27686_26_gram1953 : Tree 12 := .close 66 0x719696a591a561a5a695a965a6939753769295626352967192a03270a940974096b861a598a392a390a3a27352737051a62186213270a940984061a590a39783827381732173a07380735073765387a18471705197314031a6213270a94061a587a38493a983a27381732173a0735073a6539543914390436352a3715371437170313270
private theorem box27686_26_gram1953_checked : box27686_26_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1952_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1953_run (by decide +kernel)

private def box27686_26_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1952_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b861a598a382738173217396718741a621862176213270a9409840974061a59783a273827381732173a07380737653904363528471705197314031a621327061a587a38493a983a273527321735073a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1954_run0 : Option (Grid 12) := box27686_26_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1954_run0_eq : (box27686_26_gram1952_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b861a598a382738173217396718741a621862176213270a9409840974061a59783a273827381732173a07380737653904363528471705197314031a621327061a587a38493a983a273527321735073a65391436352a3715371437170313270)) = box27686_26_gram1954_run0 := by decide +kernel

private def box27686_26_gram1954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1954_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b861a598a382738173217396718741a621862176213270a9409840974061a5))).map Grid.toRows)
private def box27686_26_gram1954_run32 : Option (Grid 12) := box27686_26_gram1954_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1954_run32_eq : (box27686_26_gram1954_run0.bind (run row27686Orientation.signs 20 0x81628132826186b996b861a598a382738173217396718741a621862176213270a9409840974061a5)) = box27686_26_gram1954_run32 := by decide +kernel

private theorem box27686_26_gram1954_run : box27686_26_gram1952_right.bind (run row27686Orientation.signs 52 0x81628132826186b996b861a598a382738173217396718741a621862176213270a9409840974061a59783a273827381732173a07380737653904363528471705197314031a621327061a587a38493a983a273527321735073a65391436352a3715371437170313270) = box27686_26_gram1954_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x81628132826186b996b861a598a382738173217396718741a621862176213270a9409840974061a59783a273827381732173a07380737653904363528471705197314031a621327061a587a38493a983a273527321735073a65391436352a3715371437170313270 box27686_26_gram1954_run0_eq (box27686_26_gram1954_run32_eq)

def box27686_26_gram1954 : Tree 12 := .close 52 0x81628132826186b996b861a598a382738173217396718741a621862176213270a9409840974061a59783a273827381732173a07380737653904363528471705197314031a621327061a587a38493a983a273527321735073a65391436352a3715371437170313270
private theorem box27686_26_gram1954_checked : box27686_26_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1952_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1954_run (by decide +kernel)

def box27686_26_gram1952 : Tree 12 := .split 25 0x9840807387a1817370515041503187a352736372847154715371a3414031327084a7a67587a375a1a471a371637143717031 3 7 (37794724737578) box27686_26_gram1953 box27686_26_gram1954
private theorem box27686_26_gram1952_checked : box27686_26_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1951_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1952_run box27686_26_gram1952_left_eq box27686_26_gram1952_right_eq box27686_26_gram1953_checked box27686_26_gram1954_checked

private def box27686_26_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1951_right.bind (run row27686Orientation.signs 18 0x87a15273817321733210217332102173637253714031327087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_26_gram1955_run0 : Option (Grid 12) := box27686_26_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1955_run0_eq : (box27686_26_gram1951_right.bind (run row27686Orientation.signs 18 0x87a15273817321733210217332102173637253714031327087a375a1a471a37143717031)) = box27686_26_gram1955_run0 := by decide +kernel

private theorem box27686_26_gram1955_run : box27686_26_gram1951_right.bind (run row27686Orientation.signs 18 0x87a15273817321733210217332102173637253714031327087a375a1a471a37143717031) = box27686_26_gram1955_run0 :=
  box27686_26_gram1955_run0_eq

private def box27686_26_gram1955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1955_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1955_left : Option (Grid 12) := box27686_26_gram1955_leftRows.map Grid.ofRows
private theorem box27686_26_gram1955_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1955_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1955_left := by decide +kernel

private def box27686_26_gram1955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1955_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1955_right : Option (Grid 12) := box27686_26_gram1955_rightRows.map Grid.ofRows
private theorem box27686_26_gram1955_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1955_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1955_right := by decide +kernel

private def box27686_26_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1955_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b861a590a382738173217387a1967184719731a62186217621a94098409140321061a58493a983a273827381732173807376539143904387a184714031a6219840321084a743a761a587a3a27381732173a0738073a6536352a3715371437170313210))).map Grid.toRows)
private def box27686_26_gram1956_run0 : Option (Grid 12) := box27686_26_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1956_run0_eq : (box27686_26_gram1955_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b861a590a382738173217387a1967184719731a62186217621a94098409140321061a58493a983a273827381732173807376539143904387a184714031a6219840321084a743a761a587a3a27381732173a0738073a6536352a3715371437170313210)) = box27686_26_gram1956_run0 := by decide +kernel

private def box27686_26_gram1956_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1956_run0.bind (run row27686Orientation.signs 24 0x98b6967186217621984086b996b861a590a382738173217387a1967184719731a62186217621a94098409140321061a5))).map Grid.toRows)
private def box27686_26_gram1956_run32 : Option (Grid 12) := box27686_26_gram1956_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1956_run32_eq : (box27686_26_gram1956_run0.bind (run row27686Orientation.signs 24 0x98b6967186217621984086b996b861a590a382738173217387a1967184719731a62186217621a94098409140321061a5)) = box27686_26_gram1956_run32 := by decide +kernel

private theorem box27686_26_gram1956_run : box27686_26_gram1955_left.bind (run row27686Orientation.signs 56 0x98b6967186217621984086b996b861a590a382738173217387a1967184719731a62186217621a94098409140321061a58493a983a273827381732173807376539143904387a184714031a6219840321084a743a761a587a3a27381732173a0738073a6536352a3715371437170313210) = box27686_26_gram1956_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b6967186217621984086b996b861a590a382738173217387a1967184719731a62186217621a94098409140321061a58493a983a273827381732173807376539143904387a184714031a6219840321084a743a761a587a3a27381732173a0738073a6536352a3715371437170313210 box27686_26_gram1956_run0_eq (box27686_26_gram1956_run32_eq)

def box27686_26_gram1956 : Tree 12 := .close 56 0x98b6967186217621984086b996b861a590a382738173217387a1967184719731a62186217621a94098409140321061a58493a983a273827381732173807376539143904387a184714031a6219840321084a743a761a587a3a27381732173a0738073a6536352a3715371437170313210
private theorem box27686_26_gram1956_checked : box27686_26_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1955_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1956_run (by decide +kernel)

private def box27686_26_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1955_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a5827352738173217387a196719731a6218621762198409140321061a58493827381732173807376539143904384714031a6219840321084a743a761a587a3a273817321738073a6536352a37170313210))).map Grid.toRows)
private def box27686_26_gram1957_run0 : Option (Grid 12) := box27686_26_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1957_run0_eq : (box27686_26_gram1955_right.bind (run row27686Orientation.signs 32 0x21656182826186b996b861a5827352738173217387a196719731a6218621762198409140321061a58493827381732173807376539143904384714031a6219840321084a743a761a587a3a273817321738073a6536352a37170313210)) = box27686_26_gram1957_run0 := by decide +kernel

private def box27686_26_gram1957_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1957_run0.bind (run row27686Orientation.signs 14 0x21656182826186b996b861a5827352738173217387a196719731a621))).map Grid.toRows)
private def box27686_26_gram1957_run32 : Option (Grid 12) := box27686_26_gram1957_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1957_run32_eq : (box27686_26_gram1957_run0.bind (run row27686Orientation.signs 14 0x21656182826186b996b861a5827352738173217387a196719731a621)) = box27686_26_gram1957_run32 := by decide +kernel

private theorem box27686_26_gram1957_run : box27686_26_gram1955_right.bind (run row27686Orientation.signs 46 0x21656182826186b996b861a5827352738173217387a196719731a6218621762198409140321061a58493827381732173807376539143904384714031a6219840321084a743a761a587a3a273817321738073a6536352a37170313210) = box27686_26_gram1957_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x21656182826186b996b861a5827352738173217387a196719731a6218621762198409140321061a58493827381732173807376539143904384714031a6219840321084a743a761a587a3a273817321738073a6536352a37170313210 box27686_26_gram1957_run0_eq (box27686_26_gram1957_run32_eq)

def box27686_26_gram1957 : Tree 12 := .close 46 0x21656182826186b996b861a5827352738173217387a196719731a6218621762198409140321061a58493827381732173807376539143904384714031a6219840321084a743a761a587a3a273817321738073a6536352a37170313210
private theorem box27686_26_gram1957_checked : box27686_26_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1955_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1957_run (by decide +kernel)

def box27686_26_gram1955 : Tree 12 := .split 18 0x87a15273817321733210217332102173637253714031327087a375a1a471a37143717031 3 7 (37794724737578) box27686_26_gram1956 box27686_26_gram1957
private theorem box27686_26_gram1955_checked : box27686_26_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1951_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1955_run box27686_26_gram1955_left_eq box27686_26_gram1955_right_eq box27686_26_gram1956_checked box27686_26_gram1957_checked

def box27686_26_gram1951 : Tree 12 := .split 1 0x87a1 1 7 (-61474421511911) box27686_26_gram1952 box27686_26_gram1955
private theorem box27686_26_gram1951_checked : box27686_26_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1950_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1951_run box27686_26_gram1951_left_eq box27686_26_gram1951_right_eq box27686_26_gram1952_checked box27686_26_gram1955_checked

private def box27686_26_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1950_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_26_gram1958_run0 : Option (Grid 12) := box27686_26_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1958_run0_eq : (box27686_26_gram1950_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_26_gram1958_run0 := by decide +kernel

private theorem box27686_26_gram1958_run : box27686_26_gram1950_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_26_gram1958_run0 :=
  box27686_26_gram1958_run0_eq

private def box27686_26_gram1958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1958_run0 0 0 1 7 (-61474421511911) false).map Grid.toRows)
private def box27686_26_gram1958_left : Option (Grid 12) := box27686_26_gram1958_leftRows.map Grid.ofRows
private theorem box27686_26_gram1958_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1958_run0 0 0 1 7 (-61474421511911) false = box27686_26_gram1958_left := by decide +kernel

private def box27686_26_gram1958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1958_run0 0 0 1 7 (-61474421511911) true).map Grid.toRows)
private def box27686_26_gram1958_right : Option (Grid 12) := box27686_26_gram1958_rightRows.map Grid.ofRows
private theorem box27686_26_gram1958_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1958_run0 0 0 1 7 (-61474421511911) true = box27686_26_gram1958_right := by decide +kernel

private def box27686_26_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1958_left.bind (run row27686Orientation.signs 15 0x52733270637253717051504150314031327075a1a4715471637153717031))).map Grid.toRows)
private def box27686_26_gram1959_run0 : Option (Grid 12) := box27686_26_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1959_run0_eq : (box27686_26_gram1958_left.bind (run row27686Orientation.signs 15 0x52733270637253717051504150314031327075a1a4715471637153717031)) = box27686_26_gram1959_run0 := by decide +kernel

private theorem box27686_26_gram1959_run : box27686_26_gram1958_left.bind (run row27686Orientation.signs 15 0x52733270637253717051504150314031327075a1a4715471637153717031) = box27686_26_gram1959_run0 :=
  box27686_26_gram1959_run0_eq

private def box27686_26_gram1959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1959_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1959_left : Option (Grid 12) := box27686_26_gram1959_leftRows.map Grid.ofRows
private theorem box27686_26_gram1959_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1959_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1959_left := by decide +kernel

private def box27686_26_gram1959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1959_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1959_right : Option (Grid 12) := box27686_26_gram1959_rightRows.map Grid.ofRows
private theorem box27686_26_gram1959_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1959_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1959_right := by decide +kernel

private def box27686_26_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1959_left.bind (run row27686Orientation.signs 32 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a184719731a621a940984061a5a273827352738173217380739143a05150314031a621327084a743a761a587a3a2732173a073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1960_run0 : Option (Grid 12) := box27686_26_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1960_run0_eq : (box27686_26_gram1959_left.bind (run row27686Orientation.signs 32 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a184719731a621a940984061a5a273827352738173217380739143a05150314031a621327084a743a761a587a3a2732173a073a6536352a3715371437170313270)) = box27686_26_gram1960_run0 := by decide +kernel

private def box27686_26_gram1960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1960_run0.bind (run row27686Orientation.signs 32 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a1))).map Grid.toRows)
private def box27686_26_gram1960_run32 : Option (Grid 12) := box27686_26_gram1960_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1960_run32_eq : (box27686_26_gram1960_run0.bind (run row27686Orientation.signs 32 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a1)) = box27686_26_gram1960_run32 := by decide +kernel

private def box27686_26_gram1960_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1960_run32.bind (run row27686Orientation.signs 24 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3))).map Grid.toRows)
private def box27686_26_gram1960_run64 : Option (Grid 12) := box27686_26_gram1960_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1960_run64_eq : (box27686_26_gram1960_run32.bind (run row27686Orientation.signs 24 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3)) = box27686_26_gram1960_run64 := by decide +kernel

private theorem box27686_26_gram1960_run : box27686_26_gram1959_left.bind (run row27686Orientation.signs 88 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a184719731a621a940984061a5a273827352738173217380739143a05150314031a621327084a743a761a587a3a2732173a073a6536352a3715371437170313270) = box27686_26_gram1960_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a184719731a621a940984061a5a273827352738173217380739143a05150314031a621327084a743a761a587a3a2732173a073a6536352a3715371437170313270 box27686_26_gram1960_run0_eq (run_from_eq row27686Orientation.signs 32 24 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a1 box27686_26_gram1960_run32_eq (box27686_26_gram1960_run64_eq))

def box27686_26_gram1960 : Tree 12 := .close 88 0x61a5a695a96595a3a693a9839683a3826182956296718261a62186217621632192a0a94086b996b898b661a592a390a3967182619731a62186217621a94098409740914086b961a590a3817387a1967184719731a6217621a94098409740914061a590a384938173807376a287a182a184719731a621a940984061a5a273827352738173217380739143a05150314031a621327084a743a761a587a3a2732173a073a6536352a3715371437170313270
private theorem box27686_26_gram1960_checked : box27686_26_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1959_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1960_run (by decide +kernel)

private def box27686_26_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1959_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621632186b996b861a59671a621862176219840974061a58493847197319031a6219840914061a5a2738273817321738073765382a14031a621327084a743a761a587a3a2732173a65391436352a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram1961_run0 : Option (Grid 12) := box27686_26_gram1961_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1961_run0_eq : (box27686_26_gram1959_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696718621632186b996b861a59671a621862176219840974061a58493847197319031a6219840914061a5a2738273817321738073765382a14031a621327084a743a761a587a3a2732173a65391436352a3715371437170313270)) = box27686_26_gram1961_run0 := by decide +kernel

private def box27686_26_gram1961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1961_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718621632186b996b861a59671a621862176219840974061a5))).map Grid.toRows)
private def box27686_26_gram1961_run32 : Option (Grid 12) := box27686_26_gram1961_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1961_run32_eq : (box27686_26_gram1961_run0.bind (run row27686Orientation.signs 17 0x63b996b8b39898b696718621632186b996b861a59671a621862176219840974061a5)) = box27686_26_gram1961_run32 := by decide +kernel

private theorem box27686_26_gram1961_run : box27686_26_gram1959_right.bind (run row27686Orientation.signs 49 0x63b996b8b39898b696718621632186b996b861a59671a621862176219840974061a58493847197319031a6219840914061a5a2738273817321738073765382a14031a621327084a743a761a587a3a2732173a65391436352a3715371437170313270) = box27686_26_gram1961_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b996b8b39898b696718621632186b996b861a59671a621862176219840974061a58493847197319031a6219840914061a5a2738273817321738073765382a14031a621327084a743a761a587a3a2732173a65391436352a3715371437170313270 box27686_26_gram1961_run0_eq (box27686_26_gram1961_run32_eq)

def box27686_26_gram1961 : Tree 12 := .close 49 0x63b996b8b39898b696718621632186b996b861a59671a621862176219840974061a58493847197319031a6219840914061a5a2738273817321738073765382a14031a621327084a743a761a587a3a2732173a65391436352a3715371437170313270
private theorem box27686_26_gram1961_checked : box27686_26_gram1961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1959_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1961_run (by decide +kernel)

def box27686_26_gram1959 : Tree 12 := .split 15 0x52733270637253717051504150314031327075a1a4715471637153717031 3 7 (37794724737578) box27686_26_gram1960 box27686_26_gram1961
private theorem box27686_26_gram1959_checked : box27686_26_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1958_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1959_run box27686_26_gram1959_left_eq box27686_26_gram1959_right_eq box27686_26_gram1960_checked box27686_26_gram1961_checked

private def box27686_26_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1958_right.bind (run row27686Orientation.signs 6 0x52736372327075a1a4717031))).map Grid.toRows)
private def box27686_26_gram1962_run0 : Option (Grid 12) := box27686_26_gram1962_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1962_run0_eq : (box27686_26_gram1958_right.bind (run row27686Orientation.signs 6 0x52736372327075a1a4717031)) = box27686_26_gram1962_run0 := by decide +kernel

private theorem box27686_26_gram1962_run : box27686_26_gram1958_right.bind (run row27686Orientation.signs 6 0x52736372327075a1a4717031) = box27686_26_gram1962_run0 :=
  box27686_26_gram1962_run0_eq

private def box27686_26_gram1962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1962_run0 0 0 3 7 (37794724737578) false).map Grid.toRows)
private def box27686_26_gram1962_left : Option (Grid 12) := box27686_26_gram1962_leftRows.map Grid.ofRows
private theorem box27686_26_gram1962_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1962_run0 0 0 3 7 (37794724737578) false = box27686_26_gram1962_left := by decide +kernel

private def box27686_26_gram1962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1962_run0 0 0 3 7 (37794724737578) true).map Grid.toRows)
private def box27686_26_gram1962_right : Option (Grid 12) := box27686_26_gram1962_rightRows.map Grid.ofRows
private theorem box27686_26_gram1962_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1962_run0 0 0 3 7 (37794724737578) true = box27686_26_gram1962_right := by decide +kernel

private def box27686_26_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1962_left.bind (run row27686Orientation.signs 32 0x61a5a273217332102173321021733210217332102173a621321061a5a2732173a621a94032102173765391439043a05150314031321043a761a587a3a2732173a0735073a6536352a371537143717031))).map Grid.toRows)
private def box27686_26_gram1963_run0 : Option (Grid 12) := box27686_26_gram1963_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1963_run0_eq : (box27686_26_gram1962_left.bind (run row27686Orientation.signs 32 0x61a5a273217332102173321021733210217332102173a621321061a5a2732173a621a94032102173765391439043a05150314031321043a761a587a3a2732173a0735073a6536352a371537143717031)) = box27686_26_gram1963_run0 := by decide +kernel

private def box27686_26_gram1963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1963_run0.bind (run row27686Orientation.signs 8 0x61a5a273217332102173321021733210))).map Grid.toRows)
private def box27686_26_gram1963_run32 : Option (Grid 12) := box27686_26_gram1963_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1963_run32_eq : (box27686_26_gram1963_run0.bind (run row27686Orientation.signs 8 0x61a5a273217332102173321021733210)) = box27686_26_gram1963_run32 := by decide +kernel

private theorem box27686_26_gram1963_run : box27686_26_gram1962_left.bind (run row27686Orientation.signs 40 0x61a5a273217332102173321021733210217332102173a621321061a5a2732173a621a94032102173765391439043a05150314031321043a761a587a3a2732173a0735073a6536352a371537143717031) = box27686_26_gram1963_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a273217332102173321021733210217332102173a621321061a5a2732173a621a94032102173765391439043a05150314031321043a761a587a3a2732173a0735073a6536352a371537143717031 box27686_26_gram1963_run0_eq (box27686_26_gram1963_run32_eq)

private def box27686_26_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1963_run32 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram1963_left : Option (Grid 12) := box27686_26_gram1963_leftRows.map Grid.ofRows
private theorem box27686_26_gram1963_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1963_run32 0 0 1 10 (135206246471571) false = box27686_26_gram1963_left := by decide +kernel

private def box27686_26_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1963_run32 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram1963_right : Option (Grid 12) := box27686_26_gram1963_rightRows.map Grid.ofRows
private theorem box27686_26_gram1963_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1963_run32 0 0 1 10 (135206246471571) true = box27686_26_gram1963_right := by decide +kernel

private def box27686_26_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1963_left.bind (run row27686Orientation.signs 28 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a390a380a3a273807387a175a1a471a371a621))).map Grid.toRows)
private def box27686_26_gram1964_run0 : Option (Grid 12) := box27686_26_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1964_run0_eq : (box27686_26_gram1963_left.bind (run row27686Orientation.signs 28 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a390a380a3a273807387a175a1a471a371a621)) = box27686_26_gram1964_run0 := by decide +kernel

private theorem box27686_26_gram1964_run : box27686_26_gram1963_left.bind (run row27686Orientation.signs 28 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a390a380a3a273807387a175a1a471a371a621) = box27686_26_gram1964_run0 :=
  box27686_26_gram1964_run0_eq

def box27686_26_gram1964 : Tree 12 := .close 28 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a390a380a3a273807387a175a1a471a371a621
private theorem box27686_26_gram1964_checked : box27686_26_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1963_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1964_run (by decide +kernel)

private def box27686_26_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1963_right.bind (run row27686Orientation.signs 32 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371a0517051504197314031a62186217621a94098409140321084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210))).map Grid.toRows)
private def box27686_26_gram1965_run0 : Option (Grid 12) := box27686_26_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1965_run0_eq : (box27686_26_gram1963_right.bind (run row27686Orientation.signs 32 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371a0517051504197314031a62186217621a94098409140321084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210)) = box27686_26_gram1965_run0 := by decide +kernel

private def box27686_26_gram1965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1965_run0.bind (run row27686Orientation.signs 32 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371))).map Grid.toRows)
private def box27686_26_gram1965_run32 : Option (Grid 12) := box27686_26_gram1965_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1965_run32_eq : (box27686_26_gram1965_run0.bind (run row27686Orientation.signs 32 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371)) = box27686_26_gram1965_run32 := by decide +kernel

private def box27686_26_gram1965_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1965_run32.bind (run row27686Orientation.signs 28 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273))).map Grid.toRows)
private def box27686_26_gram1965_run64 : Option (Grid 12) := box27686_26_gram1965_run64Rows.map Grid.ofRows
private theorem box27686_26_gram1965_run64_eq : (box27686_26_gram1965_run32.bind (run row27686Orientation.signs 28 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273)) = box27686_26_gram1965_run64 := by decide +kernel

private theorem box27686_26_gram1965_run : box27686_26_gram1963_right.bind (run row27686Orientation.signs 92 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371a0517051504197314031a62186217621a94098409140321084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210) = box27686_26_gram1965_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371a0517051504197314031a62186217621a94098409140321084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210 box27686_26_gram1965_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371 box27686_26_gram1965_run32_eq (box27686_26_gram1965_run64_eq))

def box27686_26_gram1965 : Tree 12 := .close 92 0x906560949574605497a390a36493a98398636453a38295628261634192a032a06490a94086b963b996b8b39898b692a390a3a27382735273217350736072605264a19671a051705197315031862132a0a9409840914086b984a798b661a590a38273527381732173a07380735073914387a1967164715371a0517051504197314031a62186217621a94098409140321084a743a761a587a390a3a273827381732173a073807387a175a154a182a1a471a371a051a6213210
private theorem box27686_26_gram1965_checked : box27686_26_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1963_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1965_run (by decide +kernel)

def box27686_26_gram1963 : Tree 12 := .split 40 0x61a5a273217332102173321021733210217332102173a621321061a5a2732173a621a94032102173765391439043a05150314031321043a761a587a3a2732173a0735073a6536352a371537143717031 1 10 (135206246471571) box27686_26_gram1964 box27686_26_gram1965
private theorem box27686_26_gram1963_checked : box27686_26_gram1963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1962_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1963_run box27686_26_gram1963_left_eq box27686_26_gram1963_right_eq box27686_26_gram1964_checked box27686_26_gram1965_checked

private def box27686_26_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1962_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5217332102173321021737051a621321061a5a2732173507370513210217350739143904370514031321043a787a321735073a65376536352a371537143717031))).map Grid.toRows)
private def box27686_26_gram1966_run0 : Option (Grid 12) := box27686_26_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1966_run0_eq : (box27686_26_gram1962_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5217332102173321021737051a621321061a5a2732173507370513210217350739143904370514031321043a787a321735073a65376536352a371537143717031)) = box27686_26_gram1966_run0 := by decide +kernel

private def box27686_26_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1966_run0.bind (run row27686Orientation.signs 6 0x61a5a2732173a621321061a5))).map Grid.toRows)
private def box27686_26_gram1966_run32 : Option (Grid 12) := box27686_26_gram1966_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1966_run32_eq : (box27686_26_gram1966_run0.bind (run row27686Orientation.signs 6 0x61a5a2732173a621321061a5)) = box27686_26_gram1966_run32 := by decide +kernel

private theorem box27686_26_gram1966_run : box27686_26_gram1962_right.bind (run row27686Orientation.signs 38 0x61a5a2732173a621321061a5217332102173321021737051a621321061a5a2732173507370513210217350739143904370514031321043a787a321735073a65376536352a371537143717031) = box27686_26_gram1966_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a2732173a621321061a5217332102173321021737051a621321061a5a2732173507370513210217350739143904370514031321043a787a321735073a65376536352a371537143717031 box27686_26_gram1966_run0_eq (box27686_26_gram1966_run32_eq)

private def box27686_26_gram1966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1966_run32 0 0 1 10 (135206246471571) false).map Grid.toRows)
private def box27686_26_gram1966_left : Option (Grid 12) := box27686_26_gram1966_leftRows.map Grid.ofRows
private theorem box27686_26_gram1966_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1966_run32 0 0 1 10 (135206246471571) false = box27686_26_gram1966_left := by decide +kernel

private def box27686_26_gram1966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1966_run32 0 0 1 10 (135206246471571) true).map Grid.toRows)
private def box27686_26_gram1966_right : Option (Grid 12) := box27686_26_gram1966_rightRows.map Grid.ofRows
private theorem box27686_26_gram1966_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1966_run32 0 0 1 10 (135206246471571) true = box27686_26_gram1966_right := by decide +kernel

private def box27686_26_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1966_left.bind (run row27686Orientation.signs 30 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a380a3a2732173a073807387a175a1a471a371a6213210))).map Grid.toRows)
private def box27686_26_gram1967_run0 : Option (Grid 12) := box27686_26_gram1967_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1967_run0_eq : (box27686_26_gram1966_left.bind (run row27686Orientation.signs 30 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a380a3a2732173a073807387a175a1a471a371a6213210)) = box27686_26_gram1967_run0 := by decide +kernel

private theorem box27686_26_gram1967_run : box27686_26_gram1966_left.bind (run row27686Orientation.signs 30 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a380a3a2732173a073807387a175a1a471a371a6213210) = box27686_26_gram1967_run0 :=
  box27686_26_gram1967_run0_eq

def box27686_26_gram1967 : Tree 12 := .close 30 0x826186b996b898b686a561a5857382738173967153719731a62176219840914084a761a587a380a3a2732173a073807387a175a1a471a371a6213210
private theorem box27686_26_gram1967_checked : box27686_26_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1966_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1967_run (by decide +kernel)

private def box27686_26_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1966_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186219840914086b984a798b661a590a3827381738073914387a19671705197314031a62186217621a9409840914084a743a761a587a380a3a273827381732173a073807387a175a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_26_gram1968_run0 : Option (Grid 12) := box27686_26_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1968_run0_eq : (box27686_26_gram1966_right.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186219840914086b984a798b661a590a3827381738073914387a19671705197314031a62186217621a9409840914084a743a761a587a380a3a273827381732173a073807387a175a182a1a471a371a6213210)) = box27686_26_gram1968_run0 := by decide +kernel

private def box27686_26_gram1968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1968_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69671973186219840914086b984a798b661a590a38273))).map Grid.toRows)
private def box27686_26_gram1968_run32 : Option (Grid 12) := box27686_26_gram1968_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1968_run32_eq : (box27686_26_gram1968_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69671973186219840914086b984a798b661a590a38273)) = box27686_26_gram1968_run32 := by decide +kernel

private theorem box27686_26_gram1968_run : box27686_26_gram1966_right.bind (run row27686Orientation.signs 46 0x86b996b898b69671973186219840914086b984a798b661a590a3827381738073914387a19671705197314031a62186217621a9409840914084a743a761a587a380a3a273827381732173a073807387a175a182a1a471a371a6213210) = box27686_26_gram1968_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b69671973186219840914086b984a798b661a590a3827381738073914387a19671705197314031a62186217621a9409840914084a743a761a587a380a3a273827381732173a073807387a175a182a1a471a371a6213210 box27686_26_gram1968_run0_eq (box27686_26_gram1968_run32_eq)

def box27686_26_gram1968 : Tree 12 := .close 46 0x86b996b898b69671973186219840914086b984a798b661a590a3827381738073914387a19671705197314031a62186217621a9409840914084a743a761a587a380a3a273827381732173a073807387a175a182a1a471a371a6213210
private theorem box27686_26_gram1968_checked : box27686_26_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1966_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1968_run (by decide +kernel)

def box27686_26_gram1966 : Tree 12 := .split 38 0x61a5a2732173a621321061a5217332102173321021737051a621321061a5a2732173507370513210217350739143904370514031321043a787a321735073a65376536352a371537143717031 1 10 (135206246471571) box27686_26_gram1967 box27686_26_gram1968
private theorem box27686_26_gram1966_checked : box27686_26_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1962_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1966_run box27686_26_gram1966_left_eq box27686_26_gram1966_right_eq box27686_26_gram1967_checked box27686_26_gram1968_checked

def box27686_26_gram1962 : Tree 12 := .split 6 0x52736372327075a1a4717031 3 7 (37794724737578) box27686_26_gram1963 box27686_26_gram1966
private theorem box27686_26_gram1962_checked : box27686_26_gram1962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1958_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1962_run box27686_26_gram1962_left_eq box27686_26_gram1962_right_eq box27686_26_gram1963_checked box27686_26_gram1966_checked

def box27686_26_gram1958 : Tree 12 := .split 2 0x87a175a1 1 7 (-61474421511911) box27686_26_gram1959 box27686_26_gram1962
private theorem box27686_26_gram1958_checked : box27686_26_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1950_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1958_run box27686_26_gram1958_left_eq box27686_26_gram1958_right_eq box27686_26_gram1959_checked box27686_26_gram1962_checked

def box27686_26_gram1950 : Tree 12 := .split 1 0x9230 1 10 (129547090978453) box27686_26_gram1951 box27686_26_gram1958
theorem box27686_26_gram1950_checked : box27686_26_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1926_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1950_run box27686_26_gram1950_left_eq box27686_26_gram1950_right_eq box27686_26_gram1951_checked box27686_26_gram1958_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

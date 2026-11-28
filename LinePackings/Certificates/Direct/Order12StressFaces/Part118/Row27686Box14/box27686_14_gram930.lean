module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram930_run : box27686_14_gram920_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram920_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram920_right

private def box27686_14_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram920_right 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram930_left : Option (Grid 12) := box27686_14_gram930_leftRows.map Grid.ofRows
private theorem box27686_14_gram930_left_eq : splitChild? row27686Orientation.signs box27686_14_gram920_right 0 0 3 7 (51003243083561) false = box27686_14_gram930_left := by decide +kernel

private def box27686_14_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram920_right 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram930_right : Option (Grid 12) := box27686_14_gram930_rightRows.map Grid.ofRows
private theorem box27686_14_gram930_right_eq : splitChild? row27686Orientation.signs box27686_14_gram920_right 0 0 3 7 (51003243083561) true = box27686_14_gram930_right := by decide +kernel

private def box27686_14_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram930_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371))).map Grid.toRows)
private def box27686_14_gram931_run0 : Option (Grid 12) := box27686_14_gram931_run0Rows.map Grid.ofRows
private theorem box27686_14_gram931_run0_eq : (box27686_14_gram930_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371)) = box27686_14_gram931_run0 := by decide +kernel

private theorem box27686_14_gram931_run : box27686_14_gram930_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371) = box27686_14_gram931_run0 :=
  box27686_14_gram931_run0_eq

private def box27686_14_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram931_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram931_left : Option (Grid 12) := box27686_14_gram931_leftRows.map Grid.ofRows
private theorem box27686_14_gram931_left_eq : splitChild? row27686Orientation.signs box27686_14_gram931_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram931_left := by decide +kernel

private def box27686_14_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram931_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram931_right : Option (Grid 12) := box27686_14_gram931_rightRows.map Grid.ofRows
private theorem box27686_14_gram931_right_eq : splitChild? row27686Orientation.signs box27686_14_gram931_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram931_right := by decide +kernel

private def box27686_14_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram931_left.bind (run row27686Orientation.signs 24 0x984084a7879384939840974084a787a3849363725371a34140313270984084a784938073507375a1a471437197417031))).map Grid.toRows)
private def box27686_14_gram932_run0 : Option (Grid 12) := box27686_14_gram932_run0Rows.map Grid.ofRows
private theorem box27686_14_gram932_run0_eq : (box27686_14_gram931_left.bind (run row27686Orientation.signs 24 0x984084a7879384939840974084a787a3849363725371a34140313270984084a784938073507375a1a471437197417031)) = box27686_14_gram932_run0 := by decide +kernel

private theorem box27686_14_gram932_run : box27686_14_gram931_left.bind (run row27686Orientation.signs 24 0x984084a7879384939840974084a787a3849363725371a34140313270984084a784938073507375a1a471437197417031) = box27686_14_gram932_run0 :=
  box27686_14_gram932_run0_eq

private def box27686_14_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram932_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram932_left : Option (Grid 12) := box27686_14_gram932_leftRows.map Grid.ofRows
private theorem box27686_14_gram932_left_eq : splitChild? row27686Orientation.signs box27686_14_gram932_run0 0 0 1 10 (148617386513093) false = box27686_14_gram932_left := by decide +kernel

private def box27686_14_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram932_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram932_right : Option (Grid 12) := box27686_14_gram932_rightRows.map Grid.ofRows
private theorem box27686_14_gram932_right_eq : splitChild? row27686Orientation.signs box27686_14_gram932_run0 0 0 1 10 (148617386513093) true = box27686_14_gram932_right := by decide +kernel

private def box27686_14_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram932_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a397a392a3a9839873a2735273a073a341a94087a375a1a471a371a051))).map Grid.toRows)
private def box27686_14_gram933_run0 : Option (Grid 12) := box27686_14_gram933_run0Rows.map Grid.ofRows
private theorem box27686_14_gram933_run0_eq : (box27686_14_gram932_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a397a392a3a9839873a2735273a073a341a94087a375a1a471a371a051)) = box27686_14_gram933_run0 := by decide +kernel

private theorem box27686_14_gram933_run : box27686_14_gram932_left.bind (run row27686Orientation.signs 22 0x52b6b2a3b573b79292a0b398b79498a397a392a3a9839873a2735273a073a341a94087a375a1a471a371a051) = box27686_14_gram933_run0 :=
  box27686_14_gram933_run0_eq

def box27686_14_gram933 : Tree 12 := .close 22 0x52b6b2a3b573b79292a0b398b79498a397a392a3a9839873a2735273a073a341a94087a375a1a471a371a051
private theorem box27686_14_gram933_checked : box27686_14_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram932_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram933_run (by decide +kernel)

private def box27686_14_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram932_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a651a621862176219740914061a590a38193987382732173a62132a0a9409740914061a587a390a38793a983a2732173a6537653914363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram934_run0 : Option (Grid 12) := box27686_14_gram934_run0Rows.map Grid.ofRows
private theorem box27686_14_gram934_run0_eq : (box27686_14_gram932_right.bind (run row27686Orientation.signs 32 0x8691862186b996b898b661a596718261a651a621862176219740914061a590a38193987382732173a62132a0a9409740914061a587a390a38793a983a2732173a6537653914363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341)) = box27686_14_gram934_run0 := by decide +kernel

private def box27686_14_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram934_run0.bind (run row27686Orientation.signs 18 0x8691862186b996b898b661a596718261a651a621862176219740914061a590a381939873))).map Grid.toRows)
private def box27686_14_gram934_run32 : Option (Grid 12) := box27686_14_gram934_run32Rows.map Grid.ofRows
private theorem box27686_14_gram934_run32_eq : (box27686_14_gram934_run0.bind (run row27686Orientation.signs 18 0x8691862186b996b898b661a596718261a651a621862176219740914061a590a381939873)) = box27686_14_gram934_run32 := by decide +kernel

private theorem box27686_14_gram934_run : box27686_14_gram932_right.bind (run row27686Orientation.signs 50 0x8691862186b996b898b661a596718261a651a621862176219740914061a590a38193987382732173a62132a0a9409740914061a587a390a38793a983a2732173a6537653914363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341) = box27686_14_gram934_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x8691862186b996b898b661a596718261a651a621862176219740914061a590a38193987382732173a62132a0a9409740914061a587a390a38793a983a2732173a6537653914363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341 box27686_14_gram934_run0_eq (box27686_14_gram934_run32_eq)

def box27686_14_gram934 : Tree 12 := .close 50 0x8691862186b996b898b661a596718261a651a621862176219740914061a590a38193987382732173a62132a0a9409740914061a587a390a38793a983a2732173a6537653914363525371a341403132a0a94043a7a675a2735273a07375a1a471a051a341
private theorem box27686_14_gram934_checked : box27686_14_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram932_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram934_run (by decide +kernel)

def box27686_14_gram932 : Tree 12 := .split 24 0x984084a7879384939840974084a787a3849363725371a34140313270984084a784938073507375a1a471437197417031 1 10 (148617386513093) box27686_14_gram933 box27686_14_gram934
private theorem box27686_14_gram932_checked : box27686_14_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram931_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram932_run box27686_14_gram932_left_eq box27686_14_gram932_right_eq box27686_14_gram933_checked box27686_14_gram934_checked

private def box27686_14_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram931_right.bind (run row27686Orientation.signs 9 0x21735073637253714031327075a143717031))).map Grid.toRows)
private def box27686_14_gram935_run0 : Option (Grid 12) := box27686_14_gram935_run0Rows.map Grid.ofRows
private theorem box27686_14_gram935_run0_eq : (box27686_14_gram931_right.bind (run row27686Orientation.signs 9 0x21735073637253714031327075a143717031)) = box27686_14_gram935_run0 := by decide +kernel

private theorem box27686_14_gram935_run : box27686_14_gram931_right.bind (run row27686Orientation.signs 9 0x21735073637253714031327075a143717031) = box27686_14_gram935_run0 :=
  box27686_14_gram935_run0_eq

private def box27686_14_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram935_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram935_left : Option (Grid 12) := box27686_14_gram935_leftRows.map Grid.ofRows
private theorem box27686_14_gram935_left_eq : splitChild? row27686Orientation.signs box27686_14_gram935_run0 0 0 1 10 (148617386513093) false = box27686_14_gram935_left := by decide +kernel

private def box27686_14_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram935_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram935_right : Option (Grid 12) := box27686_14_gram935_rightRows.map Grid.ofRows
private theorem box27686_14_gram935_right_eq : splitChild? row27686Orientation.signs box27686_14_gram935_run0 0 0 1 10 (148617386513093) true = box27686_14_gram935_right := by decide +kernel

private def box27686_14_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram935_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a3415031a621a94098409740914043a761a597a387a390a38493a983a273a0738073a65363525371a341a940984084a787a380a3527375a182a1a471a371a051a341))).map Grid.toRows)
private def box27686_14_gram936_run0 : Option (Grid 12) := box27686_14_gram936_run0Rows.map Grid.ofRows
private theorem box27686_14_gram936_run0_eq : (box27686_14_gram935_left.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a3415031a621a94098409740914043a761a597a387a390a38493a983a273a0738073a65363525371a341a940984084a787a380a3527375a182a1a471a371a051a341)) = box27686_14_gram936_run0 := by decide +kernel

private def box27686_14_gram936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram936_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a341))).map Grid.toRows)
private def box27686_14_gram936_run32 : Option (Grid 12) := box27686_14_gram936_run32Rows.map Grid.ofRows
private theorem box27686_14_gram936_run32_eq : (box27686_14_gram936_run0.bind (run row27686Orientation.signs 32 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a341)) = box27686_14_gram936_run32 := by decide +kernel

private def box27686_14_gram936_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram936_run32.bind (run row27686Orientation.signs 5 0x96b898b6967186217621))).map Grid.toRows)
private def box27686_14_gram936_run64 : Option (Grid 12) := box27686_14_gram936_run64Rows.map Grid.ofRows
private theorem box27686_14_gram936_run64_eq : (box27686_14_gram936_run32.bind (run row27686Orientation.signs 5 0x96b898b6967186217621)) = box27686_14_gram936_run64 := by decide +kernel

private theorem box27686_14_gram936_run : box27686_14_gram935_left.bind (run row27686Orientation.signs 69 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a3415031a621a94098409740914043a761a597a387a390a38493a983a273a0738073a65363525371a341a940984084a787a380a3527375a182a1a471a371a051a341) = box27686_14_gram936_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a3415031a621a94098409740914043a761a597a387a390a38493a983a273a0738073a65363525371a341a940984084a787a380a3527375a182a1a471a371a051a341 box27686_14_gram936_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a341 box27686_14_gram936_run32_eq (box27686_14_gram936_run64_eq))

def box27686_14_gram936 : Tree 12 := .close 69 0x96b898b69671862176219840974086b996b861a590a3819382738073967184718741a6218621a9409840914061a597a387a390a384938193a983987382738073914376a28471a051a3415031a621a94098409740914043a761a597a387a390a38493a983a273a0738073a65363525371a341a940984084a787a380a3527375a182a1a471a371a051a341
private theorem box27686_14_gram936_checked : box27686_14_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram935_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram936_run (by decide +kernel)

private def box27686_14_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram935_right.bind (run row27686Orientation.signs 32 0x96b898b698738732967182619731862176219740914086b961a590a38273217382a19671a621762132a0a9409740914061a5914376a2a051a341973150314031a621984043a761a587a38493a2738073a65391439043635284715371a341984084a743a7a67587a35273807375a1a471a341))).map Grid.toRows)
private def box27686_14_gram937_run0 : Option (Grid 12) := box27686_14_gram937_run0Rows.map Grid.ofRows
private theorem box27686_14_gram937_run0_eq : (box27686_14_gram935_right.bind (run row27686Orientation.signs 32 0x96b898b698738732967182619731862176219740914086b961a590a38273217382a19671a621762132a0a9409740914061a5914376a2a051a341973150314031a621984043a761a587a38493a2738073a65391439043635284715371a341984084a743a7a67587a35273807375a1a471a341)) = box27686_14_gram937_run0 := by decide +kernel

private def box27686_14_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram937_run0.bind (run row27686Orientation.signs 25 0x96b898b698738732967182619731862176219740914086b961a590a38273217382a19671a621762132a0a9409740914061a5))).map Grid.toRows)
private def box27686_14_gram937_run32 : Option (Grid 12) := box27686_14_gram937_run32Rows.map Grid.ofRows
private theorem box27686_14_gram937_run32_eq : (box27686_14_gram937_run0.bind (run row27686Orientation.signs 25 0x96b898b698738732967182619731862176219740914086b961a590a38273217382a19671a621762132a0a9409740914061a5)) = box27686_14_gram937_run32 := by decide +kernel

private theorem box27686_14_gram937_run : box27686_14_gram935_right.bind (run row27686Orientation.signs 57 0x96b898b698738732967182619731862176219740914086b961a590a38273217382a19671a621762132a0a9409740914061a5914376a2a051a341973150314031a621984043a761a587a38493a2738073a65391439043635284715371a341984084a743a7a67587a35273807375a1a471a341) = box27686_14_gram937_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x96b898b698738732967182619731862176219740914086b961a590a38273217382a19671a621762132a0a9409740914061a5914376a2a051a341973150314031a621984043a761a587a38493a2738073a65391439043635284715371a341984084a743a7a67587a35273807375a1a471a341 box27686_14_gram937_run0_eq (box27686_14_gram937_run32_eq)

def box27686_14_gram937 : Tree 12 := .close 57 0x96b898b698738732967182619731862176219740914086b961a590a38273217382a19671a621762132a0a9409740914061a5914376a2a051a341973150314031a621984043a761a587a38493a2738073a65391439043635284715371a341984084a743a7a67587a35273807375a1a471a341
private theorem box27686_14_gram937_checked : box27686_14_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram935_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram937_run (by decide +kernel)

def box27686_14_gram935 : Tree 12 := .split 9 0x21735073637253714031327075a143717031 1 10 (148617386513093) box27686_14_gram936 box27686_14_gram937
private theorem box27686_14_gram935_checked : box27686_14_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram931_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram935_run box27686_14_gram935_left_eq box27686_14_gram935_right_eq box27686_14_gram936_checked box27686_14_gram937_checked

def box27686_14_gram931 : Tree 12 := .split 5 0x914087a3a34140314371 1 7 (-79087867400196) box27686_14_gram932 box27686_14_gram935
private theorem box27686_14_gram931_checked : box27686_14_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram930_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram931_run box27686_14_gram931_left_eq box27686_14_gram931_right_eq box27686_14_gram932_checked box27686_14_gram935_checked

private def box27686_14_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram930_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_14_gram938_run0 : Option (Grid 12) := box27686_14_gram938_run0Rows.map Grid.ofRows
private theorem box27686_14_gram938_run0_eq : (box27686_14_gram930_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_14_gram938_run0 := by decide +kernel

private theorem box27686_14_gram938_run : box27686_14_gram930_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_14_gram938_run0 :=
  box27686_14_gram938_run0_eq

private def box27686_14_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram938_run0 0 0 1 7 (-79087867400196) false).map Grid.toRows)
private def box27686_14_gram938_left : Option (Grid 12) := box27686_14_gram938_leftRows.map Grid.ofRows
private theorem box27686_14_gram938_left_eq : splitChild? row27686Orientation.signs box27686_14_gram938_run0 0 0 1 7 (-79087867400196) false = box27686_14_gram938_left := by decide +kernel

private def box27686_14_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram938_run0 0 0 1 7 (-79087867400196) true).map Grid.toRows)
private def box27686_14_gram938_right : Option (Grid 12) := box27686_14_gram938_rightRows.map Grid.ofRows
private theorem box27686_14_gram938_right_eq : splitChild? row27686Orientation.signs box27686_14_gram938_run0 0 0 1 7 (-79087867400196) true = box27686_14_gram938_right := by decide +kernel

private def box27686_14_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram938_left.bind (run row27686Orientation.signs 8 0x2173403132705073a471437197317031))).map Grid.toRows)
private def box27686_14_gram939_run0 : Option (Grid 12) := box27686_14_gram939_run0Rows.map Grid.ofRows
private theorem box27686_14_gram939_run0_eq : (box27686_14_gram938_left.bind (run row27686Orientation.signs 8 0x2173403132705073a471437197317031)) = box27686_14_gram939_run0 := by decide +kernel

private theorem box27686_14_gram939_run : box27686_14_gram938_left.bind (run row27686Orientation.signs 8 0x2173403132705073a471437197317031) = box27686_14_gram939_run0 :=
  box27686_14_gram939_run0_eq

private def box27686_14_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram939_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram939_left : Option (Grid 12) := box27686_14_gram939_leftRows.map Grid.ofRows
private theorem box27686_14_gram939_left_eq : splitChild? row27686Orientation.signs box27686_14_gram939_run0 0 0 1 10 (148617386513093) false = box27686_14_gram939_left := by decide +kernel

private def box27686_14_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram939_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram939_right : Option (Grid 12) := box27686_14_gram939_rightRows.map Grid.ofRows
private theorem box27686_14_gram939_right_eq : splitChild? row27686Orientation.signs box27686_14_gram939_run0 0 0 1 10 (148617386513093) true = box27686_14_gram939_right := by decide +kernel

private def box27686_14_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram939_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b5735273b79292a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram940_run0 : Option (Grid 12) := box27686_14_gram940_run0Rows.map Grid.ofRows
private theorem box27686_14_gram940_run0_eq : (box27686_14_gram939_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b5735273b79292a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341)) = box27686_14_gram940_run0 := by decide +kernel

private theorem box27686_14_gram940_run : box27686_14_gram939_left.bind (run row27686Orientation.signs 26 0x52b6b2a3b5735273b79292a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341) = box27686_14_gram940_run0 :=
  box27686_14_gram940_run0_eq

def box27686_14_gram940 : Tree 12 := .close 26 0x52b6b2a3b5735273b79292a0b398b79498a397a390a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341
private theorem box27686_14_gram940_checked : box27686_14_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram939_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram940_run (by decide +kernel)

private def box27686_14_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram939_right.bind (run row27686Orientation.signs 32 0x63a996b898b663759671a6518621762161a58193a983987382732173914376a2a62132a0a9409740914082a761a587a390a38793a27321736372a3414031a62132a0a9409840974084a743a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram941_run0 : Option (Grid 12) := box27686_14_gram941_run0Rows.map Grid.ofRows
private theorem box27686_14_gram941_run0_eq : (box27686_14_gram939_right.bind (run row27686Orientation.signs 32 0x63a996b898b663759671a6518621762161a58193a983987382732173914376a2a62132a0a9409740914082a761a587a390a38793a27321736372a3414031a62132a0a9409840974084a743a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_14_gram941_run0 := by decide +kernel

private def box27686_14_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram941_run0.bind (run row27686Orientation.signs 16 0x63a996b898b663759671a6518621762161a58193a983987382732173914376a2))).map Grid.toRows)
private def box27686_14_gram941_run32 : Option (Grid 12) := box27686_14_gram941_run32Rows.map Grid.ofRows
private theorem box27686_14_gram941_run32_eq : (box27686_14_gram941_run0.bind (run row27686Orientation.signs 16 0x63a996b898b663759671a6518621762161a58193a983987382732173914376a2)) = box27686_14_gram941_run32 := by decide +kernel

private theorem box27686_14_gram941_run : box27686_14_gram939_right.bind (run row27686Orientation.signs 48 0x63a996b898b663759671a6518621762161a58193a983987382732173914376a2a62132a0a9409740914082a761a587a390a38793a27321736372a3414031a62132a0a9409840974084a743a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_14_gram941_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63a996b898b663759671a6518621762161a58193a983987382732173914376a2a62132a0a9409740914082a761a587a390a38793a27321736372a3414031a62132a0a9409840974084a743a761a5a67587a380a3a273a07375a1a471a051a341 box27686_14_gram941_run0_eq (box27686_14_gram941_run32_eq)

def box27686_14_gram941 : Tree 12 := .close 48 0x63a996b898b663759671a6518621762161a58193a983987382732173914376a2a62132a0a9409740914082a761a587a390a38793a27321736372a3414031a62132a0a9409840974084a743a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_14_gram941_checked : box27686_14_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram939_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram941_run (by decide +kernel)

def box27686_14_gram939 : Tree 12 := .split 8 0x2173403132705073a471437197317031 1 10 (148617386513093) box27686_14_gram940 box27686_14_gram941
private theorem box27686_14_gram939_checked : box27686_14_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram938_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram939_run box27686_14_gram939_left_eq box27686_14_gram939_right_eq box27686_14_gram940_checked box27686_14_gram941_checked

private def box27686_14_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram938_right.bind (run row27686Orientation.signs 26 0x849363729840974091408493807376a2984084a787a3a2732173a0735371a341403132708073507375a1a4716371437197317031))).map Grid.toRows)
private def box27686_14_gram942_run0 : Option (Grid 12) := box27686_14_gram942_run0Rows.map Grid.ofRows
private theorem box27686_14_gram942_run0_eq : (box27686_14_gram938_right.bind (run row27686Orientation.signs 26 0x849363729840974091408493807376a2984084a787a3a2732173a0735371a341403132708073507375a1a4716371437197317031)) = box27686_14_gram942_run0 := by decide +kernel

private theorem box27686_14_gram942_run : box27686_14_gram938_right.bind (run row27686Orientation.signs 26 0x849363729840974091408493807376a2984084a787a3a2732173a0735371a341403132708073507375a1a4716371437197317031) = box27686_14_gram942_run0 :=
  box27686_14_gram942_run0_eq

private def box27686_14_gram942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram942_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram942_left : Option (Grid 12) := box27686_14_gram942_leftRows.map Grid.ofRows
private theorem box27686_14_gram942_left_eq : splitChild? row27686Orientation.signs box27686_14_gram942_run0 0 0 1 10 (148617386513093) false = box27686_14_gram942_left := by decide +kernel

private def box27686_14_gram942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram942_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram942_right : Option (Grid 12) := box27686_14_gram942_rightRows.map Grid.ofRows
private theorem box27686_14_gram942_right_eq : splitChild? row27686Orientation.signs box27686_14_gram942_run0 0 0 1 10 (148617386513093) true = box27686_14_gram942_right := by decide +kernel

private def box27686_14_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram942_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a597a387a392a390a384938193a9839873a2735273a073a6539143635284715371a3414031a940984084a743a7a67587a380a3527387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_14_gram943_run0 : Option (Grid 12) := box27686_14_gram943_run0Rows.map Grid.ofRows
private theorem box27686_14_gram943_run0_eq : (box27686_14_gram942_left.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a597a387a392a390a384938193a9839873a2735273a073a6539143635284715371a3414031a940984084a743a7a67587a380a3527387a175a1a471a371a051a341)) = box27686_14_gram943_run0 := by decide +kernel

private def box27686_14_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram943_run0.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a5))).map Grid.toRows)
private def box27686_14_gram943_run32 : Option (Grid 12) := box27686_14_gram943_run32Rows.map Grid.ofRows
private theorem box27686_14_gram943_run32_eq : (box27686_14_gram943_run0.bind (run row27686Orientation.signs 32 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a5)) = box27686_14_gram943_run32 := by decide +kernel

private def box27686_14_gram943_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram943_run32.bind (run row27686Orientation.signs 17 0x98b69671862176219840974086b996b861a596a390a3819397838273807396718471))).map Grid.toRows)
private def box27686_14_gram943_run64 : Option (Grid 12) := box27686_14_gram943_run64Rows.map Grid.ofRows
private theorem box27686_14_gram943_run64_eq : (box27686_14_gram943_run32.bind (run row27686Orientation.signs 17 0x98b69671862176219840974086b996b861a596a390a3819397838273807396718471)) = box27686_14_gram943_run64 := by decide +kernel

private theorem box27686_14_gram943_run : box27686_14_gram942_left.bind (run row27686Orientation.signs 81 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a597a387a392a390a384938193a9839873a2735273a073a6539143635284715371a3414031a940984084a743a7a67587a380a3527387a175a1a471a371a051a341) = box27686_14_gram943_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a597a387a392a390a384938193a9839873a2735273a073a6539143635284715371a3414031a940984084a743a7a67587a380a3527387a175a1a471a371a051a341 box27686_14_gram943_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a5 box27686_14_gram943_run32_eq (box27686_14_gram943_run64_eq))

def box27686_14_gram943 : Tree 12 := .close 81 0x98b69671862176219840974086b996b861a596a390a38193978382738073967184718741a6218621a9409840914061a587a390a384938193a983978398738273807391437692967263528471a0518741a34150314031a62192a09740914043a761a597a387a392a390a384938193a9839873a2735273a073a6539143635284715371a3414031a940984084a743a7a67587a380a3527387a175a1a471a371a051a341
private theorem box27686_14_gram943_checked : box27686_14_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram942_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram943_run (by decide +kernel)

private def box27686_14_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram942_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987382732173914396719741a621762132a098409740914084a743a761a587a380a384939143904376a2a051a34150314031a62143a761a5a273a65363525371a34143a7527375a182a1a471a341))).map Grid.toRows)
private def box27686_14_gram944_run0 : Option (Grid 12) := box27686_14_gram944_run0Rows.map Grid.ofRows
private theorem box27686_14_gram944_run0_eq : (box27686_14_gram942_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b961a58193987382732173914396719741a621762132a098409740914084a743a761a587a380a384939143904376a2a051a34150314031a62143a761a5a273a65363525371a34143a7527375a182a1a471a341)) = box27686_14_gram944_run0 := by decide +kernel

private def box27686_14_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram944_run0.bind (run row27686Orientation.signs 15 0x96b898b696718621762186b961a58193987382732173914396719741a621))).map Grid.toRows)
private def box27686_14_gram944_run32 : Option (Grid 12) := box27686_14_gram944_run32Rows.map Grid.ofRows
private theorem box27686_14_gram944_run32_eq : (box27686_14_gram944_run0.bind (run row27686Orientation.signs 15 0x96b898b696718621762186b961a58193987382732173914396719741a621)) = box27686_14_gram944_run32 := by decide +kernel

private theorem box27686_14_gram944_run : box27686_14_gram942_right.bind (run row27686Orientation.signs 47 0x96b898b696718621762186b961a58193987382732173914396719741a621762132a098409740914084a743a761a587a380a384939143904376a2a051a34150314031a62143a761a5a273a65363525371a34143a7527375a182a1a471a341) = box27686_14_gram944_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b696718621762186b961a58193987382732173914396719741a621762132a098409740914084a743a761a587a380a384939143904376a2a051a34150314031a62143a761a5a273a65363525371a34143a7527375a182a1a471a341 box27686_14_gram944_run0_eq (box27686_14_gram944_run32_eq)

def box27686_14_gram944 : Tree 12 := .close 47 0x96b898b696718621762186b961a58193987382732173914396719741a621762132a098409740914084a743a761a587a380a384939143904376a2a051a34150314031a62143a761a5a273a65363525371a34143a7527375a182a1a471a341
private theorem box27686_14_gram944_checked : box27686_14_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram942_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram944_run (by decide +kernel)

def box27686_14_gram942 : Tree 12 := .split 26 0x849363729840974091408493807376a2984084a787a3a2732173a0735371a341403132708073507375a1a4716371437197317031 1 10 (148617386513093) box27686_14_gram943 box27686_14_gram944
private theorem box27686_14_gram942_checked : box27686_14_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram938_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram942_run box27686_14_gram942_left_eq box27686_14_gram942_right_eq box27686_14_gram943_checked box27686_14_gram944_checked

def box27686_14_gram938 : Tree 12 := .split 2 0x91434371 1 7 (-79087867400196) box27686_14_gram939 box27686_14_gram942
private theorem box27686_14_gram938_checked : box27686_14_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram930_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram938_run box27686_14_gram938_left_eq box27686_14_gram938_right_eq box27686_14_gram939_checked box27686_14_gram942_checked

def box27686_14_gram930 : Tree 12 := .split 0 0x0 3 7 (51003243083561) box27686_14_gram931 box27686_14_gram938
theorem box27686_14_gram930_checked : box27686_14_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram920_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram930_run box27686_14_gram930_left_eq box27686_14_gram930_right_eq box27686_14_gram931_checked box27686_14_gram938_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

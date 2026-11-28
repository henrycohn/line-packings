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
private def box27686_29_gram2154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2153_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_29_gram2154_run0 : Option (Grid 12) := box27686_29_gram2154_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2154_run0_eq : (box27686_29_gram2153_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram2154_run0 := by decide +kernel

private theorem box27686_29_gram2154_run : box27686_29_gram2153_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram2154_run0 :=
  box27686_29_gram2154_run0_eq

private def box27686_29_gram2154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2154_run0 0 0 1 10 (153078703905422) false).map Grid.toRows)
private def box27686_29_gram2154_left : Option (Grid 12) := box27686_29_gram2154_leftRows.map Grid.ofRows
private theorem box27686_29_gram2154_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2154_run0 0 0 1 10 (153078703905422) false = box27686_29_gram2154_left := by decide +kernel

private def box27686_29_gram2154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2154_run0 0 0 1 10 (153078703905422) true).map Grid.toRows)
private def box27686_29_gram2154_right : Option (Grid 12) := box27686_29_gram2154_rightRows.map Grid.ofRows
private theorem box27686_29_gram2154_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2154_run0 0 0 1 10 (153078703905422) true = box27686_29_gram2154_right := by decide +kernel

private def box27686_29_gram2155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2154_left.bind (run row27686Orientation.signs 6 0x914087a3403143a787a1a471))).map Grid.toRows)
private def box27686_29_gram2155_run0 : Option (Grid 12) := box27686_29_gram2155_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2155_run0_eq : (box27686_29_gram2154_left.bind (run row27686Orientation.signs 6 0x914087a3403143a787a1a471)) = box27686_29_gram2155_run0 := by decide +kernel

private theorem box27686_29_gram2155_run : box27686_29_gram2154_left.bind (run row27686Orientation.signs 6 0x914087a3403143a787a1a471) = box27686_29_gram2155_run0 :=
  box27686_29_gram2155_run0_eq

private def box27686_29_gram2155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2155_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2155_left : Option (Grid 12) := box27686_29_gram2155_leftRows.map Grid.ofRows
private theorem box27686_29_gram2155_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2155_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2155_left := by decide +kernel

private def box27686_29_gram2155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2155_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2155_right : Option (Grid 12) := box27686_29_gram2155_rightRows.map Grid.ofRows
private theorem box27686_29_gram2155_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2155_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2155_right := by decide +kernel

private def box27686_29_gram2156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2155_left.bind (run row27686Orientation.signs 17 0x9840849380738471984087a3a341403184a780735073914375a1a471637143719741))).map Grid.toRows)
private def box27686_29_gram2156_run0 : Option (Grid 12) := box27686_29_gram2156_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2156_run0_eq : (box27686_29_gram2155_left.bind (run row27686Orientation.signs 17 0x9840849380738471984087a3a341403184a780735073914375a1a471637143719741)) = box27686_29_gram2156_run0 := by decide +kernel

private theorem box27686_29_gram2156_run : box27686_29_gram2155_left.bind (run row27686Orientation.signs 17 0x9840849380738471984087a3a341403184a780735073914375a1a471637143719741) = box27686_29_gram2156_run0 :=
  box27686_29_gram2156_run0_eq

private def box27686_29_gram2156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2156_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2156_left : Option (Grid 12) := box27686_29_gram2156_leftRows.map Grid.ofRows
private theorem box27686_29_gram2156_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2156_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2156_left := by decide +kernel

private def box27686_29_gram2156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2156_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2156_right : Option (Grid 12) := box27686_29_gram2156_rightRows.map Grid.ofRows
private theorem box27686_29_gram2156_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2156_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2156_right := by decide +kernel

private def box27686_29_gram2157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2156_left.bind (run row27686Orientation.signs 13 0xa94090a32173637240313270a940a07391435371437197317031))).map Grid.toRows)
private def box27686_29_gram2157_run0 : Option (Grid 12) := box27686_29_gram2157_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2157_run0_eq : (box27686_29_gram2156_left.bind (run row27686Orientation.signs 13 0xa94090a32173637240313270a940a07391435371437197317031)) = box27686_29_gram2157_run0 := by decide +kernel

private theorem box27686_29_gram2157_run : box27686_29_gram2156_left.bind (run row27686Orientation.signs 13 0xa94090a32173637240313270a940a07391435371437197317031) = box27686_29_gram2157_run0 :=
  box27686_29_gram2157_run0_eq

private def box27686_29_gram2157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2157_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2157_left : Option (Grid 12) := box27686_29_gram2157_leftRows.map Grid.ofRows
private theorem box27686_29_gram2157_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2157_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2157_left := by decide +kernel

private def box27686_29_gram2157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2157_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2157_right : Option (Grid 12) := box27686_29_gram2157_rightRows.map Grid.ofRows
private theorem box27686_29_gram2157_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2157_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2157_right := by decide +kernel

private def box27686_29_gram2158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2157_left.bind (run row27686Orientation.signs 32 0x63a996b898b69671862176216321a94086b996b861a5819398739671a621862176219740914086b961a596a390a3819398738273769263529671a0515031a62192a0a9409740914061a587a392a390a35273a073a653765363525371a341a940a675a273527375a1a471a371a341))).map Grid.toRows)
private def box27686_29_gram2158_run0 : Option (Grid 12) := box27686_29_gram2158_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2158_run0_eq : (box27686_29_gram2157_left.bind (run row27686Orientation.signs 32 0x63a996b898b69671862176216321a94086b996b861a5819398739671a621862176219740914086b961a596a390a3819398738273769263529671a0515031a62192a0a9409740914061a587a392a390a35273a073a653765363525371a341a940a675a273527375a1a471a371a341)) = box27686_29_gram2158_run0 := by decide +kernel

private def box27686_29_gram2158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2158_run0.bind (run row27686Orientation.signs 23 0x63a996b898b69671862176216321a94086b996b861a5819398739671a621862176219740914086b961a596a390a3))).map Grid.toRows)
private def box27686_29_gram2158_run32 : Option (Grid 12) := box27686_29_gram2158_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2158_run32_eq : (box27686_29_gram2158_run0.bind (run row27686Orientation.signs 23 0x63a996b898b69671862176216321a94086b996b861a5819398739671a621862176219740914086b961a596a390a3)) = box27686_29_gram2158_run32 := by decide +kernel

private theorem box27686_29_gram2158_run : box27686_29_gram2157_left.bind (run row27686Orientation.signs 55 0x63a996b898b69671862176216321a94086b996b861a5819398739671a621862176219740914086b961a596a390a3819398738273769263529671a0515031a62192a0a9409740914061a587a392a390a35273a073a653765363525371a341a940a675a273527375a1a471a371a341) = box27686_29_gram2158_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63a996b898b69671862176216321a94086b996b861a5819398739671a621862176219740914086b961a596a390a3819398738273769263529671a0515031a62192a0a9409740914061a587a392a390a35273a073a653765363525371a341a940a675a273527375a1a471a371a341 box27686_29_gram2158_run0_eq (box27686_29_gram2158_run32_eq)

def box27686_29_gram2158 : Tree 12 := .close 55 0x63a996b898b69671862176216321a94086b996b861a5819398739671a621862176219740914086b961a596a390a3819398738273769263529671a0515031a62192a0a9409740914061a587a392a390a35273a073a653765363525371a341a940a675a273527375a1a471a371a341
private theorem box27686_29_gram2158_checked : box27686_29_gram2158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2157_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2158_run (by decide +kernel)

private def box27686_29_gram2159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2157_right.bind (run row27686Orientation.signs 32 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a34150314031a62192a0a9409740914043a761a587a390a3a2735273a073a653769263525371a341403192a0a940974043a7a67590a3a2735273a07375a1a471a341))).map Grid.toRows)
private def box27686_29_gram2159_run0 : Option (Grid 12) := box27686_29_gram2159_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2159_run0_eq : (box27686_29_gram2157_right.bind (run row27686Orientation.signs 32 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a34150314031a62192a0a9409740914043a761a587a390a3a2735273a073a653769263525371a341403192a0a940974043a7a67590a3a2735273a07375a1a471a341)) = box27686_29_gram2159_run0 := by decide +kernel

private def box27686_29_gram2159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2159_run0.bind (run row27686Orientation.signs 32 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a341))).map Grid.toRows)
private def box27686_29_gram2159_run32 : Option (Grid 12) := box27686_29_gram2159_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2159_run32_eq : (box27686_29_gram2159_run0.bind (run row27686Orientation.signs 32 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a341)) = box27686_29_gram2159_run32 := by decide +kernel

private def box27686_29_gram2159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2159_run32.bind (run row27686Orientation.signs 3 0xa963a6536372))).map Grid.toRows)
private def box27686_29_gram2159_run64 : Option (Grid 12) := box27686_29_gram2159_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2159_run64_eq : (box27686_29_gram2159_run32.bind (run row27686Orientation.signs 3 0xa963a6536372)) = box27686_29_gram2159_run64 := by decide +kernel

private theorem box27686_29_gram2159_run : box27686_29_gram2157_right.bind (run row27686Orientation.signs 67 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a34150314031a62192a0a9409740914043a761a587a390a3a2735273a073a653769263525371a341403192a0a940974043a7a67590a3a2735273a07375a1a471a341) = box27686_29_gram2159_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a34150314031a62192a0a9409740914043a761a587a390a3a2735273a073a653769263525371a341403192a0a940974043a7a67590a3a2735273a07375a1a471a341 box27686_29_gram2159_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a341 box27686_29_gram2159_run32_eq (box27686_29_gram2159_run64_eq))

def box27686_29_gram2159 : Tree 12 := .close 67 0xa963a6536372a632769197617621a940974063a996b898b661a590a398739671a62186217621a9409740914086b961a596a390a38193987382739143769263529671a051a34150314031a62192a0a9409740914043a761a587a390a3a2735273a073a653769263525371a341403192a0a940974043a7a67590a3a2735273a07375a1a471a341
private theorem box27686_29_gram2159_checked : box27686_29_gram2159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2157_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2159_run (by decide +kernel)

def box27686_29_gram2157 : Tree 12 := .split 13 0xa94090a32173637240313270a940a07391435371437197317031 1 10 (147453632121714) box27686_29_gram2158 box27686_29_gram2159
private theorem box27686_29_gram2157_checked : box27686_29_gram2157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2156_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2157_run box27686_29_gram2157_left_eq box27686_29_gram2157_right_eq box27686_29_gram2158_checked box27686_29_gram2159_checked

private def box27686_29_gram2160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2156_right.bind (run row27686Orientation.signs 11 0x2173637240313270a940a07391436371537143717031))).map Grid.toRows)
private def box27686_29_gram2160_run0 : Option (Grid 12) := box27686_29_gram2160_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2160_run0_eq : (box27686_29_gram2156_right.bind (run row27686Orientation.signs 11 0x2173637240313270a940a07391436371537143717031)) = box27686_29_gram2160_run0 := by decide +kernel

private theorem box27686_29_gram2160_run : box27686_29_gram2156_right.bind (run row27686Orientation.signs 11 0x2173637240313270a940a07391436371537143717031) = box27686_29_gram2160_run0 :=
  box27686_29_gram2160_run0_eq

private def box27686_29_gram2160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2160_run0 0 0 1 10 (147453632121714) false).map Grid.toRows)
private def box27686_29_gram2160_left : Option (Grid 12) := box27686_29_gram2160_leftRows.map Grid.ofRows
private theorem box27686_29_gram2160_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2160_run0 0 0 1 10 (147453632121714) false = box27686_29_gram2160_left := by decide +kernel

private def box27686_29_gram2160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2160_run0 0 0 1 10 (147453632121714) true).map Grid.toRows)
private def box27686_29_gram2160_right : Option (Grid 12) := box27686_29_gram2160_rightRows.map Grid.ofRows
private theorem box27686_29_gram2160_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2160_run0 0 0 1 10 (147453632121714) true = box27686_29_gram2160_right := by decide +kernel

private def box27686_29_gram2161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2160_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621974086b961a596a390a381939873827376929671a0515031a621a9409740914061a587a392a390a3a983a653765363525371a34192a0a940a675a2735273a07375a182a1a471a341))).map Grid.toRows)
private def box27686_29_gram2161_run0 : Option (Grid 12) := box27686_29_gram2161_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2161_run0_eq : (box27686_29_gram2160_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621974086b961a596a390a381939873827376929671a0515031a621a9409740914061a587a392a390a3a983a653765363525371a34192a0a940a675a2735273a07375a182a1a471a341)) = box27686_29_gram2161_run0 := by decide +kernel

private def box27686_29_gram2161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2161_run0.bind (run row27686Orientation.signs 9 0x96b898b6967186217621974086b961a596a3))).map Grid.toRows)
private def box27686_29_gram2161_run32 : Option (Grid 12) := box27686_29_gram2161_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2161_run32_eq : (box27686_29_gram2161_run0.bind (run row27686Orientation.signs 9 0x96b898b6967186217621974086b961a596a3)) = box27686_29_gram2161_run32 := by decide +kernel

private theorem box27686_29_gram2161_run : box27686_29_gram2160_left.bind (run row27686Orientation.signs 41 0x96b898b6967186217621974086b961a596a390a381939873827376929671a0515031a621a9409740914061a587a392a390a3a983a653765363525371a34192a0a940a675a2735273a07375a182a1a471a341) = box27686_29_gram2161_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b6967186217621974086b961a596a390a381939873827376929671a0515031a621a9409740914061a587a392a390a3a983a653765363525371a34192a0a940a675a2735273a07375a182a1a471a341 box27686_29_gram2161_run0_eq (box27686_29_gram2161_run32_eq)

def box27686_29_gram2161 : Tree 12 := .close 41 0x96b898b6967186217621974086b961a596a390a381939873827376929671a0515031a621a9409740914061a587a392a390a3a983a653765363525371a34192a0a940a675a2735273a07375a182a1a471a341
private theorem box27686_29_gram2161_checked : box27686_29_gram2161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2160_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2161_run (by decide +kernel)

private def box27686_29_gram2162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2160_right.bind (run row27686Orientation.signs 32 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671a051a34150314031a62132a0a9409740914043a761a587a392a390a3a2735273a073a653765363525371a3414031a94043a7a67590a35273a07375a1a471a341))).map Grid.toRows)
private def box27686_29_gram2162_run0 : Option (Grid 12) := box27686_29_gram2162_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2162_run0_eq : (box27686_29_gram2160_right.bind (run row27686Orientation.signs 32 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671a051a34150314031a62132a0a9409740914043a761a587a392a390a3a2735273a073a653765363525371a3414031a94043a7a67590a35273a07375a1a471a341)) = box27686_29_gram2162_run0 := by decide +kernel

private def box27686_29_gram2162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2162_run0.bind (run row27686Orientation.signs 32 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671))).map Grid.toRows)
private def box27686_29_gram2162_run32 : Option (Grid 12) := box27686_29_gram2162_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2162_run32_eq : (box27686_29_gram2162_run0.bind (run row27686Orientation.signs 32 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671)) = box27686_29_gram2162_run32 := by decide +kernel

private def box27686_29_gram2162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2162_run32.bind (run row27686Orientation.signs 19 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b6))).map Grid.toRows)
private def box27686_29_gram2162_run64 : Option (Grid 12) := box27686_29_gram2162_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2162_run64_eq : (box27686_29_gram2162_run32.bind (run row27686Orientation.signs 19 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b6)) = box27686_29_gram2162_run64 := by decide +kernel

private theorem box27686_29_gram2162_run : box27686_29_gram2160_right.bind (run row27686Orientation.signs 83 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671a051a34150314031a62132a0a9409740914043a761a587a392a390a3a2735273a073a653765363525371a3414031a94043a7a67590a35273a07375a1a471a341) = box27686_29_gram2162_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671a051a34150314031a62132a0a9409740914043a761a587a392a390a3a2735273a073a653765363525371a3414031a94043a7a67590a35273a07375a1a471a341 box27686_29_gram2162_run0_eq (run_from_eq row27686Orientation.signs 32 19 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671 box27686_29_gram2162_run32_eq (box27686_29_gram2162_run64_eq))

def box27686_29_gram2162 : Tree 12 := .close 83 0x219661a5926596a3a6735263a65395627632967195717621632192a0a940974063a996b898b661a592a390a39873527391439671a3414031a6218621762132a0a9409740914086b943a761a587a396a390a381939873a27382732173a0739143769263529671a051a34150314031a62132a0a9409740914043a761a587a392a390a3a2735273a073a653765363525371a3414031a94043a7a67590a35273a07375a1a471a341
private theorem box27686_29_gram2162_checked : box27686_29_gram2162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2160_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2162_run (by decide +kernel)

def box27686_29_gram2160 : Tree 12 := .split 11 0x2173637240313270a940a07391436371537143717031 1 10 (147453632121714) box27686_29_gram2161 box27686_29_gram2162
private theorem box27686_29_gram2160_checked : box27686_29_gram2160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2156_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2160_run box27686_29_gram2160_left_eq box27686_29_gram2160_right_eq box27686_29_gram2161_checked box27686_29_gram2162_checked

def box27686_29_gram2156 : Tree 12 := .split 17 0x9840849380738471984087a3a341403184a780735073914375a1a471637143719741 3 7 (27254938469181) box27686_29_gram2157 box27686_29_gram2160
private theorem box27686_29_gram2156_checked : box27686_29_gram2156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2155_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2156_run box27686_29_gram2156_left_eq box27686_29_gram2156_right_eq box27686_29_gram2157_checked box27686_29_gram2160_checked

private def box27686_29_gram2163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2155_right.bind (run row27686Orientation.signs 14 0x8471a940984087a380a3a073a341403184a787a175a1a47143717031))).map Grid.toRows)
private def box27686_29_gram2163_run0 : Option (Grid 12) := box27686_29_gram2163_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2163_run0_eq : (box27686_29_gram2155_right.bind (run row27686Orientation.signs 14 0x8471a940984087a380a3a073a341403184a787a175a1a47143717031)) = box27686_29_gram2163_run0 := by decide +kernel

private theorem box27686_29_gram2163_run : box27686_29_gram2155_right.bind (run row27686Orientation.signs 14 0x8471a940984087a380a3a073a341403184a787a175a1a47143717031) = box27686_29_gram2163_run0 :=
  box27686_29_gram2163_run0_eq

private def box27686_29_gram2163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2163_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2163_left : Option (Grid 12) := box27686_29_gram2163_leftRows.map Grid.ofRows
private theorem box27686_29_gram2163_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2163_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2163_left := by decide +kernel

private def box27686_29_gram2163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2163_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2163_right : Option (Grid 12) := box27686_29_gram2163_rightRows.map Grid.ofRows
private theorem box27686_29_gram2163_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2163_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2163_right := by decide +kernel

private def box27686_29_gram2164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2163_left.bind (run row27686Orientation.signs 32 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a940974043a761a587a392a390a3a27381732173a073a65363525371a3419731403192a03270a940984087a375a390a384935273a0738073914363725371437170313270))).map Grid.toRows)
private def box27686_29_gram2164_run0 : Option (Grid 12) := box27686_29_gram2164_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2164_run0_eq : (box27686_29_gram2163_left.bind (run row27686Orientation.signs 32 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a940974043a761a587a392a390a3a27381732173a073a65363525371a3419731403192a03270a940984087a375a390a384935273a0738073914363725371437170313270)) = box27686_29_gram2164_run0 := by decide +kernel

private def box27686_29_gram2164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2164_run0.bind (run row27686Orientation.signs 32 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a9409740))).map Grid.toRows)
private def box27686_29_gram2164_run32 : Option (Grid 12) := box27686_29_gram2164_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2164_run32_eq : (box27686_29_gram2164_run0.bind (run row27686Orientation.signs 32 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a9409740)) = box27686_29_gram2164_run32 := by decide +kernel

private def box27686_29_gram2164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2164_run32.bind (run row27686Orientation.signs 31 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173))).map Grid.toRows)
private def box27686_29_gram2164_run64 : Option (Grid 12) := box27686_29_gram2164_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2164_run64_eq : (box27686_29_gram2164_run32.bind (run row27686Orientation.signs 31 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173)) = box27686_29_gram2164_run64 := by decide +kernel

private theorem box27686_29_gram2164_run : box27686_29_gram2163_left.bind (run row27686Orientation.signs 95 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a940974043a761a587a392a390a3a27381732173a073a65363525371a3419731403192a03270a940984087a375a390a384935273a0738073914363725371437170313270) = box27686_29_gram2164_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a940974043a761a587a392a390a3a27381732173a073a65363525371a3419731403192a03270a940984087a375a390a384935273a0738073914363725371437170313270 box27686_29_gram2164_run0_eq (run_from_eq row27686Orientation.signs 32 31 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a9409740 box27686_29_gram2164_run32_eq (box27686_29_gram2164_run64_eq))

def box27686_29_gram2164 : Tree 12 := .close 95 0x806363728072607276327691967182618621762186b963a996b863b8b39898b661a59671a62186217621a9409740914086b996b898b661a590a398738173807387a19671a62186217621a9409740914086b961a590a39873817387a19671a6217621a9409740914061a590a3827381739143769287a14031a621a940974043a761a587a392a390a3a27381732173a073a65363525371a3419731403192a03270a940984087a375a390a384935273a0738073914363725371437170313270
private theorem box27686_29_gram2164_checked : box27686_29_gram2164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2163_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2164_run (by decide +kernel)

private def box27686_29_gram2165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2163_right.bind (run row27686Orientation.signs 32 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a590a376929731a621a940974061a592a390a3a273827352732173a65391436352403192a03270a940984043a787a390a35273a073807363726371537170313270))).map Grid.toRows)
private def box27686_29_gram2165_run0 : Option (Grid 12) := box27686_29_gram2165_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2165_run0_eq : (box27686_29_gram2163_right.bind (run row27686Orientation.signs 32 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a590a376929731a621a940974061a592a390a3a273827352732173a65391436352403192a03270a940984043a787a390a35273a073807363726371537170313270)) = box27686_29_gram2165_run0 := by decide +kernel

private def box27686_29_gram2165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2165_run0.bind (run row27686Orientation.signs 32 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a5))).map Grid.toRows)
private def box27686_29_gram2165_run32 : Option (Grid 12) := box27686_29_gram2165_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2165_run32_eq : (box27686_29_gram2165_run0.bind (run row27686Orientation.signs 32 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a5)) = box27686_29_gram2165_run32 := by decide +kernel

private def box27686_29_gram2165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2165_run32.bind (run row27686Orientation.signs 8 0x926596836372956276919671957186b9))).map Grid.toRows)
private def box27686_29_gram2165_run64 : Option (Grid 12) := box27686_29_gram2165_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2165_run64_eq : (box27686_29_gram2165_run32.bind (run row27686Orientation.signs 8 0x926596836372956276919671957186b9)) = box27686_29_gram2165_run64 := by decide +kernel

private theorem box27686_29_gram2165_run : box27686_29_gram2163_right.bind (run row27686Orientation.signs 72 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a590a376929731a621a940974061a592a390a3a273827352732173a65391436352403192a03270a940984043a787a390a35273a073807363726371537170313270) = box27686_29_gram2165_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a590a376929731a621a940974061a592a390a3a273827352732173a65391436352403192a03270a940984043a787a390a35273a073807363726371537170313270 box27686_29_gram2165_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a5 box27686_29_gram2165_run32_eq (box27686_29_gram2165_run64_eq))

def box27686_29_gram2165 : Tree 12 := .close 72 0x926596836372956276919671957186b996b898b661a596719731a6218621762192a086b996b861a581939671a62186217621914086b961a592a390a38193987396719731a6217621a9409740914061a590a376929731a621a940974061a592a390a3a273827352732173a65391436352403192a03270a940984043a787a390a35273a073807363726371537170313270
private theorem box27686_29_gram2165_checked : box27686_29_gram2165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2163_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2165_run (by decide +kernel)

def box27686_29_gram2163 : Tree 12 := .split 14 0x8471a940984087a380a3a073a341403184a787a175a1a47143717031 3 7 (27254938469181) box27686_29_gram2164 box27686_29_gram2165
private theorem box27686_29_gram2163_checked : box27686_29_gram2163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2155_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2163_run box27686_29_gram2163_left_eq box27686_29_gram2163_right_eq box27686_29_gram2164_checked box27686_29_gram2165_checked

def box27686_29_gram2155 : Tree 12 := .split 6 0x914087a3403143a787a1a471 1 7 (-84480856542188) box27686_29_gram2156 box27686_29_gram2163
private theorem box27686_29_gram2155_checked : box27686_29_gram2155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2154_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2155_run box27686_29_gram2155_left_eq box27686_29_gram2155_right_eq box27686_29_gram2156_checked box27686_29_gram2163_checked

private def box27686_29_gram2166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2154_right.bind (run row27686Orientation.signs 26 0xa27332a0a273a341a031403132a043a787a3a27387a1a34132a043a781a3a273a073a34143a7a34143a7a34184a743a787a1a471))).map Grid.toRows)
private def box27686_29_gram2166_run0 : Option (Grid 12) := box27686_29_gram2166_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2166_run0_eq : (box27686_29_gram2154_right.bind (run row27686Orientation.signs 26 0xa27332a0a273a341a031403132a043a787a3a27387a1a34132a043a781a3a273a073a34143a7a34143a7a34184a743a787a1a471)) = box27686_29_gram2166_run0 := by decide +kernel

private theorem box27686_29_gram2166_run : box27686_29_gram2154_right.bind (run row27686Orientation.signs 26 0xa27332a0a273a341a031403132a043a787a3a27387a1a34132a043a781a3a273a073a34143a7a34143a7a34184a743a787a1a471) = box27686_29_gram2166_run0 :=
  box27686_29_gram2166_run0_eq

private def box27686_29_gram2166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2166_run0 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2166_left : Option (Grid 12) := box27686_29_gram2166_leftRows.map Grid.ofRows
private theorem box27686_29_gram2166_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2166_run0 0 0 1 7 (-84480856542188) false = box27686_29_gram2166_left := by decide +kernel

private def box27686_29_gram2166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2166_run0 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2166_right : Option (Grid 12) := box27686_29_gram2166_rightRows.map Grid.ofRows
private theorem box27686_29_gram2166_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2166_run0 0 0 1 7 (-84480856542188) true = box27686_29_gram2166_right := by decide +kernel

private def box27686_29_gram2167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2166_left.bind (run row27686Orientation.signs 10 0xa341a940984080a375a1a4718471637143719731))).map Grid.toRows)
private def box27686_29_gram2167_run0 : Option (Grid 12) := box27686_29_gram2167_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2167_run0_eq : (box27686_29_gram2166_left.bind (run row27686Orientation.signs 10 0xa341a940984080a375a1a4718471637143719731)) = box27686_29_gram2167_run0 := by decide +kernel

private theorem box27686_29_gram2167_run : box27686_29_gram2166_left.bind (run row27686Orientation.signs 10 0xa341a940984080a375a1a4718471637143719731) = box27686_29_gram2167_run0 :=
  box27686_29_gram2167_run0_eq

private def box27686_29_gram2167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2167_run0 0 0 3 7 (27254938469181) false).map Grid.toRows)
private def box27686_29_gram2167_left : Option (Grid 12) := box27686_29_gram2167_leftRows.map Grid.ofRows
private theorem box27686_29_gram2167_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2167_run0 0 0 3 7 (27254938469181) false = box27686_29_gram2167_left := by decide +kernel

private def box27686_29_gram2167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2167_run0 0 0 3 7 (27254938469181) true).map Grid.toRows)
private def box27686_29_gram2167_right : Option (Grid 12) := box27686_29_gram2167_rightRows.map Grid.ofRows
private theorem box27686_29_gram2167_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2167_run0 0 0 3 7 (27254938469181) true = box27686_29_gram2167_right := by decide +kernel

private def box27686_29_gram2168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2167_left.bind (run row27686Orientation.signs 32 0x5296527396719571762192a032a096b861a59873a62186219740914086b961a596a375a381a39873a27382732173a65391437692967263525371403132a0a940974043a7a67587a375a392a390a3a2735273a07363725371a341403132a03270a94043a775a390a3a07353717031))).map Grid.toRows)
private def box27686_29_gram2168_run0 : Option (Grid 12) := box27686_29_gram2168_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2168_run0_eq : (box27686_29_gram2167_left.bind (run row27686Orientation.signs 32 0x5296527396719571762192a032a096b861a59873a62186219740914086b961a596a375a381a39873a27382732173a65391437692967263525371403132a0a940974043a7a67587a375a392a390a3a2735273a07363725371a341403132a03270a94043a775a390a3a07353717031)) = box27686_29_gram2168_run0 := by decide +kernel

private def box27686_29_gram2168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2168_run0.bind (run row27686Orientation.signs 23 0x5296527396719571762192a032a096b861a59873a62186219740914086b961a596a375a381a39873a27382732173))).map Grid.toRows)
private def box27686_29_gram2168_run32 : Option (Grid 12) := box27686_29_gram2168_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2168_run32_eq : (box27686_29_gram2168_run0.bind (run row27686Orientation.signs 23 0x5296527396719571762192a032a096b861a59873a62186219740914086b961a596a375a381a39873a27382732173)) = box27686_29_gram2168_run32 := by decide +kernel

private theorem box27686_29_gram2168_run : box27686_29_gram2167_left.bind (run row27686Orientation.signs 55 0x5296527396719571762192a032a096b861a59873a62186219740914086b961a596a375a381a39873a27382732173a65391437692967263525371403132a0a940974043a7a67587a375a392a390a3a2735273a07363725371a341403132a03270a94043a775a390a3a07353717031) = box27686_29_gram2168_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x5296527396719571762192a032a096b861a59873a62186219740914086b961a596a375a381a39873a27382732173a65391437692967263525371403132a0a940974043a7a67587a375a392a390a3a2735273a07363725371a341403132a03270a94043a775a390a3a07353717031 box27686_29_gram2168_run0_eq (box27686_29_gram2168_run32_eq)

def box27686_29_gram2168 : Tree 12 := .close 55 0x5296527396719571762192a032a096b861a59873a62186219740914086b961a596a375a381a39873a27382732173a65391437692967263525371403132a0a940974043a7a67587a375a392a390a3a2735273a07363725371a341403132a03270a94043a775a390a3a07353717031
private theorem box27686_29_gram2168_checked : box27686_29_gram2168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2167_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2168_run (by decide +kernel)

private def box27686_29_gram2169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2167_right.bind (run row27686Orientation.signs 32 0x52969671957196b861a5a62186217621914086b961a5987396737692a62161a587a396a32173a653914396726352a940974092a381a390a3a273827352736372a341403192a032a03270a94043a7a67587a3a073637153717031))).map Grid.toRows)
private def box27686_29_gram2169_run0 : Option (Grid 12) := box27686_29_gram2169_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2169_run0_eq : (box27686_29_gram2167_right.bind (run row27686Orientation.signs 32 0x52969671957196b861a5a62186217621914086b961a5987396737692a62161a587a396a32173a653914396726352a940974092a381a390a3a273827352736372a341403192a032a03270a94043a7a67587a3a073637153717031)) = box27686_29_gram2169_run0 := by decide +kernel

private def box27686_29_gram2169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2169_run0.bind (run row27686Orientation.signs 13 0x52969671957196b861a5a62186217621914086b961a598739673))).map Grid.toRows)
private def box27686_29_gram2169_run32 : Option (Grid 12) := box27686_29_gram2169_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2169_run32_eq : (box27686_29_gram2169_run0.bind (run row27686Orientation.signs 13 0x52969671957196b861a5a62186217621914086b961a598739673)) = box27686_29_gram2169_run32 := by decide +kernel

private theorem box27686_29_gram2169_run : box27686_29_gram2167_right.bind (run row27686Orientation.signs 45 0x52969671957196b861a5a62186217621914086b961a5987396737692a62161a587a396a32173a653914396726352a940974092a381a390a3a273827352736372a341403192a032a03270a94043a7a67587a3a073637153717031) = box27686_29_gram2169_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52969671957196b861a5a62186217621914086b961a5987396737692a62161a587a396a32173a653914396726352a940974092a381a390a3a273827352736372a341403192a032a03270a94043a7a67587a3a073637153717031 box27686_29_gram2169_run0_eq (box27686_29_gram2169_run32_eq)

def box27686_29_gram2169 : Tree 12 := .close 45 0x52969671957196b861a5a62186217621914086b961a5987396737692a62161a587a396a32173a653914396726352a940974092a381a390a3a273827352736372a341403192a032a03270a94043a7a67587a3a073637153717031
private theorem box27686_29_gram2169_checked : box27686_29_gram2169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2167_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2169_run (by decide +kernel)

def box27686_29_gram2167 : Tree 12 := .split 10 0xa341a940984080a375a1a4718471637143719731 3 7 (27254938469181) box27686_29_gram2168 box27686_29_gram2169
private theorem box27686_29_gram2167_checked : box27686_29_gram2167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2166_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2167_run box27686_29_gram2167_left_eq box27686_29_gram2167_right_eq box27686_29_gram2168_checked box27686_29_gram2169_checked

private def box27686_29_gram2170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2166_right.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a2732173a073a653635287a1a341a031403132a0a94043a781a390a3a2735273a073914376a263725371a341403132a0a94084a743a7a273a07375a1a471703132a0))).map Grid.toRows)
private def box27686_29_gram2170_run0 : Option (Grid 12) := box27686_29_gram2170_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2170_run0_eq : (box27686_29_gram2166_right.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a2732173a073a653635287a1a341a031403132a0a94043a781a390a3a2735273a073914376a263725371a341403132a0a94084a743a7a273a07375a1a471703132a0)) = box27686_29_gram2170_run0 := by decide +kernel

private def box27686_29_gram2170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2170_run0.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a273))).map Grid.toRows)
private def box27686_29_gram2170_run32 : Option (Grid 12) := box27686_29_gram2170_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2170_run32_eq : (box27686_29_gram2170_run0.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a273)) = box27686_29_gram2170_run32 := by decide +kernel

private def box27686_29_gram2170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2170_run32.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a3))).map Grid.toRows)
private def box27686_29_gram2170_run64 : Option (Grid 12) := box27686_29_gram2170_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2170_run64_eq : (box27686_29_gram2170_run32.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a3)) = box27686_29_gram2170_run64 := by decide +kernel

private def box27686_29_gram2170_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2170_run64.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b9))).map Grid.toRows)
private def box27686_29_gram2170_run96 : Option (Grid 12) := box27686_29_gram2170_run96Rows.map Grid.ofRows
private theorem box27686_29_gram2170_run96_eq : (box27686_29_gram2170_run64.bind (run row27686Orientation.signs 32 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b9)) = box27686_29_gram2170_run96 := by decide +kernel

private def box27686_29_gram2170_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2170_run96.bind (run row27686Orientation.signs 4 0x76317690974063b9))).map Grid.toRows)
private def box27686_29_gram2170_run128 : Option (Grid 12) := box27686_29_gram2170_run128Rows.map Grid.ofRows
private theorem box27686_29_gram2170_run128_eq : (box27686_29_gram2170_run96.bind (run row27686Orientation.signs 4 0x76317690974063b9)) = box27686_29_gram2170_run128 := by decide +kernel

private theorem box27686_29_gram2170_run : box27686_29_gram2166_right.bind (run row27686Orientation.signs 132 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a2732173a073a653635287a1a341a031403132a0a94043a781a390a3a2735273a073914376a263725371a341403132a0a94084a743a7a273a07375a1a471703132a0) = box27686_29_gram2170_run128 :=
  run_from_eq row27686Orientation.signs 32 100 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a2732173a073a653635287a1a341a031403132a0a94043a781a390a3a2735273a073914376a263725371a341403132a0a94084a743a7a273a07375a1a471703132a0 box27686_29_gram2170_run0_eq (run_from_eq row27686Orientation.signs 32 68 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a273 box27686_29_gram2170_run32_eq (run_from_eq row27686Orientation.signs 32 36 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a3 box27686_29_gram2170_run64_eq (run_from_eq row27686Orientation.signs 32 4 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b9 box27686_29_gram2170_run96_eq (box27686_29_gram2170_run128_eq))))

def box27686_29_gram2170 : Tree 12 := .close 132 0x76317690974063b960a996b8b39898b661a590a360529671a341a621862186b996b898b661a597a3a273827352732173769296715371a621862192a032a0a94098409740914086b961a597a392a390a380a3a2738273217380739143769287a196718471a03150314031a62192a032a0a94098409740914043a761a597a387a375a392a381a390a380a38493a2732173a073807391437692967184715371a341a0314031a62192a032a0a94098409740914043a761a5a67597a387a375a392a381a390a380a3a2732173a073a653635287a1a341a031403132a0a94043a781a390a3a2735273a073914376a263725371a341403132a0a94084a743a7a273a07375a1a471703132a0
private theorem box27686_29_gram2170_checked : box27686_29_gram2170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2166_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2170_run (by decide +kernel)

def box27686_29_gram2166 : Tree 12 := .split 26 0xa27332a0a273a341a031403132a043a787a3a27387a1a34132a043a781a3a273a073a34143a7a34143a7a34184a743a787a1a471 1 7 (-84480856542188) box27686_29_gram2167 box27686_29_gram2170
private theorem box27686_29_gram2166_checked : box27686_29_gram2166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2154_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2166_run box27686_29_gram2166_left_eq box27686_29_gram2166_right_eq box27686_29_gram2167_checked box27686_29_gram2170_checked

def box27686_29_gram2154 : Tree 12 := .split 1 0x7031 1 10 (153078703905422) box27686_29_gram2155 box27686_29_gram2166
theorem box27686_29_gram2154_checked : box27686_29_gram2154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2153_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2154_run box27686_29_gram2154_left_eq box27686_29_gram2154_right_eq box27686_29_gram2155_checked box27686_29_gram2166_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

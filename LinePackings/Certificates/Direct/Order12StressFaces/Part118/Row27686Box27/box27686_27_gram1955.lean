module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1941_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031))).map Grid.toRows)
private def box27686_27_gram1955_run0 : Option (Grid 12) := box27686_27_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1955_run0_eq : (box27686_27_gram1941_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031)) = box27686_27_gram1955_run0 := by decide +kernel

private theorem box27686_27_gram1955_run : box27686_27_gram1941_right.bind (run row27686Orientation.signs 6 0x923040313270507343717031) = box27686_27_gram1955_run0 :=
  box27686_27_gram1955_run0_eq

private def box27686_27_gram1955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1955_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1955_left : Option (Grid 12) := box27686_27_gram1955_leftRows.map Grid.ofRows
private theorem box27686_27_gram1955_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1955_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1955_left := by decide +kernel

private def box27686_27_gram1955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1955_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1955_right : Option (Grid 12) := box27686_27_gram1955_rightRows.map Grid.ofRows
private theorem box27686_27_gram1955_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1955_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1955_right := by decide +kernel

private def box27686_27_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1955_left.bind (run row27686Orientation.signs 2 0x75a1a051))).map Grid.toRows)
private def box27686_27_gram1956_run0 : Option (Grid 12) := box27686_27_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1956_run0_eq : (box27686_27_gram1955_left.bind (run row27686Orientation.signs 2 0x75a1a051)) = box27686_27_gram1956_run0 := by decide +kernel

private theorem box27686_27_gram1956_run : box27686_27_gram1955_left.bind (run row27686Orientation.signs 2 0x75a1a051) = box27686_27_gram1956_run0 :=
  box27686_27_gram1956_run0_eq

private def box27686_27_gram1956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1956_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1956_left : Option (Grid 12) := box27686_27_gram1956_leftRows.map Grid.ofRows
private theorem box27686_27_gram1956_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1956_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1956_left := by decide +kernel

private def box27686_27_gram1956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1956_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1956_right : Option (Grid 12) := box27686_27_gram1956_rightRows.map Grid.ofRows
private theorem box27686_27_gram1956_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1956_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1956_right := by decide +kernel

private def box27686_27_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1956_left.bind (run row27686Orientation.signs 30 0x7193978387a191748193978387a1917481939783987391739740917497a387a3a983a34198a0a940984084a787a380a38493a073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1957_run0 : Option (Grid 12) := box27686_27_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1957_run0_eq : (box27686_27_gram1956_left.bind (run row27686Orientation.signs 30 0x7193978387a191748193978387a1917481939783987391739740917497a387a3a983a34198a0a940984084a787a380a38493a073a471a37143717031)) = box27686_27_gram1957_run0 := by decide +kernel

private theorem box27686_27_gram1957_run : box27686_27_gram1956_left.bind (run row27686Orientation.signs 30 0x7193978387a191748193978387a1917481939783987391739740917497a387a3a983a34198a0a940984084a787a380a38493a073a471a37143717031) = box27686_27_gram1957_run0 :=
  box27686_27_gram1957_run0_eq

def box27686_27_gram1957 : Tree 12 := .close 30 0x7193978387a191748193978387a1917481939783987391739740917497a387a3a983a34198a0a940984084a787a380a38493a073a471a37143717031
private theorem box27686_27_gram1957_checked : box27686_27_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1956_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1957_run (by decide +kernel)

private def box27686_27_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1956_right.bind (run row27686Orientation.signs 32 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471819391738073978387a184938193987398a0a9409740914087a352732173a07380735471a3414031327087a397539543914375a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram1958_run0 : Option (Grid 12) := box27686_27_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1958_run0_eq : (box27686_27_gram1956_right.bind (run row27686Orientation.signs 32 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471819391738073978387a184938193987398a0a9409740914087a352732173a07380735471a3414031327087a397539543914375a1a4715471a371537143717031)) = box27686_27_gram1958_run0 := by decide +kernel

private def box27686_27_gram1958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1958_run0.bind (run row27686Orientation.signs 32 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471))).map Grid.toRows)
private def box27686_27_gram1958_run32 : Option (Grid 12) := box27686_27_gram1958_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1958_run32_eq : (box27686_27_gram1958_run0.bind (run row27686Orientation.signs 32 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471)) = box27686_27_gram1958_run32 := by decide +kernel

private def box27686_27_gram1958_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1958_run32.bind (run row27686Orientation.signs 13 0x71527532327052b67094b584b481b281b5718571847182718741))).map Grid.toRows)
private def box27686_27_gram1958_run64 : Option (Grid 12) := box27686_27_gram1958_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1958_run64_eq : (box27686_27_gram1958_run32.bind (run row27686Orientation.signs 13 0x71527532327052b67094b584b481b281b5718571847182718741)) = box27686_27_gram1958_run64 := by decide +kernel

private theorem box27686_27_gram1958_run : box27686_27_gram1956_right.bind (run row27686Orientation.signs 77 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471819391738073978387a184938193987398a0a9409740914087a352732173a07380735471a3414031327087a397539543914375a1a4715471a371537143717031) = box27686_27_gram1958_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471819391738073978387a184938193987398a0a9409740914087a352732173a07380735471a3414031327087a397539543914375a1a4715471a371537143717031 box27686_27_gram1958_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471 box27686_27_gram1958_run32_eq (box27686_27_gram1958_run64_eq))

def box27686_27_gram1958 : Tree 12 := .close 77 0x71527532327052b67094b584b481b281b57185718471827187418490b198b184917481939783b18398738273807387a19741874190318193b783917384719174978387a19840b398819391738073874198409174978387a18471819391738073978387a184938193987398a0a9409740914087a352732173a07380735471a3414031327087a397539543914375a1a4715471a371537143717031
private theorem box27686_27_gram1958_checked : box27686_27_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1956_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1958_run (by decide +kernel)

def box27686_27_gram1956 : Tree 12 := .split 2 0x75a1a051 1 7 (-84162388267941) box27686_27_gram1957 box27686_27_gram1958
private theorem box27686_27_gram1956_checked : box27686_27_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1955_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1956_run box27686_27_gram1956_left_eq box27686_27_gram1956_right_eq box27686_27_gram1957_checked box27686_27_gram1958_checked

private def box27686_27_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1955_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_27_gram1959_run0 : Option (Grid 12) := box27686_27_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1959_run0_eq : (box27686_27_gram1955_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_27_gram1959_run0 := by decide +kernel

private theorem box27686_27_gram1959_run : box27686_27_gram1955_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_27_gram1959_run0 :=
  box27686_27_gram1959_run0_eq

private def box27686_27_gram1959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1959_run0 0 0 1 7 (-84162388267941) false).map Grid.toRows)
private def box27686_27_gram1959_left : Option (Grid 12) := box27686_27_gram1959_leftRows.map Grid.ofRows
private theorem box27686_27_gram1959_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1959_run0 0 0 1 7 (-84162388267941) false = box27686_27_gram1959_left := by decide +kernel

private def box27686_27_gram1959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1959_run0 0 0 1 7 (-84162388267941) true).map Grid.toRows)
private def box27686_27_gram1959_right : Option (Grid 12) := box27686_27_gram1959_rightRows.map Grid.ofRows
private theorem box27686_27_gram1959_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1959_run0 0 0 1 7 (-84162388267941) true = box27686_27_gram1959_right := by decide +kernel

private def box27686_27_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1959_left.bind (run row27686Orientation.signs 17 0x984084a787a380a38493a051a34150739853954375a1a47154715371437132717031))).map Grid.toRows)
private def box27686_27_gram1960_run0 : Option (Grid 12) := box27686_27_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1960_run0_eq : (box27686_27_gram1959_left.bind (run row27686Orientation.signs 17 0x984084a787a380a38493a051a34150739853954375a1a47154715371437132717031)) = box27686_27_gram1960_run0 := by decide +kernel

private theorem box27686_27_gram1960_run : box27686_27_gram1959_left.bind (run row27686Orientation.signs 17 0x984084a787a380a38493a051a34150739853954375a1a47154715371437132717031) = box27686_27_gram1960_run0 :=
  box27686_27_gram1960_run0_eq

private def box27686_27_gram1960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1960_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram1960_left : Option (Grid 12) := box27686_27_gram1960_leftRows.map Grid.ofRows
private theorem box27686_27_gram1960_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1960_run0 0 0 3 7 (61749709646715) false = box27686_27_gram1960_left := by decide +kernel

private def box27686_27_gram1960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1960_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram1960_right : Option (Grid 12) := box27686_27_gram1960_rightRows.map Grid.ofRows
private theorem box27686_27_gram1960_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1960_run0 0 0 3 7 (61749709646715) true = box27686_27_gram1960_right := by decide +kernel

private def box27686_27_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1960_left.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b183827391739073807384a0a9409740b39887938193978398739073974097a387a392a390a3a983a27352732173a0738073a34140313270a9408493a0739143537143717031))).map Grid.toRows)
private def box27686_27_gram1961_run0 : Option (Grid 12) := box27686_27_gram1961_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1961_run0_eq : (box27686_27_gram1960_left.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b183827391739073807384a0a9409740b39887938193978398739073974097a387a392a390a3a983a27352732173a0738073a34140313270a9408493a0739143537143717031)) = box27686_27_gram1961_run0 := by decide +kernel

private def box27686_27_gram1961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1961_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b18382739173))).map Grid.toRows)
private def box27686_27_gram1961_run32 : Option (Grid 12) := box27686_27_gram1961_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1961_run32_eq : (box27686_27_gram1961_run0.bind (run row27686Orientation.signs 32 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b18382739173)) = box27686_27_gram1961_run32 := by decide +kernel

private def box27686_27_gram1961_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1961_run32.bind (run row27686Orientation.signs 19 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6))).map Grid.toRows)
private def box27686_27_gram1961_run64 : Option (Grid 12) := box27686_27_gram1961_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1961_run64_eq : (box27686_27_gram1961_run32.bind (run row27686Orientation.signs 19 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6)) = box27686_27_gram1961_run64 := by decide +kernel

private theorem box27686_27_gram1961_run : box27686_27_gram1960_left.bind (run row27686Orientation.signs 83 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b183827391739073807384a0a9409740b39887938193978398739073974097a387a392a390a3a983a27352732173a0738073a34140313270a9408493a0739143537143717031) = box27686_27_gram1961_run64 :=
  run_from_eq row27686Orientation.signs 32 51 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b183827391739073807384a0a9409740b39887938193978398739073974097a387a392a390a3a983a27352732173a0738073a34140313270a9408493a0739143537143717031 box27686_27_gram1961_run0_eq (run_from_eq row27686Orientation.signs 32 19 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b18382739173 box27686_27_gram1961_run32_eq (box27686_27_gram1961_run64_eq))

def box27686_27_gram1961 : Tree 12 := .close 83 0xb753b562b732b28182b9b2a8b398b19852b6b175b26598a3b5738273ba92b7929740b7a852b6b2658793b573ba92b792b28192a0a940b398b19852b6b265b18498a3b57382739073b781b28184a0a9409740b398b198b18498a3b79387938193b183827391739073807384a0a9409740b39887938193978398739073974097a387a392a390a3a983a27352732173a0738073a34140313270a9408493a0739143537143717031
private theorem box27686_27_gram1961_checked : box27686_27_gram1961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1960_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1961_run (by decide +kernel)

private def box27686_27_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1960_right.bind (run row27686Orientation.signs 32 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073a65376536352874184a09740213087a38193a9839783a273527398436372a341403184a03270a67587a38493a073807391436371537143713271705175317031))).map Grid.toRows)
private def box27686_27_gram1962_run0 : Option (Grid 12) := box27686_27_gram1962_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1962_run0_eq : (box27686_27_gram1960_right.bind (run row27686Orientation.signs 32 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073a65376536352874184a09740213087a38193a9839783a273527398436372a341403184a03270a67587a38493a073807391436371537143713271705175317031)) = box27686_27_gram1962_run0 := by decide +kernel

private def box27686_27_gram1962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1962_run0.bind (run row27686Orientation.signs 32 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073))).map Grid.toRows)
private def box27686_27_gram1962_run32 : Option (Grid 12) := box27686_27_gram1962_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1962_run32_eq : (box27686_27_gram1962_run0.bind (run row27686Orientation.signs 32 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073)) = box27686_27_gram1962_run32 := by decide +kernel

private def box27686_27_gram1962_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1962_run32.bind (run row27686Orientation.signs 10 0xa693a963a653a3828261632186b963a996b861a5))).map Grid.toRows)
private def box27686_27_gram1962_run64 : Option (Grid 12) := box27686_27_gram1962_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1962_run64_eq : (box27686_27_gram1962_run32.bind (run row27686Orientation.signs 10 0xa693a963a653a3828261632186b963a996b861a5)) = box27686_27_gram1962_run64 := by decide +kernel

private theorem box27686_27_gram1962_run : box27686_27_gram1960_right.bind (run row27686Orientation.signs 74 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073a65376536352874184a09740213087a38193a9839783a273527398436372a341403184a03270a67587a38493a073807391436371537143713271705175317031) = box27686_27_gram1962_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073a65376536352874184a09740213087a38193a9839783a273527398436372a341403184a03270a67587a38493a073807391436371537143713271705175317031 box27686_27_gram1962_run0_eq (run_from_eq row27686Orientation.signs 32 10 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073 box27686_27_gram1962_run32_eq (box27686_27_gram1962_run64_eq))

def box27686_27_gram1962 : Tree 12 := .close 74 0xa693a963a653a3828261632186b963a996b861a59671a6218621762186b996b861a596a38273a6218621a940984086b961a596a390738073a62184a082a0a9409840974061a58793819397838273917390738073a65376536352874184a09740213087a38193a9839783a273527398436372a341403184a03270a67587a38493a073807391436371537143713271705175317031
private theorem box27686_27_gram1962_checked : box27686_27_gram1962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1960_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1962_run (by decide +kernel)

def box27686_27_gram1960 : Tree 12 := .split 17 0x984084a787a380a38493a051a34150739853954375a1a47154715371437132717031 3 7 (61749709646715) box27686_27_gram1961 box27686_27_gram1962
private theorem box27686_27_gram1960_checked : box27686_27_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1959_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1960_run box27686_27_gram1960_left_eq box27686_27_gram1960_right_eq box27686_27_gram1961_checked box27686_27_gram1962_checked

private def box27686_27_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1959_right.bind (run row27686Orientation.signs 19 0x98408493984084a787a380a3a051a34150314031a6759753954375a154a1a471637153714371))).map Grid.toRows)
private def box27686_27_gram1963_run0 : Option (Grid 12) := box27686_27_gram1963_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1963_run0_eq : (box27686_27_gram1959_right.bind (run row27686Orientation.signs 19 0x98408493984084a787a380a3a051a34150314031a6759753954375a154a1a471637153714371)) = box27686_27_gram1963_run0 := by decide +kernel

private theorem box27686_27_gram1963_run : box27686_27_gram1959_right.bind (run row27686Orientation.signs 19 0x98408493984084a787a380a3a051a34150314031a6759753954375a154a1a471637153714371) = box27686_27_gram1963_run0 :=
  box27686_27_gram1963_run0_eq

private def box27686_27_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1963_run0 0 0 3 7 (61749709646715) false).map Grid.toRows)
private def box27686_27_gram1963_left : Option (Grid 12) := box27686_27_gram1963_leftRows.map Grid.ofRows
private theorem box27686_27_gram1963_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1963_run0 0 0 3 7 (61749709646715) false = box27686_27_gram1963_left := by decide +kernel

private def box27686_27_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1963_run0 0 0 3 7 (61749709646715) true).map Grid.toRows)
private def box27686_27_gram1963_right : Option (Grid 12) := box27686_27_gram1963_rightRows.map Grid.ofRows
private theorem box27686_27_gram1963_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1963_run0 0 0 3 7 (61749709646715) true = box27686_27_gram1963_right := by decide +kernel

private def box27686_27_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1963_left.bind (run row27686Orientation.signs 25 0x635281939873527332a0a9409740914087a38793217390436372a051a3415031403132709740765391436372537143717031))).map Grid.toRows)
private def box27686_27_gram1964_run0 : Option (Grid 12) := box27686_27_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1964_run0_eq : (box27686_27_gram1963_left.bind (run row27686Orientation.signs 25 0x635281939873527332a0a9409740914087a38793217390436372a051a3415031403132709740765391436372537143717031)) = box27686_27_gram1964_run0 := by decide +kernel

private theorem box27686_27_gram1964_run : box27686_27_gram1963_left.bind (run row27686Orientation.signs 25 0x635281939873527332a0a9409740914087a38793217390436372a051a3415031403132709740765391436372537143717031) = box27686_27_gram1964_run0 :=
  box27686_27_gram1964_run0_eq

private def box27686_27_gram1964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1964_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram1964_left : Option (Grid 12) := box27686_27_gram1964_leftRows.map Grid.ofRows
private theorem box27686_27_gram1964_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1964_run0 0 0 1 10 (135538463514766) false = box27686_27_gram1964_left := by decide +kernel

private def box27686_27_gram1964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1964_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram1964_right : Option (Grid 12) := box27686_27_gram1964_rightRows.map Grid.ofRows
private theorem box27686_27_gram1964_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1964_run0 0 0 1 10 (135538463514766) true = box27686_27_gram1964_right := by decide +kernel

private def box27686_27_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1964_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a39571a6218621a940974086b996b861a598a396a390a38193a983a2738273917363525371a341a621862132a0a94061a5a67587a3819397839873a27382735273a65387a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1965_run0 : Option (Grid 12) := box27686_27_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1965_run0_eq : (box27686_27_gram1964_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a598a39571a6218621a940974086b996b861a598a396a390a38193a983a2738273917363525371a341a621862132a0a94061a5a67587a3819397839873a27382735273a65387a175a182a1a471a051a341)) = box27686_27_gram1965_run0 := by decide +kernel

private def box27686_27_gram1965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1965_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696a598a39571a6218621a940974086b996b8))).map Grid.toRows)
private def box27686_27_gram1965_run32 : Option (Grid 12) := box27686_27_gram1965_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1965_run32_eq : (box27686_27_gram1965_run0.bind (run row27686Orientation.signs 12 0x86b996b898b696a598a39571a6218621a940974086b996b8)) = box27686_27_gram1965_run32 := by decide +kernel

private theorem box27686_27_gram1965_run : box27686_27_gram1964_left.bind (run row27686Orientation.signs 44 0x86b996b898b696a598a39571a6218621a940974086b996b861a598a396a390a38193a983a2738273917363525371a341a621862132a0a94061a5a67587a3819397839873a27382735273a65387a175a182a1a471a051a341) = box27686_27_gram1965_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b696a598a39571a6218621a940974086b996b861a598a396a390a38193a983a2738273917363525371a341a621862132a0a94061a5a67587a3819397839873a27382735273a65387a175a182a1a471a051a341 box27686_27_gram1965_run0_eq (box27686_27_gram1965_run32_eq)

def box27686_27_gram1965 : Tree 12 := .close 44 0x86b996b898b696a598a39571a6218621a940974086b996b861a598a396a390a38193a983a2738273917363525371a341a621862132a0a94061a5a67587a3819397839873a27382735273a65387a175a182a1a471a051a341
private theorem box27686_27_gram1965_checked : box27686_27_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1964_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1965_run (by decide +kernel)

private def box27686_27_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1964_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598a3a983978396719571a34186217621a9409740914086b943a761a598a387a396a39783987382739143904376926352a3414031a62192a032a0a94043a761a5a67587a396a392a390a3a983a2735273a073a65375a182a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1966_run0 : Option (Grid 12) := box27686_27_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1966_run0_eq : (box27686_27_gram1964_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637598a3a983978396719571a34186217621a9409740914086b943a761a598a387a396a39783987382739143904376926352a3414031a62192a032a0a94043a761a5a67587a396a392a390a3a983a2735273a073a65375a182a1a471a051a341)) = box27686_27_gram1966_run0 := by decide +kernel

private def box27686_27_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1966_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675637598a3a983978396719571a34186217621a9409740914086b943a761a598a3))).map Grid.toRows)
private def box27686_27_gram1966_run32 : Option (Grid 12) := box27686_27_gram1966_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1966_run32_eq : (box27686_27_gram1966_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675637598a3a983978396719571a34186217621a9409740914086b943a761a598a3)) = box27686_27_gram1966_run32 := by decide +kernel

private theorem box27686_27_gram1966_run : box27686_27_gram1964_right.bind (run row27686Orientation.signs 53 0x63b996b8b39898b69675637598a3a983978396719571a34186217621a9409740914086b943a761a598a387a396a39783987382739143904376926352a3414031a62192a032a0a94043a761a5a67587a396a392a390a3a983a2735273a073a65375a182a1a471a051a341) = box27686_27_gram1966_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b69675637598a3a983978396719571a34186217621a9409740914086b943a761a598a387a396a39783987382739143904376926352a3414031a62192a032a0a94043a761a5a67587a396a392a390a3a983a2735273a073a65375a182a1a471a051a341 box27686_27_gram1966_run0_eq (box27686_27_gram1966_run32_eq)

def box27686_27_gram1966 : Tree 12 := .close 53 0x63b996b8b39898b69675637598a3a983978396719571a34186217621a9409740914086b943a761a598a387a396a39783987382739143904376926352a3414031a62192a032a0a94043a761a5a67587a396a392a390a3a983a2735273a073a65375a182a1a471a051a341
private theorem box27686_27_gram1966_checked : box27686_27_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1964_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1966_run (by decide +kernel)

def box27686_27_gram1964 : Tree 12 := .split 25 0x635281939873527332a0a9409740914087a38793217390436372a051a3415031403132709740765391436372537143717031 1 10 (135538463514766) box27686_27_gram1965 box27686_27_gram1966
private theorem box27686_27_gram1964_checked : box27686_27_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1963_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1964_run box27686_27_gram1964_left_eq box27686_27_gram1964_right_eq box27686_27_gram1965_checked box27686_27_gram1966_checked

private def box27686_27_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1963_right.bind (run row27686Orientation.signs 18 0x819398739740217390436372503140313270984084a787a39143a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram1967_run0 : Option (Grid 12) := box27686_27_gram1967_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1967_run0_eq : (box27686_27_gram1963_right.bind (run row27686Orientation.signs 18 0x819398739740217390436372503140313270984084a787a39143a3716371537143717031)) = box27686_27_gram1967_run0 := by decide +kernel

private theorem box27686_27_gram1967_run : box27686_27_gram1963_right.bind (run row27686Orientation.signs 18 0x819398739740217390436372503140313270984084a787a39143a3716371537143717031) = box27686_27_gram1967_run0 :=
  box27686_27_gram1967_run0_eq

private def box27686_27_gram1967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1967_run0 0 0 1 10 (135538463514766) false).map Grid.toRows)
private def box27686_27_gram1967_left : Option (Grid 12) := box27686_27_gram1967_leftRows.map Grid.ofRows
private theorem box27686_27_gram1967_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1967_run0 0 0 1 10 (135538463514766) false = box27686_27_gram1967_left := by decide +kernel

private def box27686_27_gram1967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1967_run0 0 0 1 10 (135538463514766) true).map Grid.toRows)
private def box27686_27_gram1967_right : Option (Grid 12) := box27686_27_gram1967_rightRows.map Grid.ofRows
private theorem box27686_27_gram1967_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1967_run0 0 0 1 10 (135538463514766) true = box27686_27_gram1967_right := by decide +kernel

private def box27686_27_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1967_left.bind (run row27686Orientation.signs 32 0x826121a086b996b861a598a396a3a9838273635287a1a051a3415031a6218621a94086b943a761a598a396a390a38193a983a273827352739173a653914363525371a34132a0a94043a7a67597839873527387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram1968_run0 : Option (Grid 12) := box27686_27_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1968_run0_eq : (box27686_27_gram1967_left.bind (run row27686Orientation.signs 32 0x826121a086b996b861a598a396a3a9838273635287a1a051a3415031a6218621a94086b943a761a598a396a390a38193a983a273827352739173a653914363525371a34132a0a94043a7a67597839873527387a175a182a1a471a371a051)) = box27686_27_gram1968_run0 := by decide +kernel

private def box27686_27_gram1968_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1968_run0.bind (run row27686Orientation.signs 15 0x826121a086b996b861a598a396a3a9838273635287a1a051a3415031a621))).map Grid.toRows)
private def box27686_27_gram1968_run32 : Option (Grid 12) := box27686_27_gram1968_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1968_run32_eq : (box27686_27_gram1968_run0.bind (run row27686Orientation.signs 15 0x826121a086b996b861a598a396a3a9838273635287a1a051a3415031a621)) = box27686_27_gram1968_run32 := by decide +kernel

private theorem box27686_27_gram1968_run : box27686_27_gram1967_left.bind (run row27686Orientation.signs 47 0x826121a086b996b861a598a396a3a9838273635287a1a051a3415031a6218621a94086b943a761a598a396a390a38193a983a273827352739173a653914363525371a34132a0a94043a7a67597839873527387a175a182a1a471a371a051) = box27686_27_gram1968_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826121a086b996b861a598a396a3a9838273635287a1a051a3415031a6218621a94086b943a761a598a396a390a38193a983a273827352739173a653914363525371a34132a0a94043a7a67597839873527387a175a182a1a471a371a051 box27686_27_gram1968_run0_eq (box27686_27_gram1968_run32_eq)

def box27686_27_gram1968 : Tree 12 := .close 47 0x826121a086b996b861a598a396a3a9838273635287a1a051a3415031a6218621a94086b943a761a598a396a390a38193a983a273827352739173a653914363525371a34132a0a94043a7a67597839873527387a175a182a1a471a371a051
private theorem box27686_27_gram1968_checked : box27686_27_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1967_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1968_run (by decide +kernel)

private def box27686_27_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1967_right.bind (run row27686Orientation.signs 32 0x976597a396a395a3a983a38295627632826192a032a021a0a94086b963a996b861a598a396a3a9839873a2738273a051a34150314031a6218621a940974086b943a761a587a396a392a38193a9839873a2738273a073a65376539143904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1969_run0 : Option (Grid 12) := box27686_27_gram1969_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1969_run0_eq : (box27686_27_gram1967_right.bind (run row27686Orientation.signs 32 0x976597a396a395a3a983a38295627632826192a032a021a0a94086b963a996b861a598a396a3a9839873a2738273a051a34150314031a6218621a940974086b943a761a587a396a392a38193a9839873a2738273a073a65376539143904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a051a341)) = box27686_27_gram1969_run0 := by decide +kernel

private def box27686_27_gram1969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1969_run0.bind (run row27686Orientation.signs 31 0x976597a396a395a3a983a38295627632826192a032a021a0a94086b963a996b861a598a396a3a9839873a2738273a051a34150314031a6218621a9409740))).map Grid.toRows)
private def box27686_27_gram1969_run32 : Option (Grid 12) := box27686_27_gram1969_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1969_run32_eq : (box27686_27_gram1969_run0.bind (run row27686Orientation.signs 31 0x976597a396a395a3a983a38295627632826192a032a021a0a94086b963a996b861a598a396a3a9839873a2738273a051a34150314031a6218621a9409740)) = box27686_27_gram1969_run32 := by decide +kernel

private theorem box27686_27_gram1969_run : box27686_27_gram1967_right.bind (run row27686Orientation.signs 63 0x976597a396a395a3a983a38295627632826192a032a021a0a94086b963a996b861a598a396a3a9839873a2738273a051a34150314031a6218621a940974086b943a761a587a396a392a38193a9839873a2738273a073a65376539143904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a051a341) = box27686_27_gram1969_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x976597a396a395a3a983a38295627632826192a032a021a0a94086b963a996b861a598a396a3a9839873a2738273a051a34150314031a6218621a940974086b943a761a587a396a392a38193a9839873a2738273a073a65376539143904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a051a341 box27686_27_gram1969_run0_eq (box27686_27_gram1969_run32_eq)

def box27686_27_gram1969 : Tree 12 := .close 63 0x976597a396a395a3a983a38295627632826192a032a021a0a94086b963a996b861a598a396a3a9839873a2738273a051a34150314031a6218621a940974086b943a761a587a396a392a38193a9839873a2738273a073a65376539143904363525371a341403132a0a94043a7a67587a35273a07375a182a1a471a051a341
private theorem box27686_27_gram1969_checked : box27686_27_gram1969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1967_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1969_run (by decide +kernel)

def box27686_27_gram1967 : Tree 12 := .split 18 0x819398739740217390436372503140313270984084a787a39143a3716371537143717031 1 10 (135538463514766) box27686_27_gram1968 box27686_27_gram1969
private theorem box27686_27_gram1967_checked : box27686_27_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1963_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1967_run box27686_27_gram1967_left_eq box27686_27_gram1967_right_eq box27686_27_gram1968_checked box27686_27_gram1969_checked

def box27686_27_gram1963 : Tree 12 := .split 19 0x98408493984084a787a380a3a051a34150314031a6759753954375a154a1a471637153714371 3 7 (61749709646715) box27686_27_gram1964 box27686_27_gram1967
private theorem box27686_27_gram1963_checked : box27686_27_gram1963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1959_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1963_run box27686_27_gram1963_left_eq box27686_27_gram1963_right_eq box27686_27_gram1964_checked box27686_27_gram1967_checked

def box27686_27_gram1959 : Tree 12 := .split 1 0x75a1 1 7 (-84162388267941) box27686_27_gram1960 box27686_27_gram1963
private theorem box27686_27_gram1959_checked : box27686_27_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1955_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1959_run box27686_27_gram1959_left_eq box27686_27_gram1959_right_eq box27686_27_gram1960_checked box27686_27_gram1963_checked

def box27686_27_gram1955 : Tree 12 := .split 6 0x923040313270507343717031 1 10 (129890654105473) box27686_27_gram1956 box27686_27_gram1959
theorem box27686_27_gram1955_checked : box27686_27_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1941_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1955_run box27686_27_gram1955_left_eq box27686_27_gram1955_right_eq box27686_27_gram1956_checked box27686_27_gram1959_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

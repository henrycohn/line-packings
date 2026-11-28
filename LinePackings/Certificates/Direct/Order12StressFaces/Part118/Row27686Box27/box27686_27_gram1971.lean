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
private def box27686_27_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1970_left.bind (run row27686Orientation.signs 10 0x321043515471507375a1a4713271973175317031))).map Grid.toRows)
private def box27686_27_gram1971_run0 : Option (Grid 12) := box27686_27_gram1971_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1971_run0_eq : (box27686_27_gram1970_left.bind (run row27686Orientation.signs 10 0x321043515471507375a1a4713271973175317031)) = box27686_27_gram1971_run0 := by decide +kernel

private theorem box27686_27_gram1971_run : box27686_27_gram1970_left.bind (run row27686Orientation.signs 10 0x321043515471507375a1a4713271973175317031) = box27686_27_gram1971_run0 :=
  box27686_27_gram1971_run0_eq

private def box27686_27_gram1971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1971_run0 0 0 3 7 (55861298599161) false).map Grid.toRows)
private def box27686_27_gram1971_left : Option (Grid 12) := box27686_27_gram1971_leftRows.map Grid.ofRows
private theorem box27686_27_gram1971_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1971_run0 0 0 3 7 (55861298599161) false = box27686_27_gram1971_left := by decide +kernel

private def box27686_27_gram1971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1971_run0 0 0 3 7 (55861298599161) true).map Grid.toRows)
private def box27686_27_gram1971_right : Option (Grid 12) := box27686_27_gram1971_rightRows.map Grid.ofRows
private theorem box27686_27_gram1971_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1971_run0 0 0 3 7 (55861298599161) true = box27686_27_gram1971_right := by decide +kernel

private def box27686_27_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1971_left.bind (run row27686Orientation.signs 2 0x91734371))).map Grid.toRows)
private def box27686_27_gram1972_run0 : Option (Grid 12) := box27686_27_gram1972_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1972_run0_eq : (box27686_27_gram1971_left.bind (run row27686Orientation.signs 2 0x91734371)) = box27686_27_gram1972_run0 := by decide +kernel

private theorem box27686_27_gram1972_run : box27686_27_gram1971_left.bind (run row27686Orientation.signs 2 0x91734371) = box27686_27_gram1972_run0 :=
  box27686_27_gram1972_run0_eq

private def box27686_27_gram1972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1972_run0 0 0 1 10 (152481891742644) false).map Grid.toRows)
private def box27686_27_gram1972_left : Option (Grid 12) := box27686_27_gram1972_leftRows.map Grid.ofRows
private theorem box27686_27_gram1972_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1972_run0 0 0 1 10 (152481891742644) false = box27686_27_gram1972_left := by decide +kernel

private def box27686_27_gram1972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1972_run0 0 0 1 10 (152481891742644) true).map Grid.toRows)
private def box27686_27_gram1972_right : Option (Grid 12) := box27686_27_gram1972_rightRows.map Grid.ofRows
private theorem box27686_27_gram1972_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1972_run0 0 0 1 10 (152481891742644) true = box27686_27_gram1972_right := by decide +kernel

private def box27686_27_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1972_left.bind (run row27686Orientation.signs 4 0xa273a341a471a051))).map Grid.toRows)
private def box27686_27_gram1973_run0 : Option (Grid 12) := box27686_27_gram1973_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1973_run0_eq : (box27686_27_gram1972_left.bind (run row27686Orientation.signs 4 0xa273a341a471a051)) = box27686_27_gram1973_run0 := by decide +kernel

private theorem box27686_27_gram1973_run : box27686_27_gram1972_left.bind (run row27686Orientation.signs 4 0xa273a341a471a051) = box27686_27_gram1973_run0 :=
  box27686_27_gram1973_run0_eq

private def box27686_27_gram1973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1973_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1973_left : Option (Grid 12) := box27686_27_gram1973_leftRows.map Grid.ofRows
private theorem box27686_27_gram1973_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1973_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1973_left := by decide +kernel

private def box27686_27_gram1973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1973_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1973_right : Option (Grid 12) := box27686_27_gram1973_rightRows.map Grid.ofRows
private theorem box27686_27_gram1973_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1973_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1973_right := by decide +kernel

private def box27686_27_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1973_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_27_gram1974_run0 : Option (Grid 12) := box27686_27_gram1974_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1974_run0_eq : (box27686_27_gram1973_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_27_gram1974_run0 := by decide +kernel

private theorem box27686_27_gram1974_run : box27686_27_gram1973_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_27_gram1974_run0 :=
  box27686_27_gram1974_run0_eq

def box27686_27_gram1974 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_27_gram1974_checked : box27686_27_gram1974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1973_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1974_run (by decide +kernel)

private def box27686_27_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1973_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a090a3a273a94090a3a98350313270a9409840974084a787a380a3927353717051a3415031403132a0a273a07375a154a1a47153714371703132a0))).map Grid.toRows)
private def box27686_27_gram1975_run0 : Option (Grid 12) := box27686_27_gram1975_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1975_run0_eq : (box27686_27_gram1973_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a090a3a273a94090a3a98350313270a9409840974084a787a380a3927353717051a3415031403132a0a273a07375a154a1a47153714371703132a0)) = box27686_27_gram1975_run0 := by decide +kernel

private def box27686_27_gram1975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1975_run0.bind (run row27686Orientation.signs 3 0xa27332a0a273))).map Grid.toRows)
private def box27686_27_gram1975_run32 : Option (Grid 12) := box27686_27_gram1975_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1975_run32_eq : (box27686_27_gram1975_run0.bind (run row27686Orientation.signs 3 0xa27332a0a273)) = box27686_27_gram1975_run32 := by decide +kernel

private theorem box27686_27_gram1975_run : box27686_27_gram1973_right.bind (run row27686Orientation.signs 35 0xa27332a0a27332a0a27332a090a3a273a94090a3a98350313270a9409840974084a787a380a3927353717051a3415031403132a0a273a07375a154a1a47153714371703132a0) = box27686_27_gram1975_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xa27332a0a27332a0a27332a090a3a273a94090a3a98350313270a9409840974084a787a380a3927353717051a3415031403132a0a273a07375a154a1a47153714371703132a0 box27686_27_gram1975_run0_eq (box27686_27_gram1975_run32_eq)

private def box27686_27_gram1975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1975_run32 0 0 3 7 (49972887551607) false).map Grid.toRows)
private def box27686_27_gram1975_left : Option (Grid 12) := box27686_27_gram1975_leftRows.map Grid.ofRows
private theorem box27686_27_gram1975_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1975_run32 0 0 3 7 (49972887551607) false = box27686_27_gram1975_left := by decide +kernel

private def box27686_27_gram1975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1975_run32 0 0 3 7 (49972887551607) true).map Grid.toRows)
private def box27686_27_gram1975_right : Option (Grid 12) := box27686_27_gram1975_rightRows.map Grid.ofRows
private theorem box27686_27_gram1975_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1975_run32 0 0 3 7 (49972887551607) true = box27686_27_gram1975_right := by decide +kernel

private def box27686_27_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1975_left.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a27391732173a62132a021a0a9409740b3a9b39897a387a390a38193a9839873a273a0736152a341403132a0a940974087a38493a27352732173a07391434371703132a0))).map Grid.toRows)
private def box27686_27_gram1976_run0 : Option (Grid 12) := box27686_27_gram1976_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1976_run0_eq : (box27686_27_gram1975_left.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a27391732173a62132a021a0a9409740b3a9b39897a387a390a38193a9839873a273a0736152a341403132a0a940974087a38493a27352732173a07391434371703132a0)) = box27686_27_gram1976_run0 := by decide +kernel

private def box27686_27_gram1976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1976_run0.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a2739173))).map Grid.toRows)
private def box27686_27_gram1976_run32 : Option (Grid 12) := box27686_27_gram1976_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1976_run32_eq : (box27686_27_gram1976_run0.bind (run row27686Orientation.signs 32 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a2739173)) = box27686_27_gram1976_run32 := by decide +kernel

private def box27686_27_gram1976_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1976_run32.bind (run row27686Orientation.signs 14 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b198))).map Grid.toRows)
private def box27686_27_gram1976_run64 : Option (Grid 12) := box27686_27_gram1976_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1976_run64_eq : (box27686_27_gram1976_run32.bind (run row27686Orientation.signs 14 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b198)) = box27686_27_gram1976_run64 := by decide +kernel

private theorem box27686_27_gram1976_run : box27686_27_gram1975_left.bind (run row27686Orientation.signs 78 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a27391732173a62132a021a0a9409740b3a9b39897a387a390a38193a9839873a273a0736152a341403132a0a940974087a38493a27352732173a07391434371703132a0) = box27686_27_gram1976_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a27391732173a62132a021a0a9409740b3a9b39897a387a390a38193a9839873a273a0736152a341403132a0a940974087a38493a27352732173a07391434371703132a0 box27686_27_gram1976_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a2739173 box27686_27_gram1976_run32_eq (box27686_27_gram1976_run64_eq))

def box27686_27_gram1976 : Tree 12 := .close 78 0xb065b094b573b753b453b562b3526052b732b481b261b2a8b398b19852b661a5b175b265b184b7a3b2a39873b573a273827352732173ba81b7818271a62132a09740b7a8b398b19861a590a387938193ba83b183b0839873a27391732173a62132a021a0a9409740b3a9b39897a387a390a38193a9839873a273a0736152a341403132a0a940974087a38493a27352732173a07391434371703132a0
private theorem box27686_27_gram1976_checked : box27686_27_gram1976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1975_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1976_run (by decide +kernel)

private def box27686_27_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1975_right.bind (run row27686Orientation.signs 32 0x95639653956296717621632163a996b896a561a592a398739573a621862182a032a0a940974086b961a596a39873a2738273527321738073a65363529571403132a0a9409740a67587a381939873a27352739173765391436372637153714371327170517531703132a0))).map Grid.toRows)
private def box27686_27_gram1977_run0 : Option (Grid 12) := box27686_27_gram1977_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1977_run0_eq : (box27686_27_gram1975_right.bind (run row27686Orientation.signs 32 0x95639653956296717621632163a996b896a561a592a398739573a621862182a032a0a940974086b961a596a39873a2738273527321738073a65363529571403132a0a9409740a67587a381939873a27352739173765391436372637153714371327170517531703132a0)) = box27686_27_gram1977_run0 := by decide +kernel

private def box27686_27_gram1977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1977_run0.bind (run row27686Orientation.signs 21 0x95639653956296717621632163a996b896a561a592a398739573a621862182a032a0a940974086b961a5))).map Grid.toRows)
private def box27686_27_gram1977_run32 : Option (Grid 12) := box27686_27_gram1977_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1977_run32_eq : (box27686_27_gram1977_run0.bind (run row27686Orientation.signs 21 0x95639653956296717621632163a996b896a561a592a398739573a621862182a032a0a940974086b961a5)) = box27686_27_gram1977_run32 := by decide +kernel

private theorem box27686_27_gram1977_run : box27686_27_gram1975_right.bind (run row27686Orientation.signs 53 0x95639653956296717621632163a996b896a561a592a398739573a621862182a032a0a940974086b961a596a39873a2738273527321738073a65363529571403132a0a9409740a67587a381939873a27352739173765391436372637153714371327170517531703132a0) = box27686_27_gram1977_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x95639653956296717621632163a996b896a561a592a398739573a621862182a032a0a940974086b961a596a39873a2738273527321738073a65363529571403132a0a9409740a67587a381939873a27352739173765391436372637153714371327170517531703132a0 box27686_27_gram1977_run0_eq (box27686_27_gram1977_run32_eq)

def box27686_27_gram1977 : Tree 12 := .close 53 0x95639653956296717621632163a996b896a561a592a398739573a621862182a032a0a940974086b961a596a39873a2738273527321738073a65363529571403132a0a9409740a67587a381939873a27352739173765391436372637153714371327170517531703132a0
private theorem box27686_27_gram1977_checked : box27686_27_gram1977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1975_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1977_run (by decide +kernel)

def box27686_27_gram1975 : Tree 12 := .split 35 0xa27332a0a27332a0a27332a090a3a273a94090a3a98350313270a9409840974084a787a380a3927353717051a3415031403132a0a273a07375a154a1a47153714371703132a0 3 7 (49972887551607) box27686_27_gram1976 box27686_27_gram1977
private theorem box27686_27_gram1975_checked : box27686_27_gram1975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1973_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1975_run box27686_27_gram1975_left_eq box27686_27_gram1975_right_eq box27686_27_gram1976_checked box27686_27_gram1977_checked

def box27686_27_gram1973 : Tree 12 := .split 4 0xa273a341a471a051 1 7 (-106535309679835) box27686_27_gram1974 box27686_27_gram1975
private theorem box27686_27_gram1973_checked : box27686_27_gram1973.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1972_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1973_run box27686_27_gram1973_left_eq box27686_27_gram1973_right_eq box27686_27_gram1974_checked box27686_27_gram1975_checked

private def box27686_27_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1972_right.bind (run row27686Orientation.signs 32 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a787a375a3a273a073a34132a0984084a787a38493a273807353714351a34140313270984084a743a761a5a67587a380a370a3a07375a154a180a1a471a051a341))).map Grid.toRows)
private def box27686_27_gram1978_run0 : Option (Grid 12) := box27686_27_gram1978_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1978_run0_eq : (box27686_27_gram1972_right.bind (run row27686Orientation.signs 32 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a787a375a3a273a073a34132a0984084a787a38493a273807353714351a34140313270984084a743a761a5a67587a380a370a3a07375a154a180a1a471a051a341)) = box27686_27_gram1978_run0 := by decide +kernel

private def box27686_27_gram1978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1978_run0.bind (run row27686Orientation.signs 32 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a7))).map Grid.toRows)
private def box27686_27_gram1978_run32 : Option (Grid 12) := box27686_27_gram1978_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1978_run32_eq : (box27686_27_gram1978_run0.bind (run row27686Orientation.signs 32 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a7)) = box27686_27_gram1978_run32 := by decide +kernel

private def box27686_27_gram1978_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1978_run32.bind (run row27686Orientation.signs 23 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a5))).map Grid.toRows)
private def box27686_27_gram1978_run64 : Option (Grid 12) := box27686_27_gram1978_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1978_run64_eq : (box27686_27_gram1978_run32.bind (run row27686Orientation.signs 23 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a5)) = box27686_27_gram1978_run64 := by decide +kernel

private theorem box27686_27_gram1978_run : box27686_27_gram1972_right.bind (run row27686Orientation.signs 87 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a787a375a3a273a073a34132a0984084a787a38493a273807353714351a34140313270984084a743a761a5a67587a380a370a3a07375a154a180a1a471a051a341) = box27686_27_gram1978_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a787a375a3a273a073a34132a0984084a787a38493a273807353714351a34140313270984084a743a761a5a67587a380a370a3a07375a154a180a1a471a051a341 box27686_27_gram1978_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a7 box27686_27_gram1978_run32_eq (box27686_27_gram1978_run64_eq))

private def box27686_27_gram1978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1978_run64 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1978_left : Option (Grid 12) := box27686_27_gram1978_leftRows.map Grid.ofRows
private theorem box27686_27_gram1978_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1978_run64 0 0 1 7 (-106535309679835) false = box27686_27_gram1978_left := by decide +kernel

private def box27686_27_gram1978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1978_run64 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1978_right : Option (Grid 12) := box27686_27_gram1978_rightRows.map Grid.ofRows
private theorem box27686_27_gram1978_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1978_run64 0 0 1 7 (-106535309679835) true = box27686_27_gram1978_right := by decide +kernel

private def box27686_27_gram1979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1978_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_27_gram1979_run0 : Option (Grid 12) := box27686_27_gram1979_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1979_run0_eq : (box27686_27_gram1978_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_27_gram1979_run0 := by decide +kernel

private theorem box27686_27_gram1979_run : box27686_27_gram1978_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_27_gram1979_run0 :=
  box27686_27_gram1979_run0_eq

def box27686_27_gram1979 : Tree 12 := .close 2 0xa1757531
private theorem box27686_27_gram1979_checked : box27686_27_gram1979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1978_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1979_run (by decide +kernel)

private def box27686_27_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1978_right.bind (run row27686Orientation.signs 32 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a381939873a27382732173a07353717051a34150314031a621632132a0a940974061a590a3a2732173a073914375a1a471637153714371705170314031a62132a0a940))).map Grid.toRows)
private def box27686_27_gram1980_run0 : Option (Grid 12) := box27686_27_gram1980_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1980_run0_eq : (box27686_27_gram1978_right.bind (run row27686Orientation.signs 32 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a381939873a27382732173a07353717051a34150314031a621632132a0a940974061a590a3a2732173a073914375a1a471637153714371705170314031a62132a0a940)) = box27686_27_gram1980_run0 := by decide +kernel

private def box27686_27_gram1980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1980_run0.bind (run row27686Orientation.signs 32 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a38193))).map Grid.toRows)
private def box27686_27_gram1980_run32 : Option (Grid 12) := box27686_27_gram1980_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1980_run32_eq : (box27686_27_gram1980_run0.bind (run row27686Orientation.signs 32 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a38193)) = box27686_27_gram1980_run32 := by decide +kernel

private def box27686_27_gram1980_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1980_run32.bind (run row27686Orientation.signs 8 0x98b696a39873a653a6218621632132a0))).map Grid.toRows)
private def box27686_27_gram1980_run64 : Option (Grid 12) := box27686_27_gram1980_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1980_run64_eq : (box27686_27_gram1980_run32.bind (run row27686Orientation.signs 8 0x98b696a39873a653a6218621632132a0)) = box27686_27_gram1980_run64 := by decide +kernel

private theorem box27686_27_gram1980_run : box27686_27_gram1978_right.bind (run row27686Orientation.signs 72 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a381939873a27382732173a07353717051a34150314031a621632132a0a940974061a590a3a2732173a073914375a1a471637153714371705170314031a62132a0a940) = box27686_27_gram1980_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a381939873a27382732173a07353717051a34150314031a621632132a0a940974061a590a3a2732173a073914375a1a471637153714371705170314031a62132a0a940 box27686_27_gram1980_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a38193 box27686_27_gram1980_run32_eq (box27686_27_gram1980_run64_eq))

def box27686_27_gram1980 : Tree 12 := .close 72 0x98b696a39873a653a6218621632132a0a940974086b963a996b898b661a596a390a381939873a27382732173705150314031a6218621632132a0a9409740914086b943a761a587a396a375a390a381939873a27382732173a07353717051a34150314031a621632132a0a940974061a590a3a2732173a073914375a1a471637153714371705170314031a62132a0a940
private theorem box27686_27_gram1980_checked : box27686_27_gram1980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1978_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1980_run (by decide +kernel)

def box27686_27_gram1978 : Tree 12 := .split 87 0x43a761a590a3a2732173a45154314031a62132a0a94043a761a590a3a2732173a4515431a62132a0a94043a761a590a3a2732173a45154315031a62132a0a94043a761a5a675a27321735371a45154314031a62132a0a273217332a043a775a3a27363725371a451543132a043a787a375a3a273a073a34132a0984084a787a38493a273807353714351a34140313270984084a743a761a5a67587a380a370a3a07375a154a180a1a471a051a341 1 7 (-106535309679835) box27686_27_gram1979 box27686_27_gram1980
private theorem box27686_27_gram1978_checked : box27686_27_gram1978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1972_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1978_run box27686_27_gram1978_left_eq box27686_27_gram1978_right_eq box27686_27_gram1979_checked box27686_27_gram1980_checked

def box27686_27_gram1972 : Tree 12 := .split 2 0x91734371 1 10 (152481891742644) box27686_27_gram1973 box27686_27_gram1978
private theorem box27686_27_gram1972_checked : box27686_27_gram1972.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1971_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1972_run box27686_27_gram1972_left_eq box27686_27_gram1972_right_eq box27686_27_gram1973_checked box27686_27_gram1978_checked

private def box27686_27_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1971_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531))).map Grid.toRows)
private def box27686_27_gram1981_run0 : Option (Grid 12) := box27686_27_gram1981_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1981_run0_eq : (box27686_27_gram1971_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531)) = box27686_27_gram1981_run0 := by decide +kernel

private theorem box27686_27_gram1981_run : box27686_27_gram1971_right.bind (run row27686Orientation.signs 6 0xa751753171a5753171a57531) = box27686_27_gram1981_run0 :=
  box27686_27_gram1981_run0_eq

def box27686_27_gram1981 : Tree 12 := .close 6 0xa751753171a5753171a57531
private theorem box27686_27_gram1981_checked : box27686_27_gram1981.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1971_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1981_run (by decide +kernel)

def box27686_27_gram1971 : Tree 12 := .split 10 0x321043515471507375a1a4713271973175317031 3 7 (55861298599161) box27686_27_gram1972 box27686_27_gram1981
theorem box27686_27_gram1971_checked : box27686_27_gram1971.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1970_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1971_run box27686_27_gram1971_left_eq box27686_27_gram1971_right_eq box27686_27_gram1972_checked box27686_27_gram1981_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

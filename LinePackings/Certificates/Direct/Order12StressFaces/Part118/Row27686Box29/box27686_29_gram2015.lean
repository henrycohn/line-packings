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
private def box27686_29_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2014_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_29_gram2015_run0 : Option (Grid 12) := box27686_29_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2015_run0_eq : (box27686_29_gram2014_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_29_gram2015_run0 := by decide +kernel

private theorem box27686_29_gram2015_run : box27686_29_gram2014_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_29_gram2015_run0 :=
  box27686_29_gram2015_run0_eq

private def box27686_29_gram2015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2015_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram2015_left : Option (Grid 12) := box27686_29_gram2015_leftRows.map Grid.ofRows
private theorem box27686_29_gram2015_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2015_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram2015_left := by decide +kernel

private def box27686_29_gram2015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2015_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram2015_right : Option (Grid 12) := box27686_29_gram2015_rightRows.map Grid.ofRows
private theorem box27686_29_gram2015_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2015_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram2015_right := by decide +kernel

private def box27686_29_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2015_left.bind (run row27686Orientation.signs 4 0xa27375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2016_run0 : Option (Grid 12) := box27686_29_gram2016_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2016_run0_eq : (box27686_29_gram2015_left.bind (run row27686Orientation.signs 4 0xa27375a1a471a371)) = box27686_29_gram2016_run0 := by decide +kernel

private theorem box27686_29_gram2016_run : box27686_29_gram2015_left.bind (run row27686Orientation.signs 4 0xa27375a1a471a371) = box27686_29_gram2016_run0 :=
  box27686_29_gram2016_run0_eq

private def box27686_29_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2016_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram2016_left : Option (Grid 12) := box27686_29_gram2016_leftRows.map Grid.ofRows
private theorem box27686_29_gram2016_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2016_run0 0 0 3 7 (109482124463586) false = box27686_29_gram2016_left := by decide +kernel

private def box27686_29_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2016_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram2016_right : Option (Grid 12) := box27686_29_gram2016_rightRows.map Grid.ofRows
private theorem box27686_29_gram2016_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2016_run0 0 0 3 7 (109482124463586) true = box27686_29_gram2016_right := by decide +kernel

private def box27686_29_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2016_left.bind (run row27686Orientation.signs 4 0x32702130a0727031))).map Grid.toRows)
private def box27686_29_gram2017_run0 : Option (Grid 12) := box27686_29_gram2017_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2017_run0_eq : (box27686_29_gram2016_left.bind (run row27686Orientation.signs 4 0x32702130a0727031)) = box27686_29_gram2017_run0 := by decide +kernel

private theorem box27686_29_gram2017_run : box27686_29_gram2016_left.bind (run row27686Orientation.signs 4 0x32702130a0727031) = box27686_29_gram2017_run0 :=
  box27686_29_gram2017_run0_eq

private def box27686_29_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2017_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram2017_left : Option (Grid 12) := box27686_29_gram2017_leftRows.map Grid.ofRows
private theorem box27686_29_gram2017_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2017_run0 0 0 1 10 (102453057852047) false = box27686_29_gram2017_left := by decide +kernel

private def box27686_29_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2017_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram2017_right : Option (Grid 12) := box27686_29_gram2017_rightRows.map Grid.ofRows
private theorem box27686_29_gram2017_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2017_run0 0 0 1 10 (102453057852047) true = box27686_29_gram2017_right := by decide +kernel

private def box27686_29_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2017_left.bind (run row27686Orientation.signs 20 0x52a121a098406372765363725371a271403184a021a0849043a7a07380737653637287a175a1a371))).map Grid.toRows)
private def box27686_29_gram2018_run0 : Option (Grid 12) := box27686_29_gram2018_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2018_run0_eq : (box27686_29_gram2017_left.bind (run row27686Orientation.signs 20 0x52a121a098406372765363725371a271403184a021a0849043a7a07380737653637287a175a1a371)) = box27686_29_gram2018_run0 := by decide +kernel

private theorem box27686_29_gram2018_run : box27686_29_gram2017_left.bind (run row27686Orientation.signs 20 0x52a121a098406372765363725371a271403184a021a0849043a7a07380737653637287a175a1a371) = box27686_29_gram2018_run0 :=
  box27686_29_gram2018_run0_eq

private def box27686_29_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2018_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2018_left : Option (Grid 12) := box27686_29_gram2018_leftRows.map Grid.ofRows
private theorem box27686_29_gram2018_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2018_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2018_left := by decide +kernel

private def box27686_29_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2018_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2018_right : Option (Grid 12) := box27686_29_gram2018_rightRows.map Grid.ofRows
private theorem box27686_29_gram2018_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2018_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2018_right := by decide +kernel

private def box27686_29_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2018_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a185a18571637153719541762184a021a043a761a5a6758193a0738073a65398439143635287a175a184a154a1a471a37153714371a271527132717031))).map Grid.toRows)
private def box27686_29_gram2019_run0 : Option (Grid 12) := box27686_29_gram2019_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2019_run0_eq : (box27686_29_gram2018_left.bind (run row27686Orientation.signs 32 0x86b996b8967586759783867385739753984387a185a18571637153719541762184a021a043a761a5a6758193a0738073a65398439143635287a175a184a154a1a471a37153714371a271527132717031)) = box27686_29_gram2019_run0 := by decide +kernel

private def box27686_29_gram2019_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2019_run0.bind (run row27686Orientation.signs 8 0x86b996b8967586759783867385739753))).map Grid.toRows)
private def box27686_29_gram2019_run32 : Option (Grid 12) := box27686_29_gram2019_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2019_run32_eq : (box27686_29_gram2019_run0.bind (run row27686Orientation.signs 8 0x86b996b8967586759783867385739753)) = box27686_29_gram2019_run32 := by decide +kernel

private theorem box27686_29_gram2019_run : box27686_29_gram2018_left.bind (run row27686Orientation.signs 40 0x86b996b8967586759783867385739753984387a185a18571637153719541762184a021a043a761a5a6758193a0738073a65398439143635287a175a184a154a1a471a37153714371a271527132717031) = box27686_29_gram2019_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b8967586759783867385739753984387a185a18571637153719541762184a021a043a761a5a6758193a0738073a65398439143635287a175a184a154a1a471a37153714371a271527132717031 box27686_29_gram2019_run0_eq (box27686_29_gram2019_run32_eq)

def box27686_29_gram2019 : Tree 12 := .close 40 0x86b996b8967586759783867385739753984387a185a18571637153719541762184a021a043a761a5a6758193a0738073a65398439143635287a175a184a154a1a471a37153714371a271527132717031
private theorem box27686_29_gram2019_checked : box27686_29_gram2019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2018_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2019_run (by decide +kernel)

private def box27686_29_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2018_right.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b896756175978386738173807397539843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807376539143a0726072615275a154a1a471a37153714371a27152717031))).map Grid.toRows)
private def box27686_29_gram2020_run0 : Option (Grid 12) := box27686_29_gram2020_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2020_run0_eq : (box27686_29_gram2018_right.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b896756175978386738173807397539843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807376539143a0726072615275a154a1a471a37153714371a27152717031)) = box27686_29_gram2020_run0 := by decide +kernel

private def box27686_29_gram2020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2020_run0.bind (run row27686Orientation.signs 16 0x762121a07680618086b960a996b8967561759783867381738073975398436352))).map Grid.toRows)
private def box27686_29_gram2020_run32 : Option (Grid 12) := box27686_29_gram2020_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2020_run32_eq : (box27686_29_gram2020_run0.bind (run row27686Orientation.signs 16 0x762121a07680618086b960a996b8967561759783867381738073975398436352)) = box27686_29_gram2020_run32 := by decide +kernel

private theorem box27686_29_gram2020_run : box27686_29_gram2018_right.bind (run row27686Orientation.signs 48 0x762121a07680618086b960a996b896756175978386738173807397539843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807376539143a0726072615275a154a1a471a37153714371a27152717031) = box27686_29_gram2020_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x762121a07680618086b960a996b896756175978386738173807397539843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807376539143a0726072615275a154a1a471a37153714371a27152717031 box27686_29_gram2020_run0_eq (box27686_29_gram2020_run32_eq)

def box27686_29_gram2020 : Tree 12 := .close 48 0x762121a07680618086b960a996b896756175978386738173807397539843635252a163715371a27152719541762184a021a03270a94043a761a5a67587a3a983a073807376539143a0726072615275a154a1a471a37153714371a27152717031
private theorem box27686_29_gram2020_checked : box27686_29_gram2020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2018_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2020_run (by decide +kernel)

def box27686_29_gram2018 : Tree 12 := .split 20 0x52a121a098406372765363725371a271403184a021a0849043a7a07380737653637287a175a1a371 1 7 (-45873244227345) box27686_29_gram2019 box27686_29_gram2020
private theorem box27686_29_gram2018_checked : box27686_29_gram2018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2017_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2018_run box27686_29_gram2018_left_eq box27686_29_gram2018_right_eq box27686_29_gram2019_checked box27686_29_gram2020_checked

private def box27686_29_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2017_right.bind (run row27686Orientation.signs 20 0x6372765352a121a06372a27121a076536372a2715341403121a043a787a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2021_run0 : Option (Grid 12) := box27686_29_gram2021_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2021_run0_eq : (box27686_29_gram2017_right.bind (run row27686Orientation.signs 20 0x6372765352a121a06372a27121a076536372a2715341403121a043a787a3a07375a154a1a471a371)) = box27686_29_gram2021_run0 := by decide +kernel

private theorem box27686_29_gram2021_run : box27686_29_gram2017_right.bind (run row27686Orientation.signs 20 0x6372765352a121a06372a27121a076536372a2715341403121a043a787a3a07375a154a1a471a371) = box27686_29_gram2021_run0 :=
  box27686_29_gram2021_run0_eq

private def box27686_29_gram2021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2021_run0 0 0 1 7 (-45873244227345) false).map Grid.toRows)
private def box27686_29_gram2021_left : Option (Grid 12) := box27686_29_gram2021_leftRows.map Grid.ofRows
private theorem box27686_29_gram2021_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2021_run0 0 0 1 7 (-45873244227345) false = box27686_29_gram2021_left := by decide +kernel

private def box27686_29_gram2021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2021_run0 0 0 1 7 (-45873244227345) true).map Grid.toRows)
private def box27686_29_gram2021_right : Option (Grid 12) := box27686_29_gram2021_rightRows.map Grid.ofRows
private theorem box27686_29_gram2021_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2021_run0 0 0 1 7 (-45873244227345) true = box27686_29_gram2021_right := by decide +kernel

private def box27686_29_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2021_left.bind (run row27686Orientation.signs 32 0x86b996b89675867597838573984395715371762198a084a021a0a94043a761a587a3a0738073a6539143a072635275a1a471a37153714371a2715271327197317031))).map Grid.toRows)
private def box27686_29_gram2022_run0 : Option (Grid 12) := box27686_29_gram2022_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2022_run0_eq : (box27686_29_gram2021_left.bind (run row27686Orientation.signs 32 0x86b996b89675867597838573984395715371762198a084a021a0a94043a761a587a3a0738073a6539143a072635275a1a471a37153714371a2715271327197317031)) = box27686_29_gram2022_run0 := by decide +kernel

private def box27686_29_gram2022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2022_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_29_gram2022_run32 : Option (Grid 12) := box27686_29_gram2022_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2022_run32_eq : (box27686_29_gram2022_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_29_gram2022_run32 := by decide +kernel

private theorem box27686_29_gram2022_run : box27686_29_gram2021_left.bind (run row27686Orientation.signs 33 0x86b996b89675867597838573984395715371762198a084a021a0a94043a761a587a3a0738073a6539143a072635275a1a471a37153714371a2715271327197317031) = box27686_29_gram2022_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b89675867597838573984395715371762198a084a021a0a94043a761a587a3a0738073a6539143a072635275a1a471a37153714371a2715271327197317031 box27686_29_gram2022_run0_eq (box27686_29_gram2022_run32_eq)

def box27686_29_gram2022 : Tree 12 := .close 33 0x86b996b89675867597838573984395715371762198a084a021a0a94043a761a587a3a0738073a6539143a072635275a1a471a37153714371a2715271327197317031
private theorem box27686_29_gram2022_checked : box27686_29_gram2022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2021_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2022_run (by decide +kernel)

private def box27686_29_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2021_right.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675867561759783857381738073975398435371a27195418621762198a084a082a021a0a94043a7a67587a3a0738073765391439043a0726072615275a154a1a471a3714371a27152717031))).map Grid.toRows)
private def box27686_29_gram2023_run0 : Option (Grid 12) := box27686_29_gram2023_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2023_run0_eq : (box27686_29_gram2021_right.bind (run row27686Orientation.signs 32 0x762121a07680618086b960a996b89675867561759783857381738073975398435371a27195418621762198a084a082a021a0a94043a7a67587a3a0738073765391439043a0726072615275a154a1a471a3714371a27152717031)) = box27686_29_gram2023_run0 := by decide +kernel

private def box27686_29_gram2023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2023_run0.bind (run row27686Orientation.signs 13 0x762121a07680618086b960a996b8967586756175978385738173))).map Grid.toRows)
private def box27686_29_gram2023_run32 : Option (Grid 12) := box27686_29_gram2023_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2023_run32_eq : (box27686_29_gram2023_run0.bind (run row27686Orientation.signs 13 0x762121a07680618086b960a996b8967586756175978385738173)) = box27686_29_gram2023_run32 := by decide +kernel

private theorem box27686_29_gram2023_run : box27686_29_gram2021_right.bind (run row27686Orientation.signs 45 0x762121a07680618086b960a996b89675867561759783857381738073975398435371a27195418621762198a084a082a021a0a94043a7a67587a3a0738073765391439043a0726072615275a154a1a471a3714371a27152717031) = box27686_29_gram2023_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x762121a07680618086b960a996b89675867561759783857381738073975398435371a27195418621762198a084a082a021a0a94043a7a67587a3a0738073765391439043a0726072615275a154a1a471a3714371a27152717031 box27686_29_gram2023_run0_eq (box27686_29_gram2023_run32_eq)

def box27686_29_gram2023 : Tree 12 := .close 45 0x762121a07680618086b960a996b89675867561759783857381738073975398435371a27195418621762198a084a082a021a0a94043a7a67587a3a0738073765391439043a0726072615275a154a1a471a3714371a27152717031
private theorem box27686_29_gram2023_checked : box27686_29_gram2023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2021_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2023_run (by decide +kernel)

def box27686_29_gram2021 : Tree 12 := .split 20 0x6372765352a121a06372a27121a076536372a2715341403121a043a787a3a07375a154a1a471a371 1 7 (-45873244227345) box27686_29_gram2022 box27686_29_gram2023
private theorem box27686_29_gram2021_checked : box27686_29_gram2021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2017_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2021_run box27686_29_gram2021_left_eq box27686_29_gram2021_right_eq box27686_29_gram2022_checked box27686_29_gram2023_checked

def box27686_29_gram2017 : Tree 12 := .split 4 0x32702130a0727031 1 10 (102453057852047) box27686_29_gram2018 box27686_29_gram2021
private theorem box27686_29_gram2017_checked : box27686_29_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2016_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2017_run box27686_29_gram2017_left_eq box27686_29_gram2017_right_eq box27686_29_gram2018_checked box27686_29_gram2021_checked

private def box27686_29_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2016_right.bind (run row27686Orientation.signs 19 0xa27184a084902130807376539143904363724031327043a787a3a073a3715371437132717031))).map Grid.toRows)
private def box27686_29_gram2024_run0 : Option (Grid 12) := box27686_29_gram2024_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2024_run0_eq : (box27686_29_gram2016_right.bind (run row27686Orientation.signs 19 0xa27184a084902130807376539143904363724031327043a787a3a073a3715371437132717031)) = box27686_29_gram2024_run0 := by decide +kernel

private theorem box27686_29_gram2024_run : box27686_29_gram2016_right.bind (run row27686Orientation.signs 19 0xa27184a084902130807376539143904363724031327043a787a3a073a3715371437132717031) = box27686_29_gram2024_run0 :=
  box27686_29_gram2024_run0_eq

private def box27686_29_gram2024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2024_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram2024_left : Option (Grid 12) := box27686_29_gram2024_leftRows.map Grid.ofRows
private theorem box27686_29_gram2024_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2024_run0 0 0 1 10 (102453057852047) false = box27686_29_gram2024_left := by decide +kernel

private def box27686_29_gram2024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2024_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram2024_right : Option (Grid 12) := box27686_29_gram2024_rightRows.map Grid.ofRows
private theorem box27686_29_gram2024_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2024_run0 0 0 1 10 (102453057852047) true = box27686_29_gram2024_right := by decide +kernel

private def box27686_29_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2024_left.bind (run row27686Orientation.signs 32 0x827387538562873286718261762186b996b8967586756175978387a185a19571527185418621762121a084909840978382738173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a073807387a175a154a1a471a371a271a05121a0))).map Grid.toRows)
private def box27686_29_gram2025_run0 : Option (Grid 12) := box27686_29_gram2025_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2025_run0_eq : (box27686_29_gram2024_left.bind (run row27686Orientation.signs 32 0x827387538562873286718261762186b996b8967586756175978387a185a19571527185418621762121a084909840978382738173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a073807387a175a154a1a471a371a271a05121a0)) = box27686_29_gram2025_run0 := by decide +kernel

private def box27686_29_gram2025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2025_run0.bind (run row27686Orientation.signs 24 0x827387538562873286718261762186b996b8967586756175978387a185a19571527185418621762121a0849098409783))).map Grid.toRows)
private def box27686_29_gram2025_run32 : Option (Grid 12) := box27686_29_gram2025_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2025_run32_eq : (box27686_29_gram2025_run0.bind (run row27686Orientation.signs 24 0x827387538562873286718261762186b996b8967586756175978387a185a19571527185418621762121a0849098409783)) = box27686_29_gram2025_run32 := by decide +kernel

private theorem box27686_29_gram2025_run : box27686_29_gram2024_left.bind (run row27686Orientation.signs 56 0x827387538562873286718261762186b996b8967586756175978387a185a19571527185418621762121a084909840978382738173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a073807387a175a154a1a471a371a271a05121a0) = box27686_29_gram2025_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x827387538562873286718261762186b996b8967586756175978387a185a19571527185418621762121a084909840978382738173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a073807387a175a154a1a471a371a271a05121a0 box27686_29_gram2025_run0_eq (box27686_29_gram2025_run32_eq)

def box27686_29_gram2025 : Tree 12 := .close 56 0x827387538562873286718261762186b996b8967586756175978387a185a19571527185418621762121a084909840978382738173807397537653914390436372615287a152a15371a27152719541403184a021a08490984043a78173a073807387a175a154a1a471a371a271a05121a0
private theorem box27686_29_gram2025_checked : box27686_29_gram2025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2024_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2025_run (by decide +kernel)

private def box27686_29_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2024_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a021a0984086b996b89675867561759783857395718621762176539843914390436372615287a185a152a15371a27152719541403184a021a08490984043a787a3857382738173a07380737653637287a175a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_29_gram2026_run0 : Option (Grid 12) := box27686_29_gram2026_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2026_run0_eq : (box27686_29_gram2024_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a021a0984086b996b89675867561759783857395718621762176539843914390436372615287a185a152a15371a27152719541403184a021a08490984043a787a3857382738173a07380737653637287a175a154a1a471a371a271a051)) = box27686_29_gram2026_run0 := by decide +kernel

private def box27686_29_gram2026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2026_run0.bind (run row27686Orientation.signs 19 0x98b696758621762182a021a0984086b996b89675867561759783857395718621762176539843))).map Grid.toRows)
private def box27686_29_gram2026_run32 : Option (Grid 12) := box27686_29_gram2026_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2026_run32_eq : (box27686_29_gram2026_run0.bind (run row27686Orientation.signs 19 0x98b696758621762182a021a0984086b996b89675867561759783857395718621762176539843)) = box27686_29_gram2026_run32 := by decide +kernel

private theorem box27686_29_gram2026_run : box27686_29_gram2024_right.bind (run row27686Orientation.signs 51 0x98b696758621762182a021a0984086b996b89675867561759783857395718621762176539843914390436372615287a185a152a15371a27152719541403184a021a08490984043a787a3857382738173a07380737653637287a175a154a1a471a371a271a051) = box27686_29_gram2026_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696758621762182a021a0984086b996b89675867561759783857395718621762176539843914390436372615287a185a152a15371a27152719541403184a021a08490984043a787a3857382738173a07380737653637287a175a154a1a471a371a271a051 box27686_29_gram2026_run0_eq (box27686_29_gram2026_run32_eq)

def box27686_29_gram2026 : Tree 12 := .close 51 0x98b696758621762182a021a0984086b996b89675867561759783857395718621762176539843914390436372615287a185a152a15371a27152719541403184a021a08490984043a787a3857382738173a07380737653637287a175a154a1a471a371a271a051
private theorem box27686_29_gram2026_checked : box27686_29_gram2026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2024_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2026_run (by decide +kernel)

def box27686_29_gram2024 : Tree 12 := .split 19 0xa27184a084902130807376539143904363724031327043a787a3a073a3715371437132717031 1 10 (102453057852047) box27686_29_gram2025 box27686_29_gram2026
private theorem box27686_29_gram2024_checked : box27686_29_gram2024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2016_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2024_run box27686_29_gram2024_left_eq box27686_29_gram2024_right_eq box27686_29_gram2025_checked box27686_29_gram2026_checked

def box27686_29_gram2016 : Tree 12 := .split 4 0xa27375a1a471a371 3 7 (109482124463586) box27686_29_gram2017 box27686_29_gram2024
private theorem box27686_29_gram2016_checked : box27686_29_gram2016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2015_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2016_run box27686_29_gram2016_left_eq box27686_29_gram2016_right_eq box27686_29_gram2017_checked box27686_29_gram2024_checked

private def box27686_29_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2015_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram2027_run0 : Option (Grid 12) := box27686_29_gram2027_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2027_run0_eq : (box27686_29_gram2015_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram2027_run0 := by decide +kernel

private theorem box27686_29_gram2027_run : box27686_29_gram2015_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram2027_run0 :=
  box27686_29_gram2027_run0_eq

private def box27686_29_gram2027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2027_run0 0 0 3 7 (109482124463586) false).map Grid.toRows)
private def box27686_29_gram2027_left : Option (Grid 12) := box27686_29_gram2027_leftRows.map Grid.ofRows
private theorem box27686_29_gram2027_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2027_run0 0 0 3 7 (109482124463586) false = box27686_29_gram2027_left := by decide +kernel

private def box27686_29_gram2027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2027_run0 0 0 3 7 (109482124463586) true).map Grid.toRows)
private def box27686_29_gram2027_right : Option (Grid 12) := box27686_29_gram2027_rightRows.map Grid.ofRows
private theorem box27686_29_gram2027_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2027_run0 0 0 3 7 (109482124463586) true = box27686_29_gram2027_right := by decide +kernel

private def box27686_29_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2027_left.bind (run row27686Orientation.signs 7 0x2173327032a7a273a37153717031))).map Grid.toRows)
private def box27686_29_gram2028_run0 : Option (Grid 12) := box27686_29_gram2028_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2028_run0_eq : (box27686_29_gram2027_left.bind (run row27686Orientation.signs 7 0x2173327032a7a273a37153717031)) = box27686_29_gram2028_run0 := by decide +kernel

private theorem box27686_29_gram2028_run : box27686_29_gram2027_left.bind (run row27686Orientation.signs 7 0x2173327032a7a273a37153717031) = box27686_29_gram2028_run0 :=
  box27686_29_gram2028_run0_eq

private def box27686_29_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2028_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram2028_left : Option (Grid 12) := box27686_29_gram2028_leftRows.map Grid.ofRows
private theorem box27686_29_gram2028_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2028_run0 0 0 1 10 (102453057852047) false = box27686_29_gram2028_left := by decide +kernel

private def box27686_29_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2028_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram2028_right : Option (Grid 12) := box27686_29_gram2028_rightRows.map Grid.ofRows
private theorem box27686_29_gram2028_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2028_run0 0 0 1 10 (102453057852047) true = box27686_29_gram2028_right := by decide +kernel

private def box27686_29_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2028_left.bind (run row27686Orientation.signs 17 0x637298307653637250315273807376536372537140517653637287a175a154a1a471))).map Grid.toRows)
private def box27686_29_gram2029_run0 : Option (Grid 12) := box27686_29_gram2029_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2029_run0_eq : (box27686_29_gram2028_left.bind (run row27686Orientation.signs 17 0x637298307653637250315273807376536372537140517653637287a175a154a1a471)) = box27686_29_gram2029_run0 := by decide +kernel

private theorem box27686_29_gram2029_run : box27686_29_gram2028_left.bind (run row27686Orientation.signs 17 0x637298307653637250315273807376536372537140517653637287a175a154a1a471) = box27686_29_gram2029_run0 :=
  box27686_29_gram2029_run0_eq

private def box27686_29_gram2029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2029_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram2029_left : Option (Grid 12) := box27686_29_gram2029_leftRows.map Grid.ofRows
private theorem box27686_29_gram2029_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2029_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram2029_left := by decide +kernel

private def box27686_29_gram2029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2029_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram2029_right : Option (Grid 12) := box27686_29_gram2029_rightRows.map Grid.ofRows
private theorem box27686_29_gram2029_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2029_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram2029_right := by decide +kernel

private def box27686_29_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2029_left.bind (run row27686Orientation.signs 32 0x8621618086b996b8967586756175978386738573827381738073607398436371537143719541762184a021a043a761a5a67587a3a073a6539143a0726072635275a154a1a471a37153714371a2717031))).map Grid.toRows)
private def box27686_29_gram2030_run0 : Option (Grid 12) := box27686_29_gram2030_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2030_run0_eq : (box27686_29_gram2029_left.bind (run row27686Orientation.signs 32 0x8621618086b996b8967586756175978386738573827381738073607398436371537143719541762184a021a043a761a5a67587a3a073a6539143a0726072635275a154a1a471a37153714371a2717031)) = box27686_29_gram2030_run0 := by decide +kernel

private def box27686_29_gram2030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2030_run0.bind (run row27686Orientation.signs 8 0x8621618086b996b89675867561759783))).map Grid.toRows)
private def box27686_29_gram2030_run32 : Option (Grid 12) := box27686_29_gram2030_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2030_run32_eq : (box27686_29_gram2030_run0.bind (run row27686Orientation.signs 8 0x8621618086b996b89675867561759783)) = box27686_29_gram2030_run32 := by decide +kernel

private theorem box27686_29_gram2030_run : box27686_29_gram2029_left.bind (run row27686Orientation.signs 40 0x8621618086b996b8967586756175978386738573827381738073607398436371537143719541762184a021a043a761a5a67587a3a073a6539143a0726072635275a154a1a471a37153714371a2717031) = box27686_29_gram2030_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x8621618086b996b8967586756175978386738573827381738073607398436371537143719541762184a021a043a761a5a67587a3a073a6539143a0726072635275a154a1a471a37153714371a2717031 box27686_29_gram2030_run0_eq (box27686_29_gram2030_run32_eq)

def box27686_29_gram2030 : Tree 12 := .close 40 0x8621618086b996b8967586756175978386738573827381738073607398436371537143719541762184a021a043a761a5a67587a3a073a6539143a0726072635275a154a1a471a37153714371a2717031
private theorem box27686_29_gram2030_checked : box27686_29_gram2030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2029_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2030_run (by decide +kernel)

private def box27686_29_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2029_right.bind (run row27686Orientation.signs 32 0x98b6967586719541762121a0983086b996b821a796758675617598a386738573817380737632a9719571547163715371a2719741973121a063703270a94032a761756075a97487a3a073765391439043a072607275a1a37153714371a2717031))).map Grid.toRows)
private def box27686_29_gram2031_run0 : Option (Grid 12) := box27686_29_gram2031_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2031_run0_eq : (box27686_29_gram2029_right.bind (run row27686Orientation.signs 32 0x98b6967586719541762121a0983086b996b821a796758675617598a386738573817380737632a9719571547163715371a2719741973121a063703270a94032a761756075a97487a3a073765391439043a072607275a1a37153714371a2717031)) = box27686_29_gram2031_run0 := by decide +kernel

private def box27686_29_gram2031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2031_run0.bind (run row27686Orientation.signs 16 0x98b6967586719541762121a0983086b996b821a796758675617598a386738573))).map Grid.toRows)
private def box27686_29_gram2031_run32 : Option (Grid 12) := box27686_29_gram2031_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2031_run32_eq : (box27686_29_gram2031_run0.bind (run row27686Orientation.signs 16 0x98b6967586719541762121a0983086b996b821a796758675617598a386738573)) = box27686_29_gram2031_run32 := by decide +kernel

private theorem box27686_29_gram2031_run : box27686_29_gram2029_right.bind (run row27686Orientation.signs 48 0x98b6967586719541762121a0983086b996b821a796758675617598a386738573817380737632a9719571547163715371a2719741973121a063703270a94032a761756075a97487a3a073765391439043a072607275a1a37153714371a2717031) = box27686_29_gram2031_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x98b6967586719541762121a0983086b996b821a796758675617598a386738573817380737632a9719571547163715371a2719741973121a063703270a94032a761756075a97487a3a073765391439043a072607275a1a37153714371a2717031 box27686_29_gram2031_run0_eq (box27686_29_gram2031_run32_eq)

def box27686_29_gram2031 : Tree 12 := .close 48 0x98b6967586719541762121a0983086b996b821a796758675617598a386738573817380737632a9719571547163715371a2719741973121a063703270a94032a761756075a97487a3a073765391439043a072607275a1a37153714371a2717031
private theorem box27686_29_gram2031_checked : box27686_29_gram2031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2029_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2031_run (by decide +kernel)

def box27686_29_gram2029 : Tree 12 := .split 17 0x637298307653637250315273807376536372537140517653637287a175a154a1a471 1 7 (-34842497851675) box27686_29_gram2030 box27686_29_gram2031
private theorem box27686_29_gram2029_checked : box27686_29_gram2029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2028_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2029_run box27686_29_gram2029_left_eq box27686_29_gram2029_right_eq box27686_29_gram2030_checked box27686_29_gram2031_checked

private def box27686_29_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2028_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175867176216175762161a59753a65376536352954197409830527380739143637252a15371213043a732a787a37653637275a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2032_run0 : Option (Grid 12) := box27686_29_gram2032_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2032_run0_eq : (box27686_29_gram2028_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175867176216175762161a59753a65376536352954197409830527380739143637252a15371213043a732a787a37653637275a154a1a471a371)) = box27686_29_gram2032_run0 := by decide +kernel

private def box27686_29_gram2032_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2032_run0.bind (run row27686Orientation.signs 4 0x70627681608186b9))).map Grid.toRows)
private def box27686_29_gram2032_run32 : Option (Grid 12) := box27686_29_gram2032_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2032_run32_eq : (box27686_29_gram2032_run0.bind (run row27686Orientation.signs 4 0x70627681608186b9)) = box27686_29_gram2032_run32 := by decide +kernel

private theorem box27686_29_gram2032_run : box27686_29_gram2028_right.bind (run row27686Orientation.signs 36 0x70627681608186b996b898b696756175867176216175762161a59753a65376536352954197409830527380739143637252a15371213043a732a787a37653637275a154a1a471a371) = box27686_29_gram2032_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x70627681608186b996b898b696756175867176216175762161a59753a65376536352954197409830527380739143637252a15371213043a732a787a37653637275a154a1a471a371 box27686_29_gram2032_run0_eq (box27686_29_gram2032_run32_eq)

def box27686_29_gram2032 : Tree 12 := .close 36 0x70627681608186b996b898b696756175867176216175762161a59753a65376536352954197409830527380739143637252a15371213043a732a787a37653637275a154a1a471a371
private theorem box27686_29_gram2032_checked : box27686_29_gram2032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2028_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2032_run (by decide +kernel)

def box27686_29_gram2028 : Tree 12 := .split 7 0x2173327032a7a273a37153717031 1 10 (102453057852047) box27686_29_gram2029 box27686_29_gram2032
private theorem box27686_29_gram2028_checked : box27686_29_gram2028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2027_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2028_run box27686_29_gram2028_left_eq box27686_29_gram2028_right_eq box27686_29_gram2029_checked box27686_29_gram2032_checked

private def box27686_29_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2027_right.bind (run row27686Orientation.signs 11 0x6320602161202130327032a7a0726072a37153717031))).map Grid.toRows)
private def box27686_29_gram2033_run0 : Option (Grid 12) := box27686_29_gram2033_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2033_run0_eq : (box27686_29_gram2027_right.bind (run row27686Orientation.signs 11 0x6320602161202130327032a7a0726072a37153717031)) = box27686_29_gram2033_run0 := by decide +kernel

private theorem box27686_29_gram2033_run : box27686_29_gram2027_right.bind (run row27686Orientation.signs 11 0x6320602161202130327032a7a0726072a37153717031) = box27686_29_gram2033_run0 :=
  box27686_29_gram2033_run0_eq

private def box27686_29_gram2033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2033_run0 0 0 1 10 (102453057852047) false).map Grid.toRows)
private def box27686_29_gram2033_left : Option (Grid 12) := box27686_29_gram2033_leftRows.map Grid.ofRows
private theorem box27686_29_gram2033_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2033_run0 0 0 1 10 (102453057852047) false = box27686_29_gram2033_left := by decide +kernel

private def box27686_29_gram2033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2033_run0 0 0 1 10 (102453057852047) true).map Grid.toRows)
private def box27686_29_gram2033_right : Option (Grid 12) := box27686_29_gram2033_rightRows.map Grid.ofRows
private theorem box27686_29_gram2033_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2033_run0 0 0 1 10 (102453057852047) true = box27686_29_gram2033_right := by decide +kernel

private def box27686_29_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2033_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671957197417621617597837621983061a58273807376536352a6216372615287a152a121a0527376539143904363725371a27143a7a073765375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2034_run0 : Option (Grid 12) := box27686_29_gram2034_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2034_run0_eq : (box27686_29_gram2033_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671957197417621617597837621983061a58273807376536352a6216372615287a152a121a0527376539143904363725371a27143a7a073765375a1a471a371)) = box27686_29_gram2034_run0 := by decide +kernel

private def box27686_29_gram2034_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2034_run0.bind (run row27686Orientation.signs 6 0x826186b996b898b696756175))).map Grid.toRows)
private def box27686_29_gram2034_run32 : Option (Grid 12) := box27686_29_gram2034_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2034_run32_eq : (box27686_29_gram2034_run0.bind (run row27686Orientation.signs 6 0x826186b996b898b696756175)) = box27686_29_gram2034_run32 := by decide +kernel

private theorem box27686_29_gram2034_run : box27686_29_gram2033_left.bind (run row27686Orientation.signs 38 0x826186b996b898b6967561758671957197417621617597837621983061a58273807376536352a6216372615287a152a121a0527376539143904363725371a27143a7a073765375a1a471a371) = box27686_29_gram2034_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x826186b996b898b6967561758671957197417621617597837621983061a58273807376536352a6216372615287a152a121a0527376539143904363725371a27143a7a073765375a1a471a371 box27686_29_gram2034_run0_eq (box27686_29_gram2034_run32_eq)

def box27686_29_gram2034 : Tree 12 := .close 38 0x826186b996b898b6967561758671957197417621617597837621983061a58273807376536352a6216372615287a152a121a0527376539143904363725371a27143a7a073765375a1a471a371
private theorem box27686_29_gram2034_checked : box27686_29_gram2034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2033_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2034_run (by decide +kernel)

private def box27686_29_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2033_right.bind (run row27686Orientation.signs 25 0x86b996b898b696759753867195417621617591437621615252a1a2719830213043a732a78073765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2035_run0 : Option (Grid 12) := box27686_29_gram2035_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2035_run0_eq : (box27686_29_gram2033_right.bind (run row27686Orientation.signs 25 0x86b996b898b696759753867195417621617591437621615252a1a2719830213043a732a78073765387a175a154a1a471a371)) = box27686_29_gram2035_run0 := by decide +kernel

private theorem box27686_29_gram2035_run : box27686_29_gram2033_right.bind (run row27686Orientation.signs 25 0x86b996b898b696759753867195417621617591437621615252a1a2719830213043a732a78073765387a175a154a1a471a371) = box27686_29_gram2035_run0 :=
  box27686_29_gram2035_run0_eq

def box27686_29_gram2035 : Tree 12 := .close 25 0x86b996b898b696759753867195417621617591437621615252a1a2719830213043a732a78073765387a175a154a1a471a371
private theorem box27686_29_gram2035_checked : box27686_29_gram2035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2033_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2035_run (by decide +kernel)

def box27686_29_gram2033 : Tree 12 := .split 11 0x6320602161202130327032a7a0726072a37153717031 1 10 (102453057852047) box27686_29_gram2034 box27686_29_gram2035
private theorem box27686_29_gram2033_checked : box27686_29_gram2033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2027_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2033_run box27686_29_gram2033_left_eq box27686_29_gram2033_right_eq box27686_29_gram2034_checked box27686_29_gram2035_checked

def box27686_29_gram2027 : Tree 12 := .split 1 0x75a1 3 7 (109482124463586) box27686_29_gram2028 box27686_29_gram2033
private theorem box27686_29_gram2027_checked : box27686_29_gram2027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2015_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2027_run box27686_29_gram2027_left_eq box27686_29_gram2027_right_eq box27686_29_gram2028_checked box27686_29_gram2033_checked

def box27686_29_gram2015 : Tree 12 := .split 1 0xa051 1 7 (-40357871039510) box27686_29_gram2016 box27686_29_gram2027
theorem box27686_29_gram2015_checked : box27686_29_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2014_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2015_run box27686_29_gram2015_left_eq box27686_29_gram2015_right_eq box27686_29_gram2016_checked box27686_29_gram2027_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

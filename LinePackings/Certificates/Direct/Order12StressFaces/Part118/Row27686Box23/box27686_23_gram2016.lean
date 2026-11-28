module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram2016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1976_right.bind (run row27686Orientation.signs 3 0x327043717031))).map Grid.toRows)
private def box27686_23_gram2016_run0 : Option (Grid 12) := box27686_23_gram2016_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2016_run0_eq : (box27686_23_gram1976_right.bind (run row27686Orientation.signs 3 0x327043717031)) = box27686_23_gram2016_run0 := by decide +kernel

private theorem box27686_23_gram2016_run : box27686_23_gram1976_right.bind (run row27686Orientation.signs 3 0x327043717031) = box27686_23_gram2016_run0 :=
  box27686_23_gram2016_run0_eq

private def box27686_23_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2016_run0 0 0 1 10 (139903880076989) false).map Grid.toRows)
private def box27686_23_gram2016_left : Option (Grid 12) := box27686_23_gram2016_leftRows.map Grid.ofRows
private theorem box27686_23_gram2016_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2016_run0 0 0 1 10 (139903880076989) false = box27686_23_gram2016_left := by decide +kernel

private def box27686_23_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2016_run0 0 0 1 10 (139903880076989) true).map Grid.toRows)
private def box27686_23_gram2016_right : Option (Grid 12) := box27686_23_gram2016_rightRows.map Grid.ofRows
private theorem box27686_23_gram2016_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2016_run0 0 0 1 10 (139903880076989) true = box27686_23_gram2016_right := by decide +kernel

private def box27686_23_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2016_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_23_gram2017_run0 : Option (Grid 12) := box27686_23_gram2017_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2017_run0_eq : (box27686_23_gram2016_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_23_gram2017_run0 := by decide +kernel

private theorem box27686_23_gram2017_run : box27686_23_gram2016_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_23_gram2017_run0 :=
  box27686_23_gram2017_run0_eq

private def box27686_23_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2017_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram2017_left : Option (Grid 12) := box27686_23_gram2017_leftRows.map Grid.ofRows
private theorem box27686_23_gram2017_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2017_run0 0 0 3 7 (101695526944653) false = box27686_23_gram2017_left := by decide +kernel

private def box27686_23_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2017_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram2017_right : Option (Grid 12) := box27686_23_gram2017_rightRows.map Grid.ofRows
private theorem box27686_23_gram2017_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2017_run0 0 0 3 7 (101695526944653) true = box27686_23_gram2017_right := by decide +kernel

private def box27686_23_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2017_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_23_gram2018_run0 : Option (Grid 12) := box27686_23_gram2018_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2018_run0_eq : (box27686_23_gram2017_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_23_gram2018_run0 := by decide +kernel

private theorem box27686_23_gram2018_run : box27686_23_gram2017_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_23_gram2018_run0 :=
  box27686_23_gram2018_run0_eq

private def box27686_23_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2018_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram2018_left : Option (Grid 12) := box27686_23_gram2018_leftRows.map Grid.ofRows
private theorem box27686_23_gram2018_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2018_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram2018_left := by decide +kernel

private def box27686_23_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2018_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram2018_right : Option (Grid 12) := box27686_23_gram2018_rightRows.map Grid.ofRows
private theorem box27686_23_gram2018_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2018_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram2018_right := by decide +kernel

private def box27686_23_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2018_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031))).map Grid.toRows)
private def box27686_23_gram2019_run0 : Option (Grid 12) := box27686_23_gram2019_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2019_run0_eq : (box27686_23_gram2018_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031)) = box27686_23_gram2019_run0 := by decide +kernel

private theorem box27686_23_gram2019_run : box27686_23_gram2018_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031) = box27686_23_gram2019_run0 :=
  box27686_23_gram2019_run0_eq

private def box27686_23_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2019_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram2019_left : Option (Grid 12) := box27686_23_gram2019_leftRows.map Grid.ofRows
private theorem box27686_23_gram2019_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2019_run0 0 0 1 10 (128517674419536) false = box27686_23_gram2019_left := by decide +kernel

private def box27686_23_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2019_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram2019_right : Option (Grid 12) := box27686_23_gram2019_rightRows.map Grid.ofRows
private theorem box27686_23_gram2019_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2019_run0 0 0 1 10 (128517674419536) true = box27686_23_gram2019_right := by decide +kernel

private def box27686_23_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2019_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram2020_run0 : Option (Grid 12) := box27686_23_gram2020_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2020_run0_eq : (box27686_23_gram2019_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371)) = box27686_23_gram2020_run0 := by decide +kernel

private theorem box27686_23_gram2020_run : box27686_23_gram2019_left.bind (run row27686Orientation.signs 5 0x87a375a154a1a471a371) = box27686_23_gram2020_run0 :=
  box27686_23_gram2020_run0_eq

private def box27686_23_gram2020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2020_run0 0 0 3 7 (95777438773705) false).map Grid.toRows)
private def box27686_23_gram2020_left : Option (Grid 12) := box27686_23_gram2020_leftRows.map Grid.ofRows
private theorem box27686_23_gram2020_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2020_run0 0 0 3 7 (95777438773705) false = box27686_23_gram2020_left := by decide +kernel

private def box27686_23_gram2020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2020_run0 0 0 3 7 (95777438773705) true).map Grid.toRows)
private def box27686_23_gram2020_right : Option (Grid 12) := box27686_23_gram2020_rightRows.map Grid.ofRows
private theorem box27686_23_gram2020_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2020_run0 0 0 3 7 (95777438773705) true = box27686_23_gram2020_right := by decide +kernel

private def box27686_23_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2020_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762161a5a621984061a5a65376536352957184a063729740213021a784938193a27382735273807397537653914363729541403198a03270a94043a732a787a3a0738073765391436372a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram2021_run0 : Option (Grid 12) := box27686_23_gram2021_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2021_run0_eq : (box27686_23_gram2020_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762161a5a621984061a5a65376536352957184a063729740213021a784938193a27382735273807397537653914363729541403198a03270a94043a732a787a3a0738073765391436372a072a371537143717031)) = box27686_23_gram2021_run0 := by decide +kernel

private def box27686_23_gram2021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2021_run0.bind (run row27686Orientation.signs 20 0x96b898b696718671762186b996b8967561758621762161a5a621984061a5a65376536352957184a0))).map Grid.toRows)
private def box27686_23_gram2021_run32 : Option (Grid 12) := box27686_23_gram2021_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2021_run32_eq : (box27686_23_gram2021_run0.bind (run row27686Orientation.signs 20 0x96b898b696718671762186b996b8967561758621762161a5a621984061a5a65376536352957184a0)) = box27686_23_gram2021_run32 := by decide +kernel

private theorem box27686_23_gram2021_run : box27686_23_gram2020_left.bind (run row27686Orientation.signs 52 0x96b898b696718671762186b996b8967561758621762161a5a621984061a5a65376536352957184a063729740213021a784938193a27382735273807397537653914363729541403198a03270a94043a732a787a3a0738073765391436372a072a371537143717031) = box27686_23_gram2021_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b696718671762186b996b8967561758621762161a5a621984061a5a65376536352957184a063729740213021a784938193a27382735273807397537653914363729541403198a03270a94043a732a787a3a0738073765391436372a072a371537143717031 box27686_23_gram2021_run0_eq (box27686_23_gram2021_run32_eq)

def box27686_23_gram2021 : Tree 12 := .close 52 0x96b898b696718671762186b996b8967561758621762161a5a621984061a5a65376536352957184a063729740213021a784938193a27382735273807397537653914363729541403198a03270a94043a732a787a3a0738073765391436372a072a371537143717031
private theorem box27686_23_gram2021_checked : box27686_23_gram2021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2020_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2021_run (by decide +kernel)

private def box27686_23_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2020_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b99675617595717621984061a59753a6537653635252a1954184a097402130632021a78493a273527380739143403160213270213043a732a787a3a073a072a37153717031))).map Grid.toRows)
private def box27686_23_gram2022_run0 : Option (Grid 12) := box27686_23_gram2022_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2022_run0_eq : (box27686_23_gram2020_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b99675617595717621984061a59753a6537653635252a1954184a097402130632021a78493a273527380739143403160213270213043a732a787a3a073a072a37153717031)) = box27686_23_gram2022_run0 := by decide +kernel

private def box27686_23_gram2022_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2022_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967563758671762186b996756175))).map Grid.toRows)
private def box27686_23_gram2022_run32 : Option (Grid 12) := box27686_23_gram2022_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2022_run32_eq : (box27686_23_gram2022_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6967563758671762186b996756175)) = box27686_23_gram2022_run32 := by decide +kernel

private theorem box27686_23_gram2022_run : box27686_23_gram2020_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967563758671762186b99675617595717621984061a59753a6537653635252a1954184a097402130632021a78493a273527380739143403160213270213043a732a787a3a073a072a37153717031) = box27686_23_gram2022_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967563758671762186b99675617595717621984061a59753a6537653635252a1954184a097402130632021a78493a273527380739143403160213270213043a732a787a3a073a072a37153717031 box27686_23_gram2022_run0_eq (box27686_23_gram2022_run32_eq)

def box27686_23_gram2022 : Tree 12 := .close 43 0x63b996b8b39898b6967563758671762186b99675617595717621984061a59753a6537653635252a1954184a097402130632021a78493a273527380739143403160213270213043a732a787a3a073a072a37153717031
private theorem box27686_23_gram2022_checked : box27686_23_gram2022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2020_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2022_run (by decide +kernel)

def box27686_23_gram2020 : Tree 12 := .split 5 0x87a375a154a1a471a371 3 7 (95777438773705) box27686_23_gram2021 box27686_23_gram2022
private theorem box27686_23_gram2020_checked : box27686_23_gram2020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2019_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2020_run box27686_23_gram2020_left_eq box27686_23_gram2020_right_eq box27686_23_gram2021_checked box27686_23_gram2022_checked

private def box27686_23_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2019_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a797537653635261529571a2715271a0519541503121306320321021a7827352735073975354715371a2716021a940213032a721a7a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram2023_run0 : Option (Grid 12) := box27686_23_gram2023_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2023_run0_eq : (box27686_23_gram2019_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a797537653635261529571a2715271a0519541503121306320321021a7827352735073975354715371a2716021a940213032a721a7a273a07387a175a1a471a371)) = box27686_23_gram2023_run0 := by decide +kernel

private def box27686_23_gram2023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2023_run0.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a7))).map Grid.toRows)
private def box27686_23_gram2023_run32 : Option (Grid 12) := box27686_23_gram2023_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2023_run32_eq : (box27686_23_gram2023_run0.bind (run row27686Orientation.signs 32 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a7)) = box27686_23_gram2023_run32 := by decide +kernel

private def box27686_23_gram2023_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2023_run32.bind (run row27686Orientation.signs 2 0x86212130))).map Grid.toRows)
private def box27686_23_gram2023_run64 : Option (Grid 12) := box27686_23_gram2023_run64Rows.map Grid.ofRows
private theorem box27686_23_gram2023_run64_eq : (box27686_23_gram2023_run32.bind (run row27686Orientation.signs 2 0x86212130)) = box27686_23_gram2023_run64 := by decide +kernel

private theorem box27686_23_gram2023_run : box27686_23_gram2019_right.bind (run row27686Orientation.signs 66 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a797537653635261529571a2715271a0519541503121306320321021a7827352735073975354715371a2716021a940213032a721a7a273a07387a175a1a471a371) = box27686_23_gram2023_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a797537653635261529571a2715271a0519541503121306320321021a7827352735073975354715371a2716021a940213032a721a7a273a07387a175a1a471a371 box27686_23_gram2023_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a7 box27686_23_gram2023_run32_eq (box27686_23_gram2023_run64_eq))

def box27686_23_gram2023 : Tree 12 := .close 66 0x86212130321086b996b832a721a798b661a5967582a3a2738273a372a6718671a27182617621a32198a097402130321021a7617587a380a3a372a27176212130321021a797537653635261529571a2715271a0519541503121306320321021a7827352735073975354715371a2716021a940213032a721a7a273a07387a175a1a471a371
private theorem box27686_23_gram2023_checked : box27686_23_gram2023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2019_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2023_run (by decide +kernel)

def box27686_23_gram2019 : Tree 12 := .split 7 0x403132709143a072607243717031 1 10 (128517674419536) box27686_23_gram2020 box27686_23_gram2023
private theorem box27686_23_gram2019_checked : box27686_23_gram2019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2018_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2019_run box27686_23_gram2019_left_eq box27686_23_gram2019_right_eq box27686_23_gram2020_checked box27686_23_gram2023_checked

private def box27686_23_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2018_right.bind (run row27686Orientation.signs 30 0x21a7a27132a0213021a7a273a073a372a27132a0213021a7a273a073a372a27132a0213021a7a273a0735371327032a7a07275a15471a37143717031))).map Grid.toRows)
private def box27686_23_gram2024_run0 : Option (Grid 12) := box27686_23_gram2024_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2024_run0_eq : (box27686_23_gram2018_right.bind (run row27686Orientation.signs 30 0x21a7a27132a0213021a7a273a073a372a27132a0213021a7a273a073a372a27132a0213021a7a273a0735371327032a7a07275a15471a37143717031)) = box27686_23_gram2024_run0 := by decide +kernel

private theorem box27686_23_gram2024_run : box27686_23_gram2018_right.bind (run row27686Orientation.signs 30 0x21a7a27132a0213021a7a273a073a372a27132a0213021a7a273a073a372a27132a0213021a7a273a0735371327032a7a07275a15471a37143717031) = box27686_23_gram2024_run0 :=
  box27686_23_gram2024_run0_eq

private def box27686_23_gram2024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2024_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram2024_left : Option (Grid 12) := box27686_23_gram2024_leftRows.map Grid.ofRows
private theorem box27686_23_gram2024_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2024_run0 0 0 1 10 (128517674419536) false = box27686_23_gram2024_left := by decide +kernel

private def box27686_23_gram2024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2024_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram2024_right : Option (Grid 12) := box27686_23_gram2024_rightRows.map Grid.ofRows
private theorem box27686_23_gram2024_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2024_run0 0 0 1 10 (128517674419536) true = box27686_23_gram2024_right := by decide +kernel

private def box27686_23_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2024_left.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073975376a2a271a0517051405195415031a6212130321021a7914361525371a27152712130321043a721a787a35273504387a175a154a150a1a471a371a2712130))).map Grid.toRows)
private def box27686_23_gram2025_run0 : Option (Grid 12) := box27686_23_gram2025_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2025_run0_eq : (box27686_23_gram2024_left.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073975376a2a271a0517051405195415031a6212130321021a7914361525371a27152712130321043a721a787a35273504387a175a154a150a1a471a371a2712130)) = box27686_23_gram2025_run0 := by decide +kernel

private def box27686_23_gram2025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2025_run0.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073))).map Grid.toRows)
private def box27686_23_gram2025_run32 : Option (Grid 12) := box27686_23_gram2025_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2025_run32_eq : (box27686_23_gram2025_run0.bind (run row27686Orientation.signs 32 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073)) = box27686_23_gram2025_run32 := by decide +kernel

private def box27686_23_gram2025_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2025_run32.bind (run row27686Orientation.signs 2 0xa382a372))).map Grid.toRows)
private def box27686_23_gram2025_run64 : Option (Grid 12) := box27686_23_gram2025_run64Rows.map Grid.ofRows
private theorem box27686_23_gram2025_run64_eq : (box27686_23_gram2025_run32.bind (run row27686Orientation.signs 2 0xa382a372)) = box27686_23_gram2025_run64 := by decide +kernel

private theorem box27686_23_gram2025_run : box27686_23_gram2024_left.bind (run row27686Orientation.signs 66 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073975376a2a271a0517051405195415031a6212130321021a7914361525371a27152712130321043a721a787a35273504387a175a154a150a1a471a371a2712130) = box27686_23_gram2025_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073975376a2a271a0517051405195415031a6212130321021a7914361525371a27152712130321043a721a787a35273504387a175a154a150a1a471a371a2712130 box27686_23_gram2025_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073 box27686_23_gram2025_run32_eq (box27686_23_gram2025_run64_eq))

def box27686_23_gram2025 : Tree 12 := .close 66 0xa382a372a27182612130321086b996b821a798b69675617582a3a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a582738073975376a2a271a0517051405195415031a6212130321021a7914361525371a27152712130321043a721a787a35273504387a175a154a150a1a471a371a2712130
private theorem box27686_23_gram2025_checked : box27686_23_gram2025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2024_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2025_run (by decide +kernel)

private def box27686_23_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2024_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_23_gram2026_run0 : Option (Grid 12) := box27686_23_gram2026_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2026_run0_eq : (box27686_23_gram2024_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_23_gram2026_run0 := by decide +kernel

private theorem box27686_23_gram2026_run : box27686_23_gram2024_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_23_gram2026_run0 :=
  box27686_23_gram2026_run0_eq

def box27686_23_gram2026 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_23_gram2026_checked : box27686_23_gram2026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2024_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2026_run (by decide +kernel)

def box27686_23_gram2024 : Tree 12 := .split 30 0x21a7a27132a0213021a7a273a073a372a27132a0213021a7a273a073a372a27132a0213021a7a273a0735371327032a7a07275a15471a37143717031 1 10 (128517674419536) box27686_23_gram2025 box27686_23_gram2026
private theorem box27686_23_gram2024_checked : box27686_23_gram2024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2018_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2024_run box27686_23_gram2024_left_eq box27686_23_gram2024_right_eq box27686_23_gram2025_checked box27686_23_gram2026_checked

def box27686_23_gram2018 : Tree 12 := .split 2 0x43a7a371 1 7 (-37428029159915) box27686_23_gram2019 box27686_23_gram2024
private theorem box27686_23_gram2018_checked : box27686_23_gram2018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2017_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2018_run box27686_23_gram2018_left_eq box27686_23_gram2018_right_eq box27686_23_gram2019_checked box27686_23_gram2024_checked

private def box27686_23_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2017_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_23_gram2027_run0 : Option (Grid 12) := box27686_23_gram2027_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2027_run0_eq : (box27686_23_gram2017_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_23_gram2027_run0 := by decide +kernel

private theorem box27686_23_gram2027_run : box27686_23_gram2017_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_23_gram2027_run0 :=
  box27686_23_gram2027_run0_eq

private def box27686_23_gram2027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2027_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram2027_left : Option (Grid 12) := box27686_23_gram2027_leftRows.map Grid.ofRows
private theorem box27686_23_gram2027_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2027_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram2027_left := by decide +kernel

private def box27686_23_gram2027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2027_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram2027_right : Option (Grid 12) := box27686_23_gram2027_rightRows.map Grid.ofRows
private theorem box27686_23_gram2027_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2027_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram2027_right := by decide +kernel

private def box27686_23_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2027_left.bind (run row27686Orientation.signs 8 0x21304031327043a732a79143a3717031))).map Grid.toRows)
private def box27686_23_gram2028_run0 : Option (Grid 12) := box27686_23_gram2028_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2028_run0_eq : (box27686_23_gram2027_left.bind (run row27686Orientation.signs 8 0x21304031327043a732a79143a3717031)) = box27686_23_gram2028_run0 := by decide +kernel

private theorem box27686_23_gram2028_run : box27686_23_gram2027_left.bind (run row27686Orientation.signs 8 0x21304031327043a732a79143a3717031) = box27686_23_gram2028_run0 :=
  box27686_23_gram2028_run0_eq

private def box27686_23_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2028_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram2028_left : Option (Grid 12) := box27686_23_gram2028_leftRows.map Grid.ofRows
private theorem box27686_23_gram2028_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2028_run0 0 0 1 10 (128517674419536) false = box27686_23_gram2028_left := by decide +kernel

private def box27686_23_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2028_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram2028_right : Option (Grid 12) := box27686_23_gram2028_rightRows.map Grid.ofRows
private theorem box27686_23_gram2028_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2028_run0 0 0 1 10 (128517674419536) true = box27686_23_gram2028_right := by decide +kernel

private def box27686_23_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2028_left.bind (run row27686Orientation.signs 8 0x95416021547184a787a375a1a471a371))).map Grid.toRows)
private def box27686_23_gram2029_run0 : Option (Grid 12) := box27686_23_gram2029_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2029_run0_eq : (box27686_23_gram2028_left.bind (run row27686Orientation.signs 8 0x95416021547184a787a375a1a471a371)) = box27686_23_gram2029_run0 := by decide +kernel

private theorem box27686_23_gram2029_run : box27686_23_gram2028_left.bind (run row27686Orientation.signs 8 0x95416021547184a787a375a1a471a371) = box27686_23_gram2029_run0 :=
  box27686_23_gram2029_run0_eq

private def box27686_23_gram2029_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2029_run0 0 0 3 7 (107613615115600) false).map Grid.toRows)
private def box27686_23_gram2029_left : Option (Grid 12) := box27686_23_gram2029_leftRows.map Grid.ofRows
private theorem box27686_23_gram2029_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2029_run0 0 0 3 7 (107613615115600) false = box27686_23_gram2029_left := by decide +kernel

private def box27686_23_gram2029_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2029_run0 0 0 3 7 (107613615115600) true).map Grid.toRows)
private def box27686_23_gram2029_right : Option (Grid 12) := box27686_23_gram2029_rightRows.map Grid.ofRows
private theorem box27686_23_gram2029_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2029_run0 0 0 3 7 (107613615115600) true = box27686_23_gram2029_right := by decide +kernel

private def box27686_23_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2029_left.bind (run row27686Orientation.signs 32 0x90a898b696758671762186b921a79675617598439571a271762198a084a0a9409740213021a761a58073a65376539143635252a1a271403132702130632043a732a787a35273a0739753a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram2030_run0 : Option (Grid 12) := box27686_23_gram2030_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2030_run0_eq : (box27686_23_gram2029_left.bind (run row27686Orientation.signs 32 0x90a898b696758671762186b921a79675617598439571a271762198a084a0a9409740213021a761a58073a65376539143635252a1a271403132702130632043a732a787a35273a0739753a0726072a3715371437170313270)) = box27686_23_gram2030_run0 := by decide +kernel

private def box27686_23_gram2030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2030_run0.bind (run row27686Orientation.signs 12 0x90a898b696758671762186b921a79675617598439571a271))).map Grid.toRows)
private def box27686_23_gram2030_run32 : Option (Grid 12) := box27686_23_gram2030_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2030_run32_eq : (box27686_23_gram2030_run0.bind (run row27686Orientation.signs 12 0x90a898b696758671762186b921a79675617598439571a271)) = box27686_23_gram2030_run32 := by decide +kernel

private theorem box27686_23_gram2030_run : box27686_23_gram2029_left.bind (run row27686Orientation.signs 44 0x90a898b696758671762186b921a79675617598439571a271762198a084a0a9409740213021a761a58073a65376539143635252a1a271403132702130632043a732a787a35273a0739753a0726072a3715371437170313270) = box27686_23_gram2030_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x90a898b696758671762186b921a79675617598439571a271762198a084a0a9409740213021a761a58073a65376539143635252a1a271403132702130632043a732a787a35273a0739753a0726072a3715371437170313270 box27686_23_gram2030_run0_eq (box27686_23_gram2030_run32_eq)

def box27686_23_gram2030 : Tree 12 := .close 44 0x90a898b696758671762186b921a79675617598439571a271762198a084a0a9409740213021a761a58073a65376539143635252a1a271403132702130632043a732a787a35273a0739753a0726072a3715371437170313270
private theorem box27686_23_gram2030_checked : box27686_23_gram2030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2029_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2030_run (by decide +kernel)

private def box27686_23_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2029_right.bind (run row27686Orientation.signs 32 0x82612130321086b996b821a79675617598a382a38673a372635252a19571a27152717621632182a0a940984097402130321021a78493807376539143615252a1a271403198a084a0a9402130632043a732a787a35273a0738073a072a3715371437197317031))).map Grid.toRows)
private def box27686_23_gram2031_run0 : Option (Grid 12) := box27686_23_gram2031_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2031_run0_eq : (box27686_23_gram2029_right.bind (run row27686Orientation.signs 32 0x82612130321086b996b821a79675617598a382a38673a372635252a19571a27152717621632182a0a940984097402130321021a78493807376539143615252a1a271403198a084a0a9402130632043a732a787a35273a0738073a072a3715371437197317031)) = box27686_23_gram2031_run0 := by decide +kernel

private def box27686_23_gram2031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2031_run0.bind (run row27686Orientation.signs 19 0x82612130321086b996b821a79675617598a382a38673a372635252a19571a271527176216321))).map Grid.toRows)
private def box27686_23_gram2031_run32 : Option (Grid 12) := box27686_23_gram2031_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2031_run32_eq : (box27686_23_gram2031_run0.bind (run row27686Orientation.signs 19 0x82612130321086b996b821a79675617598a382a38673a372635252a19571a271527176216321)) = box27686_23_gram2031_run32 := by decide +kernel

private theorem box27686_23_gram2031_run : box27686_23_gram2029_right.bind (run row27686Orientation.signs 51 0x82612130321086b996b821a79675617598a382a38673a372635252a19571a27152717621632182a0a940984097402130321021a78493807376539143615252a1a271403198a084a0a9402130632043a732a787a35273a0738073a072a3715371437197317031) = box27686_23_gram2031_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x82612130321086b996b821a79675617598a382a38673a372635252a19571a27152717621632182a0a940984097402130321021a78493807376539143615252a1a271403198a084a0a9402130632043a732a787a35273a0738073a072a3715371437197317031 box27686_23_gram2031_run0_eq (box27686_23_gram2031_run32_eq)

def box27686_23_gram2031 : Tree 12 := .close 51 0x82612130321086b996b821a79675617598a382a38673a372635252a19571a27152717621632182a0a940984097402130321021a78493807376539143615252a1a271403198a084a0a9402130632043a732a787a35273a0738073a072a3715371437197317031
private theorem box27686_23_gram2031_checked : box27686_23_gram2031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2029_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2031_run (by decide +kernel)

def box27686_23_gram2029 : Tree 12 := .split 8 0x95416021547184a787a375a1a471a371 3 7 (107613615115600) box27686_23_gram2030 box27686_23_gram2031
private theorem box27686_23_gram2029_checked : box27686_23_gram2029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2028_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2029_run box27686_23_gram2029_left_eq box27686_23_gram2029_right_eq box27686_23_gram2030_checked box27686_23_gram2031_checked

private def box27686_23_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2028_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_23_gram2032_run0 : Option (Grid 12) := box27686_23_gram2032_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2032_run0_eq : (box27686_23_gram2028_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_23_gram2032_run0 := by decide +kernel

private theorem box27686_23_gram2032_run : box27686_23_gram2028_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_23_gram2032_run0 :=
  box27686_23_gram2032_run0_eq

def box27686_23_gram2032 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_23_gram2032_checked : box27686_23_gram2032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2028_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2032_run (by decide +kernel)

def box27686_23_gram2028 : Tree 12 := .split 8 0x21304031327043a732a79143a3717031 1 10 (128517674419536) box27686_23_gram2029 box27686_23_gram2032
private theorem box27686_23_gram2028_checked : box27686_23_gram2028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2027_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2028_run box27686_23_gram2028_left_eq box27686_23_gram2028_right_eq box27686_23_gram2029_checked box27686_23_gram2032_checked

private def box27686_23_gram2033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2027_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_23_gram2033_run0 : Option (Grid 12) := box27686_23_gram2033_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2033_run0_eq : (box27686_23_gram2027_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a3212130321021a7a2712130321032a721a7a371a271)) = box27686_23_gram2033_run0 := by decide +kernel

private theorem box27686_23_gram2033_run : box27686_23_gram2027_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a3212130321021a7a2712130321032a721a7a371a271) = box27686_23_gram2033_run0 :=
  box27686_23_gram2033_run0_eq

def box27686_23_gram2033 : Tree 12 := .close 15 0x321021a7a273a372a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_23_gram2033_checked : box27686_23_gram2033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2027_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2033_run (by decide +kernel)

def box27686_23_gram2027 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-37428029159915) box27686_23_gram2028 box27686_23_gram2033
private theorem box27686_23_gram2027_checked : box27686_23_gram2027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2017_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2027_run box27686_23_gram2027_left_eq box27686_23_gram2027_right_eq box27686_23_gram2028_checked box27686_23_gram2033_checked

def box27686_23_gram2017 : Tree 12 := .split 1 0xa471 3 7 (101695526944653) box27686_23_gram2018 box27686_23_gram2027
private theorem box27686_23_gram2017_checked : box27686_23_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2016_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2017_run box27686_23_gram2017_left_eq box27686_23_gram2017_right_eq box27686_23_gram2018_checked box27686_23_gram2027_checked

private def box27686_23_gram2034_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2016_right.bind (run row27686Orientation.signs 11 0x2130327070a2a05150315043534132a7a27354a1a371))).map Grid.toRows)
private def box27686_23_gram2034_run0 : Option (Grid 12) := box27686_23_gram2034_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2034_run0_eq : (box27686_23_gram2016_right.bind (run row27686Orientation.signs 11 0x2130327070a2a05150315043534132a7a27354a1a371)) = box27686_23_gram2034_run0 := by decide +kernel

private theorem box27686_23_gram2034_run : box27686_23_gram2016_right.bind (run row27686Orientation.signs 11 0x2130327070a2a05150315043534132a7a27354a1a371) = box27686_23_gram2034_run0 :=
  box27686_23_gram2034_run0_eq

private def box27686_23_gram2034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2034_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram2034_left : Option (Grid 12) := box27686_23_gram2034_leftRows.map Grid.ofRows
private theorem box27686_23_gram2034_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2034_run0 0 0 3 7 (101695526944653) false = box27686_23_gram2034_left := by decide +kernel

private def box27686_23_gram2034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2034_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram2034_right : Option (Grid 12) := box27686_23_gram2034_rightRows.map Grid.ofRows
private theorem box27686_23_gram2034_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2034_run0 0 0 3 7 (101695526944653) true = box27686_23_gram2034_right := by decide +kernel

private def box27686_23_gram2035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2034_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_23_gram2035_run0 : Option (Grid 12) := box27686_23_gram2035_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2035_run0_eq : (box27686_23_gram2034_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271)) = box27686_23_gram2035_run0 := by decide +kernel

private theorem box27686_23_gram2035_run : box27686_23_gram2034_left.bind (run row27686Orientation.signs 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271) = box27686_23_gram2035_run0 :=
  box27686_23_gram2035_run0_eq

def box27686_23_gram2035 : Tree 12 := .close 15 0x321032a721a7a273a372a3212130321021a7a2733271213032a7a3713271
private theorem box27686_23_gram2035_checked : box27686_23_gram2035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2034_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2035_run (by decide +kernel)

private def box27686_23_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2034_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371))).map Grid.toRows)
private def box27686_23_gram2036_run0 : Option (Grid 12) := box27686_23_gram2036_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2036_run0_eq : (box27686_23_gram2034_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371)) = box27686_23_gram2036_run0 := by decide +kernel

private theorem box27686_23_gram2036_run : box27686_23_gram2034_right.bind (run row27686Orientation.signs 8 0x312021a7a273a3723271213032a7a371) = box27686_23_gram2036_run0 :=
  box27686_23_gram2036_run0_eq

def box27686_23_gram2036 : Tree 12 := .close 8 0x312021a7a273a3723271213032a7a371
private theorem box27686_23_gram2036_checked : box27686_23_gram2036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2034_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2036_run (by decide +kernel)

def box27686_23_gram2034 : Tree 12 := .split 11 0x2130327070a2a05150315043534132a7a27354a1a371 3 7 (101695526944653) box27686_23_gram2035 box27686_23_gram2036
private theorem box27686_23_gram2034_checked : box27686_23_gram2034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2016_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2034_run box27686_23_gram2034_left_eq box27686_23_gram2034_right_eq box27686_23_gram2035_checked box27686_23_gram2036_checked

def box27686_23_gram2016 : Tree 12 := .split 3 0x327043717031 1 10 (139903880076989) box27686_23_gram2017 box27686_23_gram2034
theorem box27686_23_gram2016_checked : box27686_23_gram2016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1976_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2016_run box27686_23_gram2016_left_eq box27686_23_gram2016_right_eq box27686_23_gram2017_checked box27686_23_gram2034_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

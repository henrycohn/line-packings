module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2016_left.bind (run row27686Orientation.signs 4 0x92303270a3717031))).map Grid.toRows)
private def box27686_24_gram2017_run0 : Option (Grid 12) := box27686_24_gram2017_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2017_run0_eq : (box27686_24_gram2016_left.bind (run row27686Orientation.signs 4 0x92303270a3717031)) = box27686_24_gram2017_run0 := by decide +kernel

private theorem box27686_24_gram2017_run : box27686_24_gram2016_left.bind (run row27686Orientation.signs 4 0x92303270a3717031) = box27686_24_gram2017_run0 :=
  box27686_24_gram2017_run0_eq

private def box27686_24_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2017_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram2017_left : Option (Grid 12) := box27686_24_gram2017_leftRows.map Grid.ofRows
private theorem box27686_24_gram2017_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2017_run0 0 0 1 10 (151587809946824) false = box27686_24_gram2017_left := by decide +kernel

private def box27686_24_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2017_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram2017_right : Option (Grid 12) := box27686_24_gram2017_rightRows.map Grid.ofRows
private theorem box27686_24_gram2017_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2017_run0 0 0 1 10 (151587809946824) true = box27686_24_gram2017_right := by decide +kernel

private def box27686_24_gram2018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2017_left.bind (run row27686Orientation.signs 4 0x43a787a182a1a471))).map Grid.toRows)
private def box27686_24_gram2018_run0 : Option (Grid 12) := box27686_24_gram2018_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2018_run0_eq : (box27686_24_gram2017_left.bind (run row27686Orientation.signs 4 0x43a787a182a1a471)) = box27686_24_gram2018_run0 := by decide +kernel

private theorem box27686_24_gram2018_run : box27686_24_gram2017_left.bind (run row27686Orientation.signs 4 0x43a787a182a1a471) = box27686_24_gram2018_run0 :=
  box27686_24_gram2018_run0_eq

private def box27686_24_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2018_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram2018_left : Option (Grid 12) := box27686_24_gram2018_leftRows.map Grid.ofRows
private theorem box27686_24_gram2018_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2018_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram2018_left := by decide +kernel

private def box27686_24_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2018_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram2018_right : Option (Grid 12) := box27686_24_gram2018_rightRows.map Grid.ofRows
private theorem box27686_24_gram2018_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2018_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram2018_right := by decide +kernel

private def box27686_24_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2018_left.bind (run row27686Orientation.signs 6 0x76536372537175a1a4717031))).map Grid.toRows)
private def box27686_24_gram2019_run0 : Option (Grid 12) := box27686_24_gram2019_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2019_run0_eq : (box27686_24_gram2018_left.bind (run row27686Orientation.signs 6 0x76536372537175a1a4717031)) = box27686_24_gram2019_run0 := by decide +kernel

private theorem box27686_24_gram2019_run : box27686_24_gram2018_left.bind (run row27686Orientation.signs 6 0x76536372537175a1a4717031) = box27686_24_gram2019_run0 :=
  box27686_24_gram2019_run0_eq

private def box27686_24_gram2019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2019_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2019_left : Option (Grid 12) := box27686_24_gram2019_leftRows.map Grid.ofRows
private theorem box27686_24_gram2019_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2019_run0 0 0 3 7 (72459287386114) false = box27686_24_gram2019_left := by decide +kernel

private def box27686_24_gram2019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2019_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2019_right : Option (Grid 12) := box27686_24_gram2019_rightRows.map Grid.ofRows
private theorem box27686_24_gram2019_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2019_run0 0 0 3 7 (72459287386114) true = box27686_24_gram2019_right := by decide +kernel

private def box27686_24_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2019_left.bind (run row27686Orientation.signs 32 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675617587a19671762161a581939571a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270))).map Grid.toRows)
private def box27686_24_gram2020_run0 : Option (Grid 12) := box27686_24_gram2020_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2020_run0_eq : (box27686_24_gram2019_left.bind (run row27686Orientation.signs 32 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675617587a19671762161a581939571a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270)) = box27686_24_gram2020_run0 := by decide +kernel

private def box27686_24_gram2020_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2020_run0.bind (run row27686Orientation.signs 32 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675))).map Grid.toRows)
private def box27686_24_gram2020_run32 : Option (Grid 12) := box27686_24_gram2020_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2020_run32_eq : (box27686_24_gram2020_run0.bind (run row27686Orientation.signs 32 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675)) = box27686_24_gram2020_run32 := by decide +kernel

private def box27686_24_gram2020_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2020_run32.bind (run row27686Orientation.signs 3 0x8691984086b9))).map Grid.toRows)
private def box27686_24_gram2020_run64 : Option (Grid 12) := box27686_24_gram2020_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2020_run64_eq : (box27686_24_gram2020_run32.bind (run row27686Orientation.signs 3 0x8691984086b9)) = box27686_24_gram2020_run64 := by decide +kernel

private theorem box27686_24_gram2020_run : box27686_24_gram2019_left.bind (run row27686Orientation.signs 67 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675617587a19671762161a581939571a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270) = box27686_24_gram2020_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675617587a19671762161a581939571a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270 box27686_24_gram2020_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675 box27686_24_gram2020_run32_eq (box27686_24_gram2020_run64_eq))

def box27686_24_gram2020 : Tree 12 := .close 67 0x8691984086b996b884a798b68732967182618621984086b996b884a798b661a5873296718261a6218621762186b998b661a5819396718261a62186217621984086b984a79675617587a19671762161a581939571a6219840974061a5a273827321738073a65376539143904363524031327084a743a787a352736372a3715371973170313270
private theorem box27686_24_gram2020_checked : box27686_24_gram2020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2019_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2020_run (by decide +kernel)

private def box27686_24_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2019_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675617587a1762161a5819376539571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a3715371973170313270))).map Grid.toRows)
private def box27686_24_gram2021_run0 : Option (Grid 12) := box27686_24_gram2021_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2021_run0_eq : (box27686_24_gram2019_right.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675617587a1762161a5819376539571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a3715371973170313270)) = box27686_24_gram2021_run0 := by decide +kernel

private def box27686_24_gram2021_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2021_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675))).map Grid.toRows)
private def box27686_24_gram2021_run32 : Option (Grid 12) := box27686_24_gram2021_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2021_run32_eq : (box27686_24_gram2021_run0.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675)) = box27686_24_gram2021_run32 := by decide +kernel

private def box27686_24_gram2021_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2021_run32.bind (run row27686Orientation.signs 3 0xa283a273a382))).map Grid.toRows)
private def box27686_24_gram2021_run64 : Option (Grid 12) := box27686_24_gram2021_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2021_run64_eq : (box27686_24_gram2021_run32.bind (run row27686Orientation.signs 3 0xa283a273a382)) = box27686_24_gram2021_run64 := by decide +kernel

private theorem box27686_24_gram2021_run : box27686_24_gram2019_right.bind (run row27686Orientation.signs 67 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675617587a1762161a5819376539571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a3715371973170313270) = box27686_24_gram2021_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675617587a1762161a5819376539571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a3715371973170313270 box27686_24_gram2021_run0_eq (run_from_eq row27686Orientation.signs 32 3 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675 box27686_24_gram2021_run32_eq (box27686_24_gram2021_run64_eq))

def box27686_24_gram2021 : Tree 12 := .close 67 0xa283a273a382826186b996b898b661a58193a67196717621984086b984a798b661a580738732a671967182618621762186b998b661a59671a62186217621984086b984a79675617587a1762161a5819376539571a6219840974061a5a273827321738073a6539143904363524031327084a743a732a787a352736372a3715371973170313270
private theorem box27686_24_gram2021_checked : box27686_24_gram2021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2019_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2021_run (by decide +kernel)

def box27686_24_gram2019 : Tree 12 := .split 6 0x76536372537175a1a4717031 3 7 (72459287386114) box27686_24_gram2020 box27686_24_gram2021
private theorem box27686_24_gram2019_checked : box27686_24_gram2019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2018_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2019_run box27686_24_gram2019_left_eq box27686_24_gram2019_right_eq box27686_24_gram2020_checked box27686_24_gram2021_checked

private def box27686_24_gram2022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2018_right.bind (run row27686Orientation.signs 19 0x32a052736372a051503132a0a2737653637253713270a0735073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram2022_run0 : Option (Grid 12) := box27686_24_gram2022_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2022_run0_eq : (box27686_24_gram2018_right.bind (run row27686Orientation.signs 19 0x32a052736372a051503132a0a2737653637253713270a0735073a07287a175a1a471a3717031)) = box27686_24_gram2022_run0 := by decide +kernel

private theorem box27686_24_gram2022_run : box27686_24_gram2018_right.bind (run row27686Orientation.signs 19 0x32a052736372a051503132a0a2737653637253713270a0735073a07287a175a1a471a3717031) = box27686_24_gram2022_run0 :=
  box27686_24_gram2022_run0_eq

private def box27686_24_gram2022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2022_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2022_left : Option (Grid 12) := box27686_24_gram2022_leftRows.map Grid.ofRows
private theorem box27686_24_gram2022_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2022_run0 0 0 3 7 (72459287386114) false = box27686_24_gram2022_left := by decide +kernel

private def box27686_24_gram2022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2022_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2022_right : Option (Grid 12) := box27686_24_gram2022_rightRows.map Grid.ofRows
private theorem box27686_24_gram2022_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2022_run0 0 0 3 7 (72459287386114) true = box27686_24_gram2022_right := by decide +kernel

private def box27686_24_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2022_left.bind (run row27686Orientation.signs 32 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a62132a021a76175a2739731762198a032a0a940974021a761a5a27321738073a6537653914390436352a0515031403132a043a732a787a3a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2023_run0 : Option (Grid 12) := box27686_24_gram2023_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2023_run0_eq : (box27686_24_gram2022_left.bind (run row27686Orientation.signs 32 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a62132a021a76175a2739731762198a032a0a940974021a761a5a27321738073a6537653914390436352a0515031403132a043a732a787a3a072a371537143717031)) = box27686_24_gram2023_run0 := by decide +kernel

private def box27686_24_gram2023_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2023_run0.bind (run row27686Orientation.signs 32 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a621))).map Grid.toRows)
private def box27686_24_gram2023_run32 : Option (Grid 12) := box27686_24_gram2023_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2023_run32_eq : (box27686_24_gram2023_run0.bind (run row27686Orientation.signs 32 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a621)) = box27686_24_gram2023_run32 := by decide +kernel

private def box27686_24_gram2023_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2023_run32.bind (run row27686Orientation.signs 6 0x86b998b661a5a67196718261))).map Grid.toRows)
private def box27686_24_gram2023_run64 : Option (Grid 12) := box27686_24_gram2023_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2023_run64_eq : (box27686_24_gram2023_run32.bind (run row27686Orientation.signs 6 0x86b998b661a5a67196718261)) = box27686_24_gram2023_run64 := by decide +kernel

private theorem box27686_24_gram2023_run : box27686_24_gram2022_left.bind (run row27686Orientation.signs 70 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a62132a021a76175a2739731762198a032a0a940974021a761a5a27321738073a6537653914390436352a0515031403132a043a732a787a3a072a371537143717031) = box27686_24_gram2023_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a62132a021a76175a2739731762198a032a0a940974021a761a5a27321738073a6537653914390436352a0515031403132a043a732a787a3a072a371537143717031 box27686_24_gram2023_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a621 box27686_24_gram2023_run32_eq (box27686_24_gram2023_run64_eq))

private def box27686_24_gram2023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2023_run64 0 0 1 7 (-54997172498633) false).map Grid.toRows)
private def box27686_24_gram2023_left : Option (Grid 12) := box27686_24_gram2023_leftRows.map Grid.ofRows
private theorem box27686_24_gram2023_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2023_run64 0 0 1 7 (-54997172498633) false = box27686_24_gram2023_left := by decide +kernel

private def box27686_24_gram2023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2023_run64 0 0 1 7 (-54997172498633) true).map Grid.toRows)
private def box27686_24_gram2023_right : Option (Grid 12) := box27686_24_gram2023_rightRows.map Grid.ofRows
private theorem box27686_24_gram2023_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2023_run64 0 0 1 7 (-54997172498633) true = box27686_24_gram2023_right := by decide +kernel

private def box27686_24_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2023_left.bind (run row27686Orientation.signs 32 0x409898b6987380739043967184719741973140318621762198a082a0a94086b984a721a798b661a587a380a3a2732173a0739143a072a6719671a471a371437182619731703186217621))).map Grid.toRows)
private def box27686_24_gram2024_run0 : Option (Grid 12) := box27686_24_gram2024_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2024_run0_eq : (box27686_24_gram2023_left.bind (run row27686Orientation.signs 32 0x409898b6987380739043967184719741973140318621762198a082a0a94086b984a721a798b661a587a380a3a2732173a0739143a072a6719671a471a371437182619731703186217621)) = box27686_24_gram2024_run0 := by decide +kernel

private def box27686_24_gram2024_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2024_run0.bind (run row27686Orientation.signs 5 0x409898b6987380739043))).map Grid.toRows)
private def box27686_24_gram2024_run32 : Option (Grid 12) := box27686_24_gram2024_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2024_run32_eq : (box27686_24_gram2024_run0.bind (run row27686Orientation.signs 5 0x409898b6987380739043)) = box27686_24_gram2024_run32 := by decide +kernel

private theorem box27686_24_gram2024_run : box27686_24_gram2023_left.bind (run row27686Orientation.signs 37 0x409898b6987380739043967184719741973140318621762198a082a0a94086b984a721a798b661a587a380a3a2732173a0739143a072a6719671a471a371437182619731703186217621) = box27686_24_gram2024_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b6987380739043967184719741973140318621762198a082a0a94086b984a721a798b661a587a380a3a2732173a0739143a072a6719671a471a371437182619731703186217621 box27686_24_gram2024_run0_eq (box27686_24_gram2024_run32_eq)

def box27686_24_gram2024 : Tree 12 := .close 37 0x409898b6987380739043967184719741973140318621762198a082a0a94086b984a721a798b661a587a380a3a2732173a0739143a072a6719671a471a371437182619731703186217621
private theorem box27686_24_gram2024_checked : box27686_24_gram2024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2023_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2024_run (by decide +kernel)

private def box27686_24_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2023_right.bind (run row27686Orientation.signs 31 0x819798b687a3a37281329671826197318621762182a032a0213086b932a721a798b6617580a3a273a0739143a07275a19671a37143718261973170318621))).map Grid.toRows)
private def box27686_24_gram2025_run0 : Option (Grid 12) := box27686_24_gram2025_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2025_run0_eq : (box27686_24_gram2023_right.bind (run row27686Orientation.signs 31 0x819798b687a3a37281329671826197318621762182a032a0213086b932a721a798b6617580a3a273a0739143a07275a19671a37143718261973170318621)) = box27686_24_gram2025_run0 := by decide +kernel

private theorem box27686_24_gram2025_run : box27686_24_gram2023_right.bind (run row27686Orientation.signs 31 0x819798b687a3a37281329671826197318621762182a032a0213086b932a721a798b6617580a3a273a0739143a07275a19671a37143718261973170318621) = box27686_24_gram2025_run0 :=
  box27686_24_gram2025_run0_eq

def box27686_24_gram2025 : Tree 12 := .close 31 0x819798b687a3a37281329671826197318621762182a032a0213086b932a721a798b6617580a3a273a0739143a07275a19671a37143718261973170318621
private theorem box27686_24_gram2025_checked : box27686_24_gram2025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2023_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2025_run (by decide +kernel)

def box27686_24_gram2023 : Tree 12 := .split 70 0x86b998b661a5a6719671826186b998b661a5a6719671862186b998b661a5a67196718621762186b998b661a5827321739671a6218621762132a021a761a58273a62161a5a273217382a1a62132a021a76175a2739731762198a032a0a940974021a761a5a27321738073a6537653914390436352a0515031403132a043a732a787a3a072a371537143717031 1 7 (-54997172498633) box27686_24_gram2024 box27686_24_gram2025
private theorem box27686_24_gram2023_checked : box27686_24_gram2023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2022_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2023_run box27686_24_gram2023_left_eq box27686_24_gram2023_right_eq box27686_24_gram2024_checked box27686_24_gram2025_checked

private def box27686_24_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2022_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731762198a032a0a9409740213021a761a5a273807391439043a05150314031a62132a0213043a732a721a761a587a3a273a073a653a0726352a371537143717031))).map Grid.toRows)
private def box27686_24_gram2026_run0 : Option (Grid 12) := box27686_24_gram2026_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2026_run0_eq : (box27686_24_gram2022_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731762198a032a0a9409740213021a761a5a273807391439043a05150314031a62132a0213043a732a721a761a587a3a273a073a653a0726352a371537143717031)) = box27686_24_gram2026_run0 := by decide +kernel

private def box27686_24_gram2026_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2026_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731))).map Grid.toRows)
private def box27686_24_gram2026_run32 : Option (Grid 12) := box27686_24_gram2026_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2026_run32_eq : (box27686_24_gram2026_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731)) = box27686_24_gram2026_run32 := by decide +kernel

private def box27686_24_gram2026_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2026_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0))).map Grid.toRows)
private def box27686_24_gram2026_run64 : Option (Grid 12) := box27686_24_gram2026_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2026_run64_eq : (box27686_24_gram2026_run32.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0)) = box27686_24_gram2026_run64 := by decide +kernel

private def box27686_24_gram2026_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2026_run64.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2))).map Grid.toRows)
private def box27686_24_gram2026_run96 : Option (Grid 12) := box27686_24_gram2026_run96Rows.map Grid.ofRows
private theorem box27686_24_gram2026_run96_eq : (box27686_24_gram2026_run64.bind (run row27686Orientation.signs 15 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2)) = box27686_24_gram2026_run96 := by decide +kernel

private theorem box27686_24_gram2026_run : box27686_24_gram2022_right.bind (run row27686Orientation.signs 111 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731762198a032a0a9409740213021a761a5a273807391439043a05150314031a62132a0213043a732a721a761a587a3a273a073a653a0726352a371537143717031) = box27686_24_gram2026_run96 :=
  run_from_eq row27686Orientation.signs 32 79 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731762198a032a0a9409740213021a761a5a273807391439043a05150314031a62132a0213043a732a721a761a587a3a273a073a653a0726352a371537143717031 box27686_24_gram2026_run0_eq (run_from_eq row27686Orientation.signs 32 47 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731 box27686_24_gram2026_run32_eq (run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0 box27686_24_gram2026_run64_eq (box27686_24_gram2026_run96_eq)))

def box27686_24_gram2026 : Tree 12 := .close 111 0x63b996b8b39898b696716371984086b996b884a798b661a587a3807380a2a3728732a6719671826197318621762198a032a0a9409740213086b998b661a587a3a2738273807391439043a372a67196718261973140318621762198a032a0a9409740213086b943a721a798b661a587a3a2738273807391439043a37282a1a671967140318621762132a0213043a721a7617587a3a2738273a37282a19731762198a032a0a9409740213021a761a5a273807391439043a05150314031a62132a0213043a732a721a761a587a3a273a073a653a0726352a371537143717031
private theorem box27686_24_gram2026_checked : box27686_24_gram2026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2022_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2026_run (by decide +kernel)

def box27686_24_gram2022 : Tree 12 := .split 19 0x32a052736372a051503132a0a2737653637253713270a0735073a07287a175a1a471a3717031 3 7 (72459287386114) box27686_24_gram2023 box27686_24_gram2026
private theorem box27686_24_gram2022_checked : box27686_24_gram2022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2018_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2022_run box27686_24_gram2022_left_eq box27686_24_gram2022_right_eq box27686_24_gram2023_checked box27686_24_gram2026_checked

def box27686_24_gram2018 : Tree 12 := .split 4 0x43a787a182a1a471 1 7 (-60678974701468) box27686_24_gram2019 box27686_24_gram2022
private theorem box27686_24_gram2018_checked : box27686_24_gram2018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2017_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2018_run box27686_24_gram2018_left_eq box27686_24_gram2018_right_eq box27686_24_gram2019_checked box27686_24_gram2022_checked

private def box27686_24_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2017_right.bind (run row27686Orientation.signs 4 0x43a761a587a1a471))).map Grid.toRows)
private def box27686_24_gram2027_run0 : Option (Grid 12) := box27686_24_gram2027_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2027_run0_eq : (box27686_24_gram2017_right.bind (run row27686Orientation.signs 4 0x43a761a587a1a471)) = box27686_24_gram2027_run0 := by decide +kernel

private theorem box27686_24_gram2027_run : box27686_24_gram2017_right.bind (run row27686Orientation.signs 4 0x43a761a587a1a471) = box27686_24_gram2027_run0 :=
  box27686_24_gram2027_run0_eq

private def box27686_24_gram2027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2027_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram2027_left : Option (Grid 12) := box27686_24_gram2027_leftRows.map Grid.ofRows
private theorem box27686_24_gram2027_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2027_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram2027_left := by decide +kernel

private def box27686_24_gram2027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2027_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram2027_right : Option (Grid 12) := box27686_24_gram2027_rightRows.map Grid.ofRows
private theorem box27686_24_gram2027_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2027_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram2027_right := by decide +kernel

private def box27686_24_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2027_left.bind (run row27686Orientation.signs 13 0x637252737653637253719731327032a7a67575a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram2028_run0 : Option (Grid 12) := box27686_24_gram2028_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2028_run0_eq : (box27686_24_gram2027_left.bind (run row27686Orientation.signs 13 0x637252737653637253719731327032a7a67575a1a471a3717031)) = box27686_24_gram2028_run0 := by decide +kernel

private theorem box27686_24_gram2028_run : box27686_24_gram2027_left.bind (run row27686Orientation.signs 13 0x637252737653637253719731327032a7a67575a1a471a3717031) = box27686_24_gram2028_run0 :=
  box27686_24_gram2028_run0_eq

private def box27686_24_gram2028_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2028_run0 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2028_left : Option (Grid 12) := box27686_24_gram2028_leftRows.map Grid.ofRows
private theorem box27686_24_gram2028_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2028_run0 0 0 3 7 (72459287386114) false = box27686_24_gram2028_left := by decide +kernel

private def box27686_24_gram2028_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2028_run0 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2028_right : Option (Grid 12) := box27686_24_gram2028_rightRows.map Grid.ofRows
private theorem box27686_24_gram2028_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2028_run0 0 0 3 7 (72459287386114) true = box27686_24_gram2028_right := by decide +kernel

private def box27686_24_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2028_left.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762186b961a5967596719571a621762198409740213021a761a5a27382738073914390434031a6213270213084a743a732a721a761a587a3a273a6536352a37170313270))).map Grid.toRows)
private def box27686_24_gram2029_run0 : Option (Grid 12) := box27686_24_gram2029_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2029_run0_eq : (box27686_24_gram2028_left.bind (run row27686Orientation.signs 32 0x96b898b69671862186b996b898b661a59671a6218621762186b961a5967596719571a621762198409740213021a761a5a27382738073914390434031a6213270213084a743a732a721a761a587a3a273a6536352a37170313270)) = box27686_24_gram2029_run0 := by decide +kernel

private def box27686_24_gram2029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2029_run0.bind (run row27686Orientation.signs 13 0x96b898b69671862186b996b898b661a59671a6218621762186b9))).map Grid.toRows)
private def box27686_24_gram2029_run32 : Option (Grid 12) := box27686_24_gram2029_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2029_run32_eq : (box27686_24_gram2029_run0.bind (run row27686Orientation.signs 13 0x96b898b69671862186b996b898b661a59671a6218621762186b9)) = box27686_24_gram2029_run32 := by decide +kernel

private theorem box27686_24_gram2029_run : box27686_24_gram2028_left.bind (run row27686Orientation.signs 45 0x96b898b69671862186b996b898b661a59671a6218621762186b961a5967596719571a621762198409740213021a761a5a27382738073914390434031a6213270213084a743a732a721a761a587a3a273a6536352a37170313270) = box27686_24_gram2029_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b69671862186b996b898b661a59671a6218621762186b961a5967596719571a621762198409740213021a761a5a27382738073914390434031a6213270213084a743a732a721a761a587a3a273a6536352a37170313270 box27686_24_gram2029_run0_eq (box27686_24_gram2029_run32_eq)

def box27686_24_gram2029 : Tree 12 := .close 45 0x96b898b69671862186b996b898b661a59671a6218621762186b961a5967596719571a621762198409740213021a761a5a27382738073914390434031a6213270213084a743a732a721a761a587a3a273a6536352a37170313270
private theorem box27686_24_gram2029_checked : box27686_24_gram2029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2028_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2029_run (by decide +kernel)

private def box27686_24_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2028_right.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a67196718621762186b998b661a581939671a6218621762198409740213021a76175a2738273807391439043403176213270213084a743a732a761a587a3a273a65376536352a371537170313270))).map Grid.toRows)
private def box27686_24_gram2030_run0 : Option (Grid 12) := box27686_24_gram2030_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2030_run0_eq : (box27686_24_gram2028_right.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a67196718621762186b998b661a581939671a6218621762198409740213021a76175a2738273807391439043403176213270213084a743a732a761a587a3a273a65376536352a371537170313270)) = box27686_24_gram2030_run0 := by decide +kernel

private def box27686_24_gram2030_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2030_run0.bind (run row27686Orientation.signs 14 0x963163b996b8b39898b661a56375a67196718621762186b998b661a5))).map Grid.toRows)
private def box27686_24_gram2030_run32 : Option (Grid 12) := box27686_24_gram2030_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2030_run32_eq : (box27686_24_gram2030_run0.bind (run row27686Orientation.signs 14 0x963163b996b8b39898b661a56375a67196718621762186b998b661a5)) = box27686_24_gram2030_run32 := by decide +kernel

private theorem box27686_24_gram2030_run : box27686_24_gram2028_right.bind (run row27686Orientation.signs 46 0x963163b996b8b39898b661a56375a67196718621762186b998b661a581939671a6218621762198409740213021a76175a2738273807391439043403176213270213084a743a732a761a587a3a273a65376536352a371537170313270) = box27686_24_gram2030_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x963163b996b8b39898b661a56375a67196718621762186b998b661a581939671a6218621762198409740213021a76175a2738273807391439043403176213270213084a743a732a761a587a3a273a65376536352a371537170313270 box27686_24_gram2030_run0_eq (box27686_24_gram2030_run32_eq)

def box27686_24_gram2030 : Tree 12 := .close 46 0x963163b996b8b39898b661a56375a67196718621762186b998b661a581939671a6218621762198409740213021a76175a2738273807391439043403176213270213084a743a732a761a587a3a273a65376536352a371537170313270
private theorem box27686_24_gram2030_checked : box27686_24_gram2030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2028_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2030_run (by decide +kernel)

def box27686_24_gram2028 : Tree 12 := .split 13 0x637252737653637253719731327032a7a67575a1a471a3717031 3 7 (72459287386114) box27686_24_gram2029 box27686_24_gram2030
private theorem box27686_24_gram2028_checked : box27686_24_gram2028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2027_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2028_run box27686_24_gram2028_left_eq box27686_24_gram2028_right_eq box27686_24_gram2029_checked box27686_24_gram2030_checked

private def box27686_24_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2027_right.bind (run row27686Orientation.signs 32 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a587a3a273a3726451a621a3212130321021a761a5a273a6212130321021a7a273637254715371403132a0213032a7a273a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram2031_run0 : Option (Grid 12) := box27686_24_gram2031_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2031_run0_eq : (box27686_24_gram2027_right.bind (run row27686Orientation.signs 32 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a587a3a273a3726451a621a3212130321021a761a5a273a6212130321021a7a273637254715371403132a0213032a7a273a0739143a07275a1a471a37143717031)) = box27686_24_gram2031_run0 := by decide +kernel

private def box27686_24_gram2031_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2031_run0.bind (run row27686Orientation.signs 32 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a5))).map Grid.toRows)
private def box27686_24_gram2031_run32 : Option (Grid 12) := box27686_24_gram2031_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2031_run32_eq : (box27686_24_gram2031_run0.bind (run row27686Orientation.signs 32 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a5)) = box27686_24_gram2031_run32 := by decide +kernel

private def box27686_24_gram2031_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2031_run32.bind (run row27686Orientation.signs 1 0x73b6))).map Grid.toRows)
private def box27686_24_gram2031_run64 : Option (Grid 12) := box27686_24_gram2031_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2031_run64_eq : (box27686_24_gram2031_run32.bind (run row27686Orientation.signs 1 0x73b6)) = box27686_24_gram2031_run64 := by decide +kernel

private theorem box27686_24_gram2031_run : box27686_24_gram2027_right.bind (run row27686Orientation.signs 65 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a587a3a273a3726451a621a3212130321021a761a5a273a6212130321021a7a273637254715371403132a0213032a7a273a0739143a07275a1a471a37143717031) = box27686_24_gram2031_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a587a3a273a3726451a621a3212130321021a761a5a273a6212130321021a7a273637254715371403132a0213032a7a273a0739143a07275a1a471a37143717031 box27686_24_gram2031_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a5 box27686_24_gram2031_run32_eq (box27686_24_gram2031_run64_eq))

def box27686_24_gram2031 : Tree 12 := .close 65 0x73b6b3a6b796b785b794b76497a387a396a385a375a38573a963a943b492a4726472a3724372647192314231a6217621a3216321a9402130321042a732a721a761a587a3a273a3726451a621a3212130321021a761a5a273a6212130321021a7a273637254715371403132a0213032a7a273a0739143a07275a1a471a37143717031
private theorem box27686_24_gram2031_checked : box27686_24_gram2031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2027_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2031_run (by decide +kernel)

def box27686_24_gram2027 : Tree 12 := .split 4 0x43a761a587a1a471 1 7 (-60678974701468) box27686_24_gram2028 box27686_24_gram2031
private theorem box27686_24_gram2027_checked : box27686_24_gram2027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2017_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2027_run box27686_24_gram2027_left_eq box27686_24_gram2027_right_eq box27686_24_gram2028_checked box27686_24_gram2031_checked

def box27686_24_gram2017 : Tree 12 := .split 4 0x92303270a3717031 1 10 (151587809946824) box27686_24_gram2018 box27686_24_gram2027
theorem box27686_24_gram2017_checked : box27686_24_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2016_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2017_run box27686_24_gram2017_left_eq box27686_24_gram2017_right_eq box27686_24_gram2018_checked box27686_24_gram2027_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

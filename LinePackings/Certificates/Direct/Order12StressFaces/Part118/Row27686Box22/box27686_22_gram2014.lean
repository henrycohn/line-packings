module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram2014_run : box27686_22_gram1946_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1946_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1946_right

private def box27686_22_gram2014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1946_right 0 0 1 7 (-82443631517906) false).map Grid.toRows)
private def box27686_22_gram2014_left : Option (Grid 12) := box27686_22_gram2014_leftRows.map Grid.ofRows
private theorem box27686_22_gram2014_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1946_right 0 0 1 7 (-82443631517906) false = box27686_22_gram2014_left := by decide +kernel

private def box27686_22_gram2014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1946_right 0 0 1 7 (-82443631517906) true).map Grid.toRows)
private def box27686_22_gram2014_right : Option (Grid 12) := box27686_22_gram2014_rightRows.map Grid.ofRows
private theorem box27686_22_gram2014_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1946_right 0 0 1 7 (-82443631517906) true = box27686_22_gram2014_right := by decide +kernel

private def box27686_22_gram2015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2014_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_22_gram2015_run0 : Option (Grid 12) := box27686_22_gram2015_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2015_run0_eq : (box27686_22_gram2014_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_22_gram2015_run0 := by decide +kernel

private theorem box27686_22_gram2015_run : box27686_22_gram2014_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_22_gram2015_run0 :=
  box27686_22_gram2015_run0_eq

def box27686_22_gram2015 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_22_gram2015_checked : box27686_22_gram2015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2014_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2015_run (by decide +kernel)

private theorem box27686_22_gram2016_run : box27686_22_gram2014_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram2014_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram2014_right

private def box27686_22_gram2016_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2014_right 0 0 3 7 (160633008587680) false).map Grid.toRows)
private def box27686_22_gram2016_left : Option (Grid 12) := box27686_22_gram2016_leftRows.map Grid.ofRows
private theorem box27686_22_gram2016_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2014_right 0 0 3 7 (160633008587680) false = box27686_22_gram2016_left := by decide +kernel

private def box27686_22_gram2016_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2014_right 0 0 3 7 (160633008587680) true).map Grid.toRows)
private def box27686_22_gram2016_right : Option (Grid 12) := box27686_22_gram2016_rightRows.map Grid.ofRows
private theorem box27686_22_gram2016_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2014_right 0 0 3 7 (160633008587680) true = box27686_22_gram2016_right := by decide +kernel

private theorem box27686_22_gram2017_run : box27686_22_gram2016_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram2016_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram2016_left

private def box27686_22_gram2017_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2016_left 0 0 1 10 (162401289652454) false).map Grid.toRows)
private def box27686_22_gram2017_left : Option (Grid 12) := box27686_22_gram2017_leftRows.map Grid.ofRows
private theorem box27686_22_gram2017_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2016_left 0 0 1 10 (162401289652454) false = box27686_22_gram2017_left := by decide +kernel

private def box27686_22_gram2017_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2016_left 0 0 1 10 (162401289652454) true).map Grid.toRows)
private def box27686_22_gram2017_right : Option (Grid 12) := box27686_22_gram2017_rightRows.map Grid.ofRows
private theorem box27686_22_gram2017_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2016_left 0 0 1 10 (162401289652454) true = box27686_22_gram2017_right := by decide +kernel

private theorem box27686_22_gram2018_run : box27686_22_gram2017_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram2017_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram2017_left

private def box27686_22_gram2018_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2017_left 0 0 1 7 (-53969800961502) false).map Grid.toRows)
private def box27686_22_gram2018_left : Option (Grid 12) := box27686_22_gram2018_leftRows.map Grid.ofRows
private theorem box27686_22_gram2018_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2017_left 0 0 1 7 (-53969800961502) false = box27686_22_gram2018_left := by decide +kernel

private def box27686_22_gram2018_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2017_left 0 0 1 7 (-53969800961502) true).map Grid.toRows)
private def box27686_22_gram2018_right : Option (Grid 12) := box27686_22_gram2018_rightRows.map Grid.ofRows
private theorem box27686_22_gram2018_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2017_left 0 0 1 7 (-53969800961502) true = box27686_22_gram2018_right := by decide +kernel

private def box27686_22_gram2019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2018_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531))).map Grid.toRows)
private def box27686_22_gram2019_run0 : Option (Grid 12) := box27686_22_gram2019_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2019_run0_eq : (box27686_22_gram2018_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531)) = box27686_22_gram2019_run0 := by decide +kernel

private theorem box27686_22_gram2019_run : box27686_22_gram2018_left.bind (run row27686Orientation.signs 5 0xa751753171a575a17531) = box27686_22_gram2019_run0 :=
  box27686_22_gram2019_run0_eq

def box27686_22_gram2019 : Tree 12 := .close 5 0xa751753171a575a17531
private theorem box27686_22_gram2019_checked : box27686_22_gram2019.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2018_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2019_run (by decide +kernel)

private def box27686_22_gram2020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2018_right.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_22_gram2020_run0 : Option (Grid 12) := box27686_22_gram2020_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2020_run0_eq : (box27686_22_gram2018_right.bind (run row27686Orientation.signs 1 0x4371)) = box27686_22_gram2020_run0 := by decide +kernel

private theorem box27686_22_gram2020_run : box27686_22_gram2018_right.bind (run row27686Orientation.signs 1 0x4371) = box27686_22_gram2020_run0 :=
  box27686_22_gram2020_run0_eq

private def box27686_22_gram2020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2020_run0 0 0 3 7 (136931314847400) false).map Grid.toRows)
private def box27686_22_gram2020_left : Option (Grid 12) := box27686_22_gram2020_leftRows.map Grid.ofRows
private theorem box27686_22_gram2020_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2020_run0 0 0 3 7 (136931314847400) false = box27686_22_gram2020_left := by decide +kernel

private def box27686_22_gram2020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2020_run0 0 0 3 7 (136931314847400) true).map Grid.toRows)
private def box27686_22_gram2020_right : Option (Grid 12) := box27686_22_gram2020_rightRows.map Grid.ofRows
private theorem box27686_22_gram2020_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2020_run0 0 0 3 7 (136931314847400) true = box27686_22_gram2020_right := by decide +kernel

private def box27686_22_gram2021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2020_left.bind (run row27686Orientation.signs 7 0x3210213032102130a27332a7a371))).map Grid.toRows)
private def box27686_22_gram2021_run0 : Option (Grid 12) := box27686_22_gram2021_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2021_run0_eq : (box27686_22_gram2020_left.bind (run row27686Orientation.signs 7 0x3210213032102130a27332a7a371)) = box27686_22_gram2021_run0 := by decide +kernel

private theorem box27686_22_gram2021_run : box27686_22_gram2020_left.bind (run row27686Orientation.signs 7 0x3210213032102130a27332a7a371) = box27686_22_gram2021_run0 :=
  box27686_22_gram2021_run0_eq

private def box27686_22_gram2021_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2021_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram2021_left : Option (Grid 12) := box27686_22_gram2021_leftRows.map Grid.ofRows
private theorem box27686_22_gram2021_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2021_run0 0 0 1 10 (139583736444561) false = box27686_22_gram2021_left := by decide +kernel

private def box27686_22_gram2021_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2021_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram2021_right : Option (Grid 12) := box27686_22_gram2021_rightRows.map Grid.ofRows
private theorem box27686_22_gram2021_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2021_run0 0 0 1 10 (139583736444561) true = box27686_22_gram2021_right := by decide +kernel

private theorem box27686_22_gram2022_run : box27686_22_gram2021_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram2021_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram2021_left

private def box27686_22_gram2022_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2021_left 0 0 1 7 (-39732885683300) false).map Grid.toRows)
private def box27686_22_gram2022_left : Option (Grid 12) := box27686_22_gram2022_leftRows.map Grid.ofRows
private theorem box27686_22_gram2022_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2021_left 0 0 1 7 (-39732885683300) false = box27686_22_gram2022_left := by decide +kernel

private def box27686_22_gram2022_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2021_left 0 0 1 7 (-39732885683300) true).map Grid.toRows)
private def box27686_22_gram2022_right : Option (Grid 12) := box27686_22_gram2022_rightRows.map Grid.ofRows
private theorem box27686_22_gram2022_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2021_left 0 0 1 7 (-39732885683300) true = box27686_22_gram2022_right := by decide +kernel

private def box27686_22_gram2023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2022_left.bind (run row27686Orientation.signs 2 0x504375a1))).map Grid.toRows)
private def box27686_22_gram2023_run0 : Option (Grid 12) := box27686_22_gram2023_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2023_run0_eq : (box27686_22_gram2022_left.bind (run row27686Orientation.signs 2 0x504375a1)) = box27686_22_gram2023_run0 := by decide +kernel

private theorem box27686_22_gram2023_run : box27686_22_gram2022_left.bind (run row27686Orientation.signs 2 0x504375a1) = box27686_22_gram2023_run0 :=
  box27686_22_gram2023_run0_eq

private def box27686_22_gram2023_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2023_run0 0 0 3 7 (125080467977260) false).map Grid.toRows)
private def box27686_22_gram2023_left : Option (Grid 12) := box27686_22_gram2023_leftRows.map Grid.ofRows
private theorem box27686_22_gram2023_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2023_run0 0 0 3 7 (125080467977260) false = box27686_22_gram2023_left := by decide +kernel

private def box27686_22_gram2023_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2023_run0 0 0 3 7 (125080467977260) true).map Grid.toRows)
private def box27686_22_gram2023_right : Option (Grid 12) := box27686_22_gram2023_rightRows.map Grid.ofRows
private theorem box27686_22_gram2023_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2023_run0 0 0 3 7 (125080467977260) true = box27686_22_gram2023_right := by decide +kernel

private def box27686_22_gram2024_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2023_left.bind (run row27686Orientation.signs 13 0x21303210213032102130321050318230213032a7a37153717031))).map Grid.toRows)
private def box27686_22_gram2024_run0 : Option (Grid 12) := box27686_22_gram2024_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2024_run0_eq : (box27686_22_gram2023_left.bind (run row27686Orientation.signs 13 0x21303210213032102130321050318230213032a7a37153717031)) = box27686_22_gram2024_run0 := by decide +kernel

private theorem box27686_22_gram2024_run : box27686_22_gram2023_left.bind (run row27686Orientation.signs 13 0x21303210213032102130321050318230213032a7a37153717031) = box27686_22_gram2024_run0 :=
  box27686_22_gram2024_run0_eq

private def box27686_22_gram2024_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2024_run0 0 0 1 10 (128174959840615) false).map Grid.toRows)
private def box27686_22_gram2024_left : Option (Grid 12) := box27686_22_gram2024_leftRows.map Grid.ofRows
private theorem box27686_22_gram2024_left_eq : splitChild? row27686Orientation.signs box27686_22_gram2024_run0 0 0 1 10 (128174959840615) false = box27686_22_gram2024_left := by decide +kernel

private def box27686_22_gram2024_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram2024_run0 0 0 1 10 (128174959840615) true).map Grid.toRows)
private def box27686_22_gram2024_right : Option (Grid 12) := box27686_22_gram2024_rightRows.map Grid.ofRows
private theorem box27686_22_gram2024_right_eq : splitChild? row27686Orientation.signs box27686_22_gram2024_run0 0 0 1 10 (128174959840615) true = box27686_22_gram2024_right := by decide +kernel

private def box27686_22_gram2025_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2024_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762198a082a0a94061759753a271a0514051954150317621213061a58073914376a2547153715431a62132a043a787a3615275a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_22_gram2025_run0 : Option (Grid 12) := box27686_22_gram2025_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2025_run0_eq : (box27686_22_gram2024_left.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b661a5a67196718621762198a082a0a94061759753a271a0514051954150317621213061a58073914376a2547153715431a62132a043a787a3615275a152a1a471a371a271a051)) = box27686_22_gram2025_run0 := by decide +kernel

private def box27686_22_gram2025_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2025_run0.bind (run row27686Orientation.signs 10 0x108381a280a2826186b996b898b661a5a6719671))).map Grid.toRows)
private def box27686_22_gram2025_run32 : Option (Grid 12) := box27686_22_gram2025_run32Rows.map Grid.ofRows
private theorem box27686_22_gram2025_run32_eq : (box27686_22_gram2025_run0.bind (run row27686Orientation.signs 10 0x108381a280a2826186b996b898b661a5a6719671)) = box27686_22_gram2025_run32 := by decide +kernel

private theorem box27686_22_gram2025_run : box27686_22_gram2024_left.bind (run row27686Orientation.signs 42 0x108381a280a2826186b996b898b661a5a67196718621762198a082a0a94061759753a271a0514051954150317621213061a58073914376a2547153715431a62132a043a787a3615275a152a1a471a371a271a051) = box27686_22_gram2025_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x108381a280a2826186b996b898b661a5a67196718621762198a082a0a94061759753a271a0514051954150317621213061a58073914376a2547153715431a62132a043a787a3615275a152a1a471a371a271a051 box27686_22_gram2025_run0_eq (box27686_22_gram2025_run32_eq)

def box27686_22_gram2025 : Tree 12 := .close 42 0x108381a280a2826186b996b898b661a5a67196718621762198a082a0a94061759753a271a0514051954150317621213061a58073914376a2547153715431a62132a043a787a3615275a152a1a471a371a271a051
private theorem box27686_22_gram2025_checked : box27686_22_gram2025.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2024_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2025_run (by decide +kernel)

private def box27686_22_gram2026_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2024_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_22_gram2026_run0 : Option (Grid 12) := box27686_22_gram2026_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2026_run0_eq : (box27686_22_gram2024_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_22_gram2026_run0 := by decide +kernel

private theorem box27686_22_gram2026_run : box27686_22_gram2024_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_22_gram2026_run0 :=
  box27686_22_gram2026_run0_eq

def box27686_22_gram2026 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_22_gram2026_checked : box27686_22_gram2026.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2024_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2026_run (by decide +kernel)

def box27686_22_gram2024 : Tree 12 := .split 13 0x21303210213032102130321050318230213032a7a37153717031 1 10 (128174959840615) box27686_22_gram2025 box27686_22_gram2026
private theorem box27686_22_gram2024_checked : box27686_22_gram2024.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2023_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2024_run box27686_22_gram2024_left_eq box27686_22_gram2024_right_eq box27686_22_gram2025_checked box27686_22_gram2026_checked

private def box27686_22_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2023_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_22_gram2027_run0 : Option (Grid 12) := box27686_22_gram2027_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2027_run0_eq : (box27686_22_gram2023_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_22_gram2027_run0 := by decide +kernel

private theorem box27686_22_gram2027_run : box27686_22_gram2023_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_22_gram2027_run0 :=
  box27686_22_gram2027_run0_eq

def box27686_22_gram2027 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_22_gram2027_checked : box27686_22_gram2027.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2023_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2027_run (by decide +kernel)

def box27686_22_gram2023 : Tree 12 := .split 2 0x504375a1 3 7 (125080467977260) box27686_22_gram2024 box27686_22_gram2027
private theorem box27686_22_gram2023_checked : box27686_22_gram2023.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2022_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2023_run box27686_22_gram2023_left_eq box27686_22_gram2023_right_eq box27686_22_gram2024_checked box27686_22_gram2027_checked

private def box27686_22_gram2028_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2022_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_22_gram2028_run0 : Option (Grid 12) := box27686_22_gram2028_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2028_run0_eq : (box27686_22_gram2022_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_22_gram2028_run0 := by decide +kernel

private theorem box27686_22_gram2028_run : box27686_22_gram2022_right.bind (run row27686Orientation.signs 12 0x312032a721a7a271a3212130321021a7a271213032a7a371) = box27686_22_gram2028_run0 :=
  box27686_22_gram2028_run0_eq

def box27686_22_gram2028 : Tree 12 := .close 12 0x312032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_22_gram2028_checked : box27686_22_gram2028.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2022_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2028_run (by decide +kernel)

def box27686_22_gram2022 : Tree 12 := .split 0 0x0 1 7 (-39732885683300) box27686_22_gram2023 box27686_22_gram2028
private theorem box27686_22_gram2022_checked : box27686_22_gram2022.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2021_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2022_run box27686_22_gram2022_left_eq box27686_22_gram2022_right_eq box27686_22_gram2023_checked box27686_22_gram2028_checked

private def box27686_22_gram2029_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2021_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351))).map Grid.toRows)
private def box27686_22_gram2029_run0 : Option (Grid 12) := box27686_22_gram2029_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2029_run0_eq : (box27686_22_gram2021_right.bind (run row27686Orientation.signs 32 0x312032a721a7a273a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351)) = box27686_22_gram2029_run0 := by decide +kernel

private def box27686_22_gram2029_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2029_run0.bind (run row27686Orientation.signs 1 0x3120))).map Grid.toRows)
private def box27686_22_gram2029_run32 : Option (Grid 12) := box27686_22_gram2029_run32Rows.map Grid.ofRows
private theorem box27686_22_gram2029_run32_eq : (box27686_22_gram2029_run0.bind (run row27686Orientation.signs 1 0x3120)) = box27686_22_gram2029_run32 := by decide +kernel

private theorem box27686_22_gram2029_run : box27686_22_gram2021_right.bind (run row27686Orientation.signs 33 0x312032a721a7a273a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351) = box27686_22_gram2029_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x312032a721a7a273a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351 box27686_22_gram2029_run0_eq (box27686_22_gram2029_run32_eq)

def box27686_22_gram2029 : Tree 12 := .close 33 0x312032a721a7a273a372a3212130321032a7a271a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a3515341213032a754a1a351
private theorem box27686_22_gram2029_checked : box27686_22_gram2029.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2021_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2029_run (by decide +kernel)

def box27686_22_gram2021 : Tree 12 := .split 7 0x3210213032102130a27332a7a371 1 10 (139583736444561) box27686_22_gram2022 box27686_22_gram2029
private theorem box27686_22_gram2021_checked : box27686_22_gram2021.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2020_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2021_run box27686_22_gram2021_left_eq box27686_22_gram2021_right_eq box27686_22_gram2022_checked box27686_22_gram2029_checked

private def box27686_22_gram2030_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2020_right.bind (run row27686Orientation.signs 22 0xa372a271a25152312130321032a7a3212130321032a7a32121303210a2712130321032a7a2732173a3713271))).map Grid.toRows)
private def box27686_22_gram2030_run0 : Option (Grid 12) := box27686_22_gram2030_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2030_run0_eq : (box27686_22_gram2020_right.bind (run row27686Orientation.signs 22 0xa372a271a25152312130321032a7a3212130321032a7a32121303210a2712130321032a7a2732173a3713271)) = box27686_22_gram2030_run0 := by decide +kernel

private theorem box27686_22_gram2030_run : box27686_22_gram2020_right.bind (run row27686Orientation.signs 22 0xa372a271a25152312130321032a7a3212130321032a7a32121303210a2712130321032a7a2732173a3713271) = box27686_22_gram2030_run0 :=
  box27686_22_gram2030_run0_eq

def box27686_22_gram2030 : Tree 12 := .close 22 0xa372a271a25152312130321032a7a3212130321032a7a32121303210a2712130321032a7a2732173a3713271
private theorem box27686_22_gram2030_checked : box27686_22_gram2030.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2020_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2030_run (by decide +kernel)

def box27686_22_gram2020 : Tree 12 := .split 1 0x4371 3 7 (136931314847400) box27686_22_gram2021 box27686_22_gram2030
private theorem box27686_22_gram2020_checked : box27686_22_gram2020.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2018_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2020_run box27686_22_gram2020_left_eq box27686_22_gram2020_right_eq box27686_22_gram2021_checked box27686_22_gram2030_checked

def box27686_22_gram2018 : Tree 12 := .split 0 0x0 1 7 (-53969800961502) box27686_22_gram2019 box27686_22_gram2020
private theorem box27686_22_gram2018_checked : box27686_22_gram2018.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2017_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2018_run box27686_22_gram2018_left_eq box27686_22_gram2018_right_eq box27686_22_gram2019_checked box27686_22_gram2020_checked

private def box27686_22_gram2031_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2017_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_22_gram2031_run0 : Option (Grid 12) := box27686_22_gram2031_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2031_run0_eq : (box27686_22_gram2017_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_22_gram2031_run0 := by decide +kernel

private theorem box27686_22_gram2031_run : box27686_22_gram2017_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_22_gram2031_run0 :=
  box27686_22_gram2031_run0_eq

def box27686_22_gram2031 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_22_gram2031_checked : box27686_22_gram2031.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2017_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2031_run (by decide +kernel)

def box27686_22_gram2017 : Tree 12 := .split 0 0x0 1 10 (162401289652454) box27686_22_gram2018 box27686_22_gram2031
private theorem box27686_22_gram2017_checked : box27686_22_gram2017.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2016_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2017_run box27686_22_gram2017_left_eq box27686_22_gram2017_right_eq box27686_22_gram2018_checked box27686_22_gram2031_checked

private def box27686_22_gram2032_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram2016_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_22_gram2032_run0 : Option (Grid 12) := box27686_22_gram2032_run0Rows.map Grid.ofRows
private theorem box27686_22_gram2032_run0_eq : (box27686_22_gram2016_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_22_gram2032_run0 := by decide +kernel

private theorem box27686_22_gram2032_run : box27686_22_gram2016_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_22_gram2032_run0 :=
  box27686_22_gram2032_run0_eq

def box27686_22_gram2032 : Tree 12 := .close 1 0x7043
private theorem box27686_22_gram2032_checked : box27686_22_gram2032.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2016_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram2032_run (by decide +kernel)

def box27686_22_gram2016 : Tree 12 := .split 0 0x0 3 7 (160633008587680) box27686_22_gram2017 box27686_22_gram2032
private theorem box27686_22_gram2016_checked : box27686_22_gram2016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram2014_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2016_run box27686_22_gram2016_left_eq box27686_22_gram2016_right_eq box27686_22_gram2017_checked box27686_22_gram2032_checked

def box27686_22_gram2014 : Tree 12 := .split 0 0x0 1 7 (-82443631517906) box27686_22_gram2015 box27686_22_gram2016
theorem box27686_22_gram2014_checked : box27686_22_gram2014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1946_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram2014_run box27686_22_gram2014_left_eq box27686_22_gram2014_right_eq box27686_22_gram2015_checked box27686_22_gram2016_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

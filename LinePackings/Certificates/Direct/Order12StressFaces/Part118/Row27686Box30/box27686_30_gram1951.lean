module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram1951_run : box27686_30_gram1935_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1935_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1935_right

private def box27686_30_gram1951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1935_right 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1951_left : Option (Grid 12) := box27686_30_gram1951_leftRows.map Grid.ofRows
private theorem box27686_30_gram1951_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1935_right 0 0 1 7 (-40828986136859) false = box27686_30_gram1951_left := by decide +kernel

private def box27686_30_gram1951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1935_right 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1951_right : Option (Grid 12) := box27686_30_gram1951_rightRows.map Grid.ofRows
private theorem box27686_30_gram1951_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1935_right 0 0 1 7 (-40828986136859) true = box27686_30_gram1951_right := by decide +kernel

private def box27686_30_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1951_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_30_gram1952_run0 : Option (Grid 12) := box27686_30_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1952_run0_eq : (box27686_30_gram1951_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_30_gram1952_run0 := by decide +kernel

private theorem box27686_30_gram1952_run : box27686_30_gram1951_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_30_gram1952_run0 :=
  box27686_30_gram1952_run0_eq

private def box27686_30_gram1952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1952_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1952_left : Option (Grid 12) := box27686_30_gram1952_leftRows.map Grid.ofRows
private theorem box27686_30_gram1952_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1952_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1952_left := by decide +kernel

private def box27686_30_gram1952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1952_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1952_right : Option (Grid 12) := box27686_30_gram1952_rightRows.map Grid.ofRows
private theorem box27686_30_gram1952_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1952_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1952_right := by decide +kernel

private def box27686_30_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1952_left.bind (run row27686Orientation.signs 17 0x984084a0637221738073765363724031327087a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram1953_run0 : Option (Grid 12) := box27686_30_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1953_run0_eq : (box27686_30_gram1952_left.bind (run row27686Orientation.signs 17 0x984084a0637221738073765363724031327087a38493a073a072a371537143717031)) = box27686_30_gram1953_run0 := by decide +kernel

private theorem box27686_30_gram1953_run : box27686_30_gram1952_left.bind (run row27686Orientation.signs 17 0x984084a0637221738073765363724031327087a38493a073a072a371537143717031) = box27686_30_gram1953_run0 :=
  box27686_30_gram1953_run0_eq

private def box27686_30_gram1953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1953_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1953_left : Option (Grid 12) := box27686_30_gram1953_leftRows.map Grid.ofRows
private theorem box27686_30_gram1953_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1953_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1953_left := by decide +kernel

private def box27686_30_gram1953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1953_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1953_right : Option (Grid 12) := box27686_30_gram1953_rightRows.map Grid.ofRows
private theorem box27686_30_gram1953_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1953_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1953_right := by decide +kernel

private def box27686_30_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1953_left.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b896756175967186717621617598a3957195417621a94061a58193978382738073a653765391436352537187a3a9835273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1954_run0 : Option (Grid 12) := box27686_30_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1954_run0_eq : (box27686_30_gram1953_left.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b896756175967186717621617598a3957195417621a94061a58193978382738073a653765391436352537187a3a9835273a07375a154a1a471a371)) = box27686_30_gram1954_run0 := by decide +kernel

private def box27686_30_gram1954_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1954_run0.bind (run row27686Orientation.signs 6 0x608280726072768160818671))).map Grid.toRows)
private def box27686_30_gram1954_run32 : Option (Grid 12) := box27686_30_gram1954_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1954_run32_eq : (box27686_30_gram1954_run0.bind (run row27686Orientation.signs 6 0x608280726072768160818671)) = box27686_30_gram1954_run32 := by decide +kernel

private theorem box27686_30_gram1954_run : box27686_30_gram1953_left.bind (run row27686Orientation.signs 38 0x608280726072768160818671826186b996b896756175967186717621617598a3957195417621a94061a58193978382738073a653765391436352537187a3a9835273a07375a154a1a471a371) = box27686_30_gram1954_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x608280726072768160818671826186b996b896756175967186717621617598a3957195417621a94061a58193978382738073a653765391436352537187a3a9835273a07375a154a1a471a371 box27686_30_gram1954_run0_eq (box27686_30_gram1954_run32_eq)

def box27686_30_gram1954 : Tree 12 := .close 38 0x608280726072768160818671826186b996b896756175967186717621617598a3957195417621a94061a58193978382738073a653765391436352537187a3a9835273a07375a154a1a471a371
private theorem box27686_30_gram1954_checked : box27686_30_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1953_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1954_run (by decide +kernel)

private def box27686_30_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1953_right.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b89675617598a3862176216175975395417621a940984061a584938193978382738073a653765391436352537187a35273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram1955_run0 : Option (Grid 12) := box27686_30_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1955_run0_eq : (box27686_30_gram1953_right.bind (run row27686Orientation.signs 32 0x608280726072768160818671826186b996b89675617598a3862176216175975395417621a940984061a584938193978382738073a653765391436352537187a35273a07375a154a182a1a471a371)) = box27686_30_gram1955_run0 := by decide +kernel

private def box27686_30_gram1955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1955_run0.bind (run row27686Orientation.signs 7 0x6082807260727681608186718261))).map Grid.toRows)
private def box27686_30_gram1955_run32 : Option (Grid 12) := box27686_30_gram1955_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1955_run32_eq : (box27686_30_gram1955_run0.bind (run row27686Orientation.signs 7 0x6082807260727681608186718261)) = box27686_30_gram1955_run32 := by decide +kernel

private theorem box27686_30_gram1955_run : box27686_30_gram1953_right.bind (run row27686Orientation.signs 39 0x608280726072768160818671826186b996b89675617598a3862176216175975395417621a940984061a584938193978382738073a653765391436352537187a35273a07375a154a182a1a471a371) = box27686_30_gram1955_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x608280726072768160818671826186b996b89675617598a3862176216175975395417621a940984061a584938193978382738073a653765391436352537187a35273a07375a154a182a1a471a371 box27686_30_gram1955_run0_eq (box27686_30_gram1955_run32_eq)

def box27686_30_gram1955 : Tree 12 := .close 39 0x608280726072768160818671826186b996b89675617598a3862176216175975395417621a940984061a584938193978382738073a653765391436352537187a35273a07375a154a182a1a471a371
private theorem box27686_30_gram1955_checked : box27686_30_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1953_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1955_run (by decide +kernel)

def box27686_30_gram1953 : Tree 12 := .split 17 0x984084a0637221738073765363724031327087a38493a073a072a371537143717031 1 10 (114081575582837) box27686_30_gram1954 box27686_30_gram1955
private theorem box27686_30_gram1953_checked : box27686_30_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1952_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1953_run box27686_30_gram1953_left_eq box27686_30_gram1953_right_eq box27686_30_gram1954_checked box27686_30_gram1955_checked

private def box27686_30_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1952_right.bind (run row27686Orientation.signs 20 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a371537143717031))).map Grid.toRows)
private def box27686_30_gram1956_run0 : Option (Grid 12) := box27686_30_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1956_run0_eq : (box27686_30_gram1952_right.bind (run row27686Orientation.signs 20 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a371537143717031)) = box27686_30_gram1956_run0 := by decide +kernel

private theorem box27686_30_gram1956_run : box27686_30_gram1952_right.bind (run row27686Orientation.signs 20 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a371537143717031) = box27686_30_gram1956_run0 :=
  box27686_30_gram1956_run0_eq

private def box27686_30_gram1956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1956_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1956_left : Option (Grid 12) := box27686_30_gram1956_leftRows.map Grid.ofRows
private theorem box27686_30_gram1956_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1956_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1956_left := by decide +kernel

private def box27686_30_gram1956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1956_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1956_right : Option (Grid 12) := box27686_30_gram1956_rightRows.map Grid.ofRows
private theorem box27686_30_gram1956_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1956_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1956_right := by decide +kernel

private def box27686_30_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1956_left.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b89675617586217621617598a3975395417621a94061a5819397838273a653765391436352537187a3527375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram1957_run0 : Option (Grid 12) := box27686_30_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1957_run0_eq : (box27686_30_gram1956_left.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b89675617586217621617598a3975395417621a94061a5819397838273a653765391436352537187a3527375a154a182a1a471a371)) = box27686_30_gram1957_run0 := by decide +kernel

private theorem box27686_30_gram1957_run : box27686_30_gram1956_left.bind (run row27686Orientation.signs 32 0x98b696718671762186b996b89675617586217621617598a3975395417621a94061a5819397838273a653765391436352537187a3527375a154a182a1a471a371) = box27686_30_gram1957_run0 :=
  box27686_30_gram1957_run0_eq

def box27686_30_gram1957 : Tree 12 := .close 32 0x98b696718671762186b996b89675617586217621617598a3975395417621a94061a5819397838273a653765391436352537187a3527375a154a182a1a471a371
private theorem box27686_30_gram1957_checked : box27686_30_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1956_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1957_run (by decide +kernel)

private def box27686_30_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1956_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b89675617598a38621762121a061759753a051954150317621a94061a581939783a27382735073a65376539143635253715273a07375a154a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram1958_run0 : Option (Grid 12) := box27686_30_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1958_run0_eq : (box27686_30_gram1956_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b89675617598a38621762121a061759753a051954150317621a94061a581939783a27382735073a65376539143635253715273a07375a154a182a1a471a371)) = box27686_30_gram1958_run0 := by decide +kernel

private def box27686_30_gram1958_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1958_run0.bind (run row27686Orientation.signs 8 0x98b698a3a382967186718261762186b9))).map Grid.toRows)
private def box27686_30_gram1958_run32 : Option (Grid 12) := box27686_30_gram1958_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1958_run32_eq : (box27686_30_gram1958_run0.bind (run row27686Orientation.signs 8 0x98b698a3a382967186718261762186b9)) = box27686_30_gram1958_run32 := by decide +kernel

private theorem box27686_30_gram1958_run : box27686_30_gram1956_right.bind (run row27686Orientation.signs 40 0x98b698a3a382967186718261762186b996b89675617598a38621762121a061759753a051954150317621a94061a581939783a27382735073a65376539143635253715273a07375a154a182a1a471a371) = box27686_30_gram1958_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b698a3a382967186718261762186b996b89675617598a38621762121a061759753a051954150317621a94061a581939783a27382735073a65376539143635253715273a07375a154a182a1a471a371 box27686_30_gram1958_run0_eq (box27686_30_gram1958_run32_eq)

def box27686_30_gram1958 : Tree 12 := .close 40 0x98b698a3a382967186718261762186b996b89675617598a38621762121a061759753a051954150317621a94061a581939783a27382735073a65376539143635253715273a07375a154a182a1a471a371
private theorem box27686_30_gram1958_checked : box27686_30_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1956_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1958_run (by decide +kernel)

def box27686_30_gram1956 : Tree 12 := .split 20 0x63727653637276536372984084a0217380734031327043a787a38493a073a072a371537143717031 1 10 (114081575582837) box27686_30_gram1957 box27686_30_gram1958
private theorem box27686_30_gram1956_checked : box27686_30_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1952_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1956_run box27686_30_gram1956_left_eq box27686_30_gram1956_right_eq box27686_30_gram1957_checked box27686_30_gram1958_checked

def box27686_30_gram1952 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (86332350202833) box27686_30_gram1953 box27686_30_gram1956
private theorem box27686_30_gram1952_checked : box27686_30_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1951_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1952_run box27686_30_gram1952_left_eq box27686_30_gram1952_right_eq box27686_30_gram1953_checked box27686_30_gram1956_checked

private def box27686_30_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1951_right.bind (run row27686Orientation.signs 3 0x547175a17651))).map Grid.toRows)
private def box27686_30_gram1959_run0 : Option (Grid 12) := box27686_30_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1959_run0_eq : (box27686_30_gram1951_right.bind (run row27686Orientation.signs 3 0x547175a17651)) = box27686_30_gram1959_run0 := by decide +kernel

private theorem box27686_30_gram1959_run : box27686_30_gram1951_right.bind (run row27686Orientation.signs 3 0x547175a17651) = box27686_30_gram1959_run0 :=
  box27686_30_gram1959_run0_eq

private def box27686_30_gram1959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1959_run0 0 0 3 7 (86332350202833) false).map Grid.toRows)
private def box27686_30_gram1959_left : Option (Grid 12) := box27686_30_gram1959_leftRows.map Grid.ofRows
private theorem box27686_30_gram1959_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1959_run0 0 0 3 7 (86332350202833) false = box27686_30_gram1959_left := by decide +kernel

private def box27686_30_gram1959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1959_run0 0 0 3 7 (86332350202833) true).map Grid.toRows)
private def box27686_30_gram1959_right : Option (Grid 12) := box27686_30_gram1959_rightRows.map Grid.ofRows
private theorem box27686_30_gram1959_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1959_run0 0 0 3 7 (86332350202833) true = box27686_30_gram1959_right := by decide +kernel

private def box27686_30_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1959_left.bind (run row27686Orientation.signs 16 0x8173635287a1527381732173637240515031327087a35073a072a37153717031))).map Grid.toRows)
private def box27686_30_gram1960_run0 : Option (Grid 12) := box27686_30_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1960_run0_eq : (box27686_30_gram1959_left.bind (run row27686Orientation.signs 16 0x8173635287a1527381732173637240515031327087a35073a072a37153717031)) = box27686_30_gram1960_run0 := by decide +kernel

private theorem box27686_30_gram1960_run : box27686_30_gram1959_left.bind (run row27686Orientation.signs 16 0x8173635287a1527381732173637240515031327087a35073a072a37153717031) = box27686_30_gram1960_run0 :=
  box27686_30_gram1960_run0_eq

private def box27686_30_gram1960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1960_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1960_left : Option (Grid 12) := box27686_30_gram1960_leftRows.map Grid.ofRows
private theorem box27686_30_gram1960_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1960_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1960_left := by decide +kernel

private def box27686_30_gram1960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1960_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1960_right : Option (Grid 12) := box27686_30_gram1960_rightRows.map Grid.ofRows
private theorem box27686_30_gram1960_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1960_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1960_right := by decide +kernel

private def box27686_30_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1960_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718671762186b996b898b6967561758173867176219840974096b861758073975387a184a1867195417621984061758173914384a153714051762184a084a743a761a587a38173a07380735073a653765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram1961_run0 : Option (Grid 12) := box27686_30_gram1961_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1961_run0_eq : (box27686_30_gram1960_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b6617596718671762186b996b898b6967561758173867176219840974096b861758073975387a184a1867195417621984061758173914384a153714051762184a084a743a761a587a38173a07380735073a653765387a175a154a150a1a471a371)) = box27686_30_gram1961_run0 := by decide +kernel

private def box27686_30_gram1961_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1961_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b6617596718671762186b996b898b6967561758173867176219840974096b86175))).map Grid.toRows)
private def box27686_30_gram1961_run32 : Option (Grid 12) := box27686_30_gram1961_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1961_run32_eq : (box27686_30_gram1961_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b6617596718671762186b996b898b6967561758173867176219840974096b86175)) = box27686_30_gram1961_run32 := by decide +kernel

private theorem box27686_30_gram1961_run : box27686_30_gram1960_left.bind (run row27686Orientation.signs 54 0x70627681608186b996b898b6617596718671762186b996b898b6967561758173867176219840974096b861758073975387a184a1867195417621984061758173914384a153714051762184a084a743a761a587a38173a07380735073a653765387a175a154a150a1a471a371) = box27686_30_gram1961_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x70627681608186b996b898b6617596718671762186b996b898b6967561758173867176219840974096b861758073975387a184a1867195417621984061758173914384a153714051762184a084a743a761a587a38173a07380735073a653765387a175a154a150a1a471a371 box27686_30_gram1961_run0_eq (box27686_30_gram1961_run32_eq)

def box27686_30_gram1961 : Tree 12 := .close 54 0x70627681608186b996b898b6617596718671762186b996b898b6967561758173867176219840974096b861758073975387a184a1867195417621984061758173914384a153714051762184a084a743a761a587a38173a07380735073a653765387a175a154a150a1a471a371
private theorem box27686_30_gram1961_checked : box27686_30_gram1961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1960_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1961_run (by decide +kernel)

private def box27686_30_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1960_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838671762186b996b898b69675617521738671762132a09840974096b86175a2732173975384a18671405195415031762132a09840617581738073914387a184a153714051762184a084a743a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram1962_run0 : Option (Grid 12) := box27686_30_gram1962_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1962_run0_eq : (box27686_30_gram1960_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967597838671762186b996b898b69675617521738671762132a09840974096b86175a2732173975384a18671405195415031762132a09840617581738073914387a184a153714051762184a084a743a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371)) = box27686_30_gram1962_run0 := by decide +kernel

private def box27686_30_gram1962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1962_run0.bind (run row27686Orientation.signs 26 0x86b996b898b6967597838671762186b996b898b69675617521738671762132a09840974096b86175a2732173975384a186714051))).map Grid.toRows)
private def box27686_30_gram1962_run32 : Option (Grid 12) := box27686_30_gram1962_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1962_run32_eq : (box27686_30_gram1962_run0.bind (run row27686Orientation.signs 26 0x86b996b898b6967597838671762186b996b898b69675617521738671762132a09840974096b86175a2732173975384a186714051)) = box27686_30_gram1962_run32 := by decide +kernel

private theorem box27686_30_gram1962_run : box27686_30_gram1960_right.bind (run row27686Orientation.signs 58 0x86b996b898b6967597838671762186b996b898b69675617521738671762132a09840974096b86175a2732173975384a18671405195415031762132a09840617581738073914387a184a153714051762184a084a743a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371) = box27686_30_gram1962_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x86b996b898b6967597838671762186b996b898b69675617521738671762132a09840974096b86175a2732173975384a18671405195415031762132a09840617581738073914387a184a153714051762184a084a743a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371 box27686_30_gram1962_run0_eq (box27686_30_gram1962_run32_eq)

def box27686_30_gram1962 : Tree 12 := .close 58 0x86b996b898b6967597838671762186b996b898b69675617521738671762132a09840974096b86175a2732173975384a18671405195415031762132a09840617581738073914387a184a153714051762184a084a743a761a587a3a2738173a07380735073a653765387a175a154a150a1a471a371
private theorem box27686_30_gram1962_checked : box27686_30_gram1962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1960_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1962_run (by decide +kernel)

def box27686_30_gram1960 : Tree 12 := .split 16 0x8173635287a1527381732173637240515031327087a35073a072a37153717031 1 10 (114081575582837) box27686_30_gram1961 box27686_30_gram1962
private theorem box27686_30_gram1960_checked : box27686_30_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1959_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1960_run box27686_30_gram1960_left_eq box27686_30_gram1960_right_eq box27686_30_gram1961_checked box27686_30_gram1962_checked

private def box27686_30_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1959_right.bind (run row27686Orientation.signs 9 0x21736372327084a787a3a072a37153717031))).map Grid.toRows)
private def box27686_30_gram1963_run0 : Option (Grid 12) := box27686_30_gram1963_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1963_run0_eq : (box27686_30_gram1959_right.bind (run row27686Orientation.signs 9 0x21736372327084a787a3a072a37153717031)) = box27686_30_gram1963_run0 := by decide +kernel

private theorem box27686_30_gram1963_run : box27686_30_gram1959_right.bind (run row27686Orientation.signs 9 0x21736372327084a787a3a072a37153717031) = box27686_30_gram1963_run0 :=
  box27686_30_gram1963_run0_eq

private def box27686_30_gram1963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1963_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1963_left : Option (Grid 12) := box27686_30_gram1963_leftRows.map Grid.ofRows
private theorem box27686_30_gram1963_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1963_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1963_left := by decide +kernel

private def box27686_30_gram1963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1963_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1963_right : Option (Grid 12) := box27686_30_gram1963_rightRows.map Grid.ofRows
private theorem box27686_30_gram1963_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1963_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1963_right := by decide +kernel

private def box27686_30_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1963_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b6617596718671762196b8617586717621984061758073975384a1405195415031762184a061a58173a65376539143635287a15371405143a787a352738173a0738073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram1964_run0 : Option (Grid 12) := box27686_30_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1964_run0_eq : (box27686_30_gram1963_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b6617596718671762196b8617586717621984061758073975384a1405195415031762184a061a58173a65376539143635287a15371405143a787a352738173a0738073507375a154a150a1a471a371)) = box27686_30_gram1964_run0 := by decide +kernel

private def box27686_30_gram1964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1964_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718671762186b996b898b6617596718671762196b861758671))).map Grid.toRows)
private def box27686_30_gram1964_run32 : Option (Grid 12) := box27686_30_gram1964_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1964_run32_eq : (box27686_30_gram1964_run0.bind (run row27686Orientation.signs 16 0x86b996b898b696718671762186b996b898b6617596718671762196b861758671)) = box27686_30_gram1964_run32 := by decide +kernel

private theorem box27686_30_gram1964_run : box27686_30_gram1963_left.bind (run row27686Orientation.signs 48 0x86b996b898b696718671762186b996b898b6617596718671762196b8617586717621984061758073975384a1405195415031762184a061a58173a65376539143635287a15371405143a787a352738173a0738073507375a154a150a1a471a371) = box27686_30_gram1964_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b696718671762186b996b898b6617596718671762196b8617586717621984061758073975384a1405195415031762184a061a58173a65376539143635287a15371405143a787a352738173a0738073507375a154a150a1a471a371 box27686_30_gram1964_run0_eq (box27686_30_gram1964_run32_eq)

def box27686_30_gram1964 : Tree 12 := .close 48 0x86b996b898b696718671762186b996b898b6617596718671762196b8617586717621984061758073975384a1405195415031762184a061a58173a65376539143635287a15371405143a787a352738173a0738073507375a154a150a1a471a371
private theorem box27686_30_gram1964_checked : box27686_30_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1963_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1964_run (by decide +kernel)

private def box27686_30_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1963_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a65376539143635287a15371405143a732a787a352738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_30_gram1965_run0 : Option (Grid 12) := box27686_30_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1965_run0_eq : (box27686_30_gram1963_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a65376539143635287a15371405143a732a787a352738173a0738073507387a175a154a150a1a471a371)) = box27686_30_gram1965_run0 := by decide +kernel

private def box27686_30_gram1965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1965_run0.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a2738173217380739753))).map Grid.toRows)
private def box27686_30_gram1965_run32 : Option (Grid 12) := box27686_30_gram1965_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1965_run32_eq : (box27686_30_gram1965_run0.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a2738173217380739753)) = box27686_30_gram1965_run32 := by decide +kernel

private def box27686_30_gram1965_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1965_run32.bind (run row27686Orientation.signs 1 0x6082))).map Grid.toRows)
private def box27686_30_gram1965_run64 : Option (Grid 12) := box27686_30_gram1965_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1965_run64_eq : (box27686_30_gram1965_run32.bind (run row27686Orientation.signs 1 0x6082)) = box27686_30_gram1965_run64 := by decide +kernel

private theorem box27686_30_gram1965_run : box27686_30_gram1963_right.bind (run row27686Orientation.signs 65 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a65376539143635287a15371405143a732a787a352738173a0738073507387a175a154a150a1a471a371) = box27686_30_gram1965_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a65376539143635287a15371405143a732a787a352738173a0738073507387a175a154a150a1a471a371 box27686_30_gram1965_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a2738173217380739753 box27686_30_gram1965_run32_eq (box27686_30_gram1965_run64_eq))

def box27686_30_gram1965 : Tree 12 := .close 65 0x6082807260727681608186718261762186b996b898b661758273217396718671762132a0984096b861758671762184a09840974021a76175a273817321738073975387a1405195415031762184a032a021a761a5a2738173a65376539143635287a15371405143a732a787a352738173a0738073507387a175a154a150a1a471a371
private theorem box27686_30_gram1965_checked : box27686_30_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1963_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1965_run (by decide +kernel)

def box27686_30_gram1963 : Tree 12 := .split 9 0x21736372327084a787a3a072a37153717031 1 10 (114081575582837) box27686_30_gram1964 box27686_30_gram1965
private theorem box27686_30_gram1963_checked : box27686_30_gram1963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1959_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1963_run box27686_30_gram1963_left_eq box27686_30_gram1963_right_eq box27686_30_gram1964_checked box27686_30_gram1965_checked

def box27686_30_gram1959 : Tree 12 := .split 3 0x547175a17651 3 7 (86332350202833) box27686_30_gram1960 box27686_30_gram1963
private theorem box27686_30_gram1959_checked : box27686_30_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1951_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1959_run box27686_30_gram1959_left_eq box27686_30_gram1959_right_eq box27686_30_gram1960_checked box27686_30_gram1963_checked

def box27686_30_gram1951 : Tree 12 := .split 0 0x0 1 7 (-40828986136859) box27686_30_gram1952 box27686_30_gram1959
theorem box27686_30_gram1951_checked : box27686_30_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1935_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1951_run box27686_30_gram1951_left_eq box27686_30_gram1951_right_eq box27686_30_gram1952_checked box27686_30_gram1959_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

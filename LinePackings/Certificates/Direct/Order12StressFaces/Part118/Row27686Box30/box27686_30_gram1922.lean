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
private theorem box27686_30_gram1922_run : box27686_30_gram1906_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1906_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1906_right

private def box27686_30_gram1922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1906_right 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram1922_left : Option (Grid 12) := box27686_30_gram1922_leftRows.map Grid.ofRows
private theorem box27686_30_gram1922_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1906_right 0 0 1 7 (-40828986136859) false = box27686_30_gram1922_left := by decide +kernel

private def box27686_30_gram1922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1906_right 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram1922_right : Option (Grid 12) := box27686_30_gram1922_rightRows.map Grid.ofRows
private theorem box27686_30_gram1922_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1906_right 0 0 1 7 (-40828986136859) true = box27686_30_gram1922_right := by decide +kernel

private def box27686_30_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1922_left.bind (run row27686Orientation.signs 10 0x765363725471327043a787a175a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram1923_run0 : Option (Grid 12) := box27686_30_gram1923_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1923_run0_eq : (box27686_30_gram1922_left.bind (run row27686Orientation.signs 10 0x765363725471327043a787a175a1a471a3717031)) = box27686_30_gram1923_run0 := by decide +kernel

private theorem box27686_30_gram1923_run : box27686_30_gram1922_left.bind (run row27686Orientation.signs 10 0x765363725471327043a787a175a1a471a3717031) = box27686_30_gram1923_run0 :=
  box27686_30_gram1923_run0_eq

private def box27686_30_gram1923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1923_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1923_left : Option (Grid 12) := box27686_30_gram1923_leftRows.map Grid.ofRows
private theorem box27686_30_gram1923_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1923_run0 0 0 3 7 (74600751203487) false = box27686_30_gram1923_left := by decide +kernel

private def box27686_30_gram1923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1923_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1923_right : Option (Grid 12) := box27686_30_gram1923_rightRows.map Grid.ofRows
private theorem box27686_30_gram1923_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1923_run0 0 0 3 7 (74600751203487) true = box27686_30_gram1923_right := by decide +kernel

private def box27686_30_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1923_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696718261862186b996b898b6617596718621762196b86175862176219840617584a1762184a061a58493819382739753a6537653635287a1954197319840527381732173807391434031327084a743a787a3a0736372a371537143717031))).map Grid.toRows)
private def box27686_30_gram1924_run0 : Option (Grid 12) := box27686_30_gram1924_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1924_run0_eq : (box27686_30_gram1923_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696718261862186b996b898b6617596718621762196b86175862176219840617584a1762184a061a58493819382739753a6537653635287a1954197319840527381732173807391434031327084a743a787a3a0736372a371537143717031)) = box27686_30_gram1924_run0 := by decide +kernel

private def box27686_30_gram1924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1924_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b696718261862186b996b898b6617596718621762196b86175862176219840))).map Grid.toRows)
private def box27686_30_gram1924_run32 : Option (Grid 12) := box27686_30_gram1924_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1924_run32_eq : (box27686_30_gram1924_run0.bind (run row27686Orientation.signs 19 0x862186b996b898b696718261862186b996b898b6617596718621762196b86175862176219840)) = box27686_30_gram1924_run32 := by decide +kernel

private theorem box27686_30_gram1924_run : box27686_30_gram1923_left.bind (run row27686Orientation.signs 51 0x862186b996b898b696718261862186b996b898b6617596718621762196b86175862176219840617584a1762184a061a58493819382739753a6537653635287a1954197319840527381732173807391434031327084a743a787a3a0736372a371537143717031) = box27686_30_gram1924_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x862186b996b898b696718261862186b996b898b6617596718621762196b86175862176219840617584a1762184a061a58493819382739753a6537653635287a1954197319840527381732173807391434031327084a743a787a3a0736372a371537143717031 box27686_30_gram1924_run0_eq (box27686_30_gram1924_run32_eq)

def box27686_30_gram1924 : Tree 12 := .close 51 0x862186b996b898b696718261862186b996b898b6617596718621762196b86175862176219840617584a1762184a061a58493819382739753a6537653635287a1954197319840527381732173807391434031327084a743a787a3a0736372a371537143717031
private theorem box27686_30_gram1924_checked : box27686_30_gram1924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1923_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1924_run (by decide +kernel)

private def box27686_30_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1923_right.bind (run row27686Orientation.signs 20 0x84938193635284a0984052732173807391434031327084a743a787a3a0736372a371537143717031))).map Grid.toRows)
private def box27686_30_gram1925_run0 : Option (Grid 12) := box27686_30_gram1925_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1925_run0_eq : (box27686_30_gram1923_right.bind (run row27686Orientation.signs 20 0x84938193635284a0984052732173807391434031327084a743a787a3a0736372a371537143717031)) = box27686_30_gram1925_run0 := by decide +kernel

private theorem box27686_30_gram1925_run : box27686_30_gram1923_right.bind (run row27686Orientation.signs 20 0x84938193635284a0984052732173807391434031327084a743a787a3a0736372a371537143717031) = box27686_30_gram1925_run0 :=
  box27686_30_gram1925_run0_eq

private def box27686_30_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1925_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1925_left : Option (Grid 12) := box27686_30_gram1925_leftRows.map Grid.ofRows
private theorem box27686_30_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1925_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1925_left := by decide +kernel

private def box27686_30_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1925_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1925_right : Option (Grid 12) := box27686_30_gram1925_rightRows.map Grid.ofRows
private theorem box27686_30_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1925_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1925_right := by decide +kernel

private def box27686_30_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1925_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b8967561758073975396719571954186217621617598a381939783827391437621a940984043a761a587a3a073a653765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1926_run0 : Option (Grid 12) := box27686_30_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1926_run0_eq : (box27686_30_gram1925_left.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b8967561758073975396719571954186217621617598a381939783827391437621a940984043a761a587a3a073a653765387a175a184a154a1a471a371)) = box27686_30_gram1926_run0 := by decide +kernel

private def box27686_30_gram1926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1926_run0.bind (run row27686Orientation.signs 8 0x60828072607276816081867182617621))).map Grid.toRows)
private def box27686_30_gram1926_run32 : Option (Grid 12) := box27686_30_gram1926_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1926_run32_eq : (box27686_30_gram1926_run0.bind (run row27686Orientation.signs 8 0x60828072607276816081867182617621)) = box27686_30_gram1926_run32 := by decide +kernel

private theorem box27686_30_gram1926_run : box27686_30_gram1925_left.bind (run row27686Orientation.signs 40 0x6082807260727681608186718261762186b996b8967561758073975396719571954186217621617598a381939783827391437621a940984043a761a587a3a073a653765387a175a184a154a1a471a371) = box27686_30_gram1926_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x6082807260727681608186718261762186b996b8967561758073975396719571954186217621617598a381939783827391437621a940984043a761a587a3a073a653765387a175a184a154a1a471a371 box27686_30_gram1926_run0_eq (box27686_30_gram1926_run32_eq)

def box27686_30_gram1926 : Tree 12 := .close 40 0x6082807260727681608186718261762186b996b8967561758073975396719571954186217621617598a381939783827391437621a940984043a761a587a3a073a653765387a175a184a154a1a471a371
private theorem box27686_30_gram1926_checked : box27686_30_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1925_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1926_run (by decide +kernel)

private def box27686_30_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1925_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a75273a07387a175a184a1a471a371))).map Grid.toRows)
private def box27686_30_gram1927_run0 : Option (Grid 12) := box27686_30_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1927_run0_eq : (box27686_30_gram1925_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a75273a07387a175a184a1a471a371)) = box27686_30_gram1927_run0 := by decide +kernel

private def box27686_30_gram1927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1927_run0.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_30_gram1927_run32 : Option (Grid 12) := box27686_30_gram1927_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1927_run32_eq : (box27686_30_gram1927_run0.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_30_gram1927_run32 := by decide +kernel

private theorem box27686_30_gram1927_run : box27686_30_gram1925_right.bind (run row27686Orientation.signs 35 0x826186b996b898b6617596718621762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a75273a07387a175a184a1a471a371) = box27686_30_gram1927_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x826186b996b898b6617596718621762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a75273a07387a175a184a1a471a371 box27686_30_gram1927_run0_eq (box27686_30_gram1927_run32_eq)

def box27686_30_gram1927 : Tree 12 := .close 35 0x826186b996b898b6617596718621762196b8617598a3978386217621a94061a5819382739753a653765391436352537195414031984043a75273a07387a175a184a1a471a371
private theorem box27686_30_gram1927_checked : box27686_30_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1925_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1927_run (by decide +kernel)

def box27686_30_gram1925 : Tree 12 := .split 20 0x84938193635284a0984052732173807391434031327084a743a787a3a0736372a371537143717031 1 10 (114081575582837) box27686_30_gram1926 box27686_30_gram1927
private theorem box27686_30_gram1925_checked : box27686_30_gram1925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1923_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1925_run box27686_30_gram1925_left_eq box27686_30_gram1925_right_eq box27686_30_gram1926_checked box27686_30_gram1927_checked

def box27686_30_gram1923 : Tree 12 := .split 10 0x765363725471327043a787a175a1a471a3717031 3 7 (74600751203487) box27686_30_gram1924 box27686_30_gram1925
private theorem box27686_30_gram1923_checked : box27686_30_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1922_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1923_run box27686_30_gram1923_left_eq box27686_30_gram1923_right_eq box27686_30_gram1924_checked box27686_30_gram1925_checked

private def box27686_30_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1922_right.bind (run row27686Orientation.signs 6 0x6372327075a1a47176517031))).map Grid.toRows)
private def box27686_30_gram1928_run0 : Option (Grid 12) := box27686_30_gram1928_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1928_run0_eq : (box27686_30_gram1922_right.bind (run row27686Orientation.signs 6 0x6372327075a1a47176517031)) = box27686_30_gram1928_run0 := by decide +kernel

private theorem box27686_30_gram1928_run : box27686_30_gram1922_right.bind (run row27686Orientation.signs 6 0x6372327075a1a47176517031) = box27686_30_gram1928_run0 :=
  box27686_30_gram1928_run0_eq

private def box27686_30_gram1928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1928_run0 0 0 3 7 (74600751203487) false).map Grid.toRows)
private def box27686_30_gram1928_left : Option (Grid 12) := box27686_30_gram1928_leftRows.map Grid.ofRows
private theorem box27686_30_gram1928_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1928_run0 0 0 3 7 (74600751203487) false = box27686_30_gram1928_left := by decide +kernel

private def box27686_30_gram1928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1928_run0 0 0 3 7 (74600751203487) true).map Grid.toRows)
private def box27686_30_gram1928_right : Option (Grid 12) := box27686_30_gram1928_rightRows.map Grid.ofRows
private theorem box27686_30_gram1928_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1928_run0 0 0 3 7 (74600751203487) true = box27686_30_gram1928_right := by decide +kernel

private def box27686_30_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1928_left.bind (run row27686Orientation.signs 27 0x76216175817387a176216175817387a17621974061a581732173a65376539143635287a1327043a787a35273a072a371537197317031))).map Grid.toRows)
private def box27686_30_gram1929_run0 : Option (Grid 12) := box27686_30_gram1929_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1929_run0_eq : (box27686_30_gram1928_left.bind (run row27686Orientation.signs 27 0x76216175817387a176216175817387a17621974061a581732173a65376539143635287a1327043a787a35273a072a371537197317031)) = box27686_30_gram1929_run0 := by decide +kernel

private theorem box27686_30_gram1929_run : box27686_30_gram1928_left.bind (run row27686Orientation.signs 27 0x76216175817387a176216175817387a17621974061a581732173a65376539143635287a1327043a787a35273a072a371537197317031) = box27686_30_gram1929_run0 :=
  box27686_30_gram1929_run0_eq

private def box27686_30_gram1929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1929_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1929_left : Option (Grid 12) := box27686_30_gram1929_leftRows.map Grid.ofRows
private theorem box27686_30_gram1929_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1929_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1929_left := by decide +kernel

private def box27686_30_gram1929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1929_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1929_right : Option (Grid 12) := box27686_30_gram1929_rightRows.map Grid.ofRows
private theorem box27686_30_gram1929_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1929_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1929_right := by decide +kernel

private def box27686_30_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1929_left.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a1867140519541762198406175817380735073914387a184a1967153714051762184a743a761758173507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1930_run0 : Option (Grid 12) := box27686_30_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1930_run0_eq : (box27686_30_gram1929_left.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a1867140519541762198406175817380735073914387a184a1967153714051762184a743a761758173507387a175a154a1a471a371)) = box27686_30_gram1930_run0 := by decide +kernel

private def box27686_30_gram1930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1930_run0.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8))).map Grid.toRows)
private def box27686_30_gram1930_run32 : Option (Grid 12) := box27686_30_gram1930_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1930_run32_eq : (box27686_30_gram1930_run0.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8)) = box27686_30_gram1930_run32 := by decide +kernel

private def box27686_30_gram1930_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1930_run32.bind (run row27686Orientation.signs 3 0x608280726072))).map Grid.toRows)
private def box27686_30_gram1930_run64 : Option (Grid 12) := box27686_30_gram1930_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1930_run64_eq : (box27686_30_gram1930_run32.bind (run row27686Orientation.signs 3 0x608280726072)) = box27686_30_gram1930_run64 := by decide +kernel

private theorem box27686_30_gram1930_run : box27686_30_gram1929_left.bind (run row27686Orientation.signs 67 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a1867140519541762198406175817380735073914387a184a1967153714051762184a743a761758173507387a175a154a1a471a371) = box27686_30_gram1930_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a1867140519541762198406175817380735073914387a184a1967153714051762184a743a761758173507387a175a154a1a471a371 box27686_30_gram1930_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8 box27686_30_gram1930_run32_eq (box27686_30_gram1930_run64_eq))

def box27686_30_gram1930 : Tree 12 := .close 67 0x608280726072706287a1768160818671826186b996b898b69675978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b8617581738073975387a184a1867140519541762198406175817380735073914387a184a1967153714051762184a743a761758173507387a175a154a1a471a371
private theorem box27686_30_gram1930_checked : box27686_30_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1929_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1930_run (by decide +kernel)

private def box27686_30_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1929_right.bind (run row27686Orientation.signs 32 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1867140519541762132a0984061758573a2738173217380735073914387a184a153714031762132a084a743a7617587a3a2738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram1931_run0 : Option (Grid 12) := box27686_30_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1931_run0_eq : (box27686_30_gram1929_right.bind (run row27686Orientation.signs 32 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1867140519541762132a0984061758573a2738173217380735073914387a184a153714031762132a084a743a7617587a3a2738173a07387a175a154a1a471a371)) = box27686_30_gram1931_run0 := by decide +kernel

private def box27686_30_gram1931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1931_run0.bind (run row27686Orientation.signs 32 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1))).map Grid.toRows)
private def box27686_30_gram1931_run32 : Option (Grid 12) := box27686_30_gram1931_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1931_run32_eq : (box27686_30_gram1931_run0.bind (run row27686Orientation.signs 32 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1)) = box27686_30_gram1931_run32 := by decide +kernel

private def box27686_30_gram1931_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1931_run32.bind (run row27686Orientation.signs 1 0x8653))).map Grid.toRows)
private def box27686_30_gram1931_run64 : Option (Grid 12) := box27686_30_gram1931_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1931_run64_eq : (box27686_30_gram1931_run32.bind (run row27686Orientation.signs 1 0x8653)) = box27686_30_gram1931_run64 := by decide +kernel

private theorem box27686_30_gram1931_run : box27686_30_gram1929_right.bind (run row27686Orientation.signs 65 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1867140519541762132a0984061758573a2738173217380735073914387a184a153714031762132a084a743a7617587a3a2738173a07387a175a154a1a471a371) = box27686_30_gram1931_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1867140519541762132a0984061758573a2738173217380735073914387a184a153714031762132a084a743a7617587a3a2738173a07387a175a154a1a471a371 box27686_30_gram1931_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1 box27686_30_gram1931_run32_eq (box27686_30_gram1931_run64_eq))

def box27686_30_gram1931 : Tree 12 := .close 65 0x86536382637285627681826186b996b898b6967597838273527387a18671984086b996b898b69675617584a186717621984096b86175817321738073975387a184a1867140519541762132a0984061758573a2738173217380735073914387a184a153714031762132a084a743a7617587a3a2738173a07387a175a154a1a471a371
private theorem box27686_30_gram1931_checked : box27686_30_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1929_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1931_run (by decide +kernel)

def box27686_30_gram1929 : Tree 12 := .split 27 0x76216175817387a176216175817387a17621974061a581732173a65376539143635287a1327043a787a35273a072a371537197317031 1 10 (114081575582837) box27686_30_gram1930 box27686_30_gram1931
private theorem box27686_30_gram1929_checked : box27686_30_gram1929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1928_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1929_run box27686_30_gram1929_left_eq box27686_30_gram1929_right_eq box27686_30_gram1930_checked box27686_30_gram1931_checked

private def box27686_30_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1928_right.bind (run row27686Orientation.signs 23 0x617576216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031))).map Grid.toRows)
private def box27686_30_gram1932_run0 : Option (Grid 12) := box27686_30_gram1932_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1932_run0_eq : (box27686_30_gram1928_right.bind (run row27686Orientation.signs 23 0x617576216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031)) = box27686_30_gram1932_run0 := by decide +kernel

private theorem box27686_30_gram1932_run : box27686_30_gram1928_right.bind (run row27686Orientation.signs 23 0x617576216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031) = box27686_30_gram1932_run0 :=
  box27686_30_gram1932_run0_eq

private def box27686_30_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1932_run0 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram1932_left : Option (Grid 12) := box27686_30_gram1932_leftRows.map Grid.ofRows
private theorem box27686_30_gram1932_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1932_run0 0 0 1 10 (114081575582837) false = box27686_30_gram1932_left := by decide +kernel

private def box27686_30_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1932_run0 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram1932_right : Option (Grid 12) := box27686_30_gram1932_rightRows.map Grid.ofRows
private theorem box27686_30_gram1932_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1932_run0 0 0 1 10 (114081575582837) true = box27686_30_gram1932_right := by decide +kernel

private def box27686_30_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1932_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a186716371405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram1933_run0 : Option (Grid 12) := box27686_30_gram1933_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1933_run0_eq : (box27686_30_gram1932_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a186716371405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a3717621)) = box27686_30_gram1933_run0 := by decide +kernel

private def box27686_30_gram1933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1933_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a18671))).map Grid.toRows)
private def box27686_30_gram1933_run32 : Option (Grid 12) := box27686_30_gram1933_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1933_run32_eq : (box27686_30_gram1933_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a18671)) = box27686_30_gram1933_run32 := by decide +kernel

private def box27686_30_gram1933_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1933_run32.bind (run row27686Orientation.signs 1 0x63b9))).map Grid.toRows)
private def box27686_30_gram1933_run64 : Option (Grid 12) := box27686_30_gram1933_run64Rows.map Grid.ofRows
private theorem box27686_30_gram1933_run64_eq : (box27686_30_gram1933_run32.bind (run row27686Orientation.signs 1 0x63b9)) = box27686_30_gram1933_run64 := by decide +kernel

private theorem box27686_30_gram1933_run : box27686_30_gram1932_left.bind (run row27686Orientation.signs 65 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a186716371405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a3717621) = box27686_30_gram1933_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a186716371405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a3717621 box27686_30_gram1933_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a18671 box27686_30_gram1933_run32_eq (box27686_30_gram1933_run64_eq))

def box27686_30_gram1933 : Tree 12 := .close 65 0x63b996b8b39898b69675978387a176818671984086b996b898b69576967597838173807387a184a18671984096b898b696756175978381738073975387a184a186716371405195417621984096b86175817380735073914387a184a18671537140517621984084a743a7617587a381738073507387a175a154a150a1a471a3717621
private theorem box27686_30_gram1933_checked : box27686_30_gram1933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1932_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1933_run (by decide +kernel)

private def box27686_30_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1932_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b6967561759783827386717621984086b996b898b6967561752173975384a18671405195415031762132a0984096b86175a2738173217380735073914387a184a1867153714051762132a0984084a743a7617587a3a2738173a0738073507387a175a154a150a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram1934_run0 : Option (Grid 12) := box27686_30_gram1934_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1934_run0_eq : (box27686_30_gram1932_right.bind (run row27686Orientation.signs 32 0x108380728162826186b996b898b6967561759783827386717621984086b996b898b6967561752173975384a18671405195415031762132a0984096b86175a2738173217380735073914387a184a1867153714051762132a0984084a743a7617587a3a2738173a0738073507387a175a154a150a1a471a3717621)) = box27686_30_gram1934_run0 := by decide +kernel

private def box27686_30_gram1934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1934_run0.bind (run row27686Orientation.signs 29 0x108380728162826186b996b898b6967561759783827386717621984086b996b898b6967561752173975384a18671405195415031762132a09840))).map Grid.toRows)
private def box27686_30_gram1934_run32 : Option (Grid 12) := box27686_30_gram1934_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1934_run32_eq : (box27686_30_gram1934_run0.bind (run row27686Orientation.signs 29 0x108380728162826186b996b898b6967561759783827386717621984086b996b898b6967561752173975384a18671405195415031762132a09840)) = box27686_30_gram1934_run32 := by decide +kernel

private theorem box27686_30_gram1934_run : box27686_30_gram1932_right.bind (run row27686Orientation.signs 61 0x108380728162826186b996b898b6967561759783827386717621984086b996b898b6967561752173975384a18671405195415031762132a0984096b86175a2738173217380735073914387a184a1867153714051762132a0984084a743a7617587a3a2738173a0738073507387a175a154a150a1a471a3717621) = box27686_30_gram1934_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x108380728162826186b996b898b6967561759783827386717621984086b996b898b6967561752173975384a18671405195415031762132a0984096b86175a2738173217380735073914387a184a1867153714051762132a0984084a743a7617587a3a2738173a0738073507387a175a154a150a1a471a3717621 box27686_30_gram1934_run0_eq (box27686_30_gram1934_run32_eq)

def box27686_30_gram1934 : Tree 12 := .close 61 0x108380728162826186b996b898b6967561759783827386717621984086b996b898b6967561752173975384a18671405195415031762132a0984096b86175a2738173217380735073914387a184a1867153714051762132a0984084a743a7617587a3a2738173a0738073507387a175a154a150a1a471a3717621
private theorem box27686_30_gram1934_checked : box27686_30_gram1934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1932_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1934_run (by decide +kernel)

def box27686_30_gram1932 : Tree 12 := .split 23 0x617576216175762161757621817387a161a581732173a653765363524031327043a787a35273a072a37153717031 1 10 (114081575582837) box27686_30_gram1933 box27686_30_gram1934
private theorem box27686_30_gram1932_checked : box27686_30_gram1932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1928_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1932_run box27686_30_gram1932_left_eq box27686_30_gram1932_right_eq box27686_30_gram1933_checked box27686_30_gram1934_checked

def box27686_30_gram1928 : Tree 12 := .split 6 0x6372327075a1a47176517031 3 7 (74600751203487) box27686_30_gram1929 box27686_30_gram1932
private theorem box27686_30_gram1928_checked : box27686_30_gram1928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1922_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1928_run box27686_30_gram1928_left_eq box27686_30_gram1928_right_eq box27686_30_gram1929_checked box27686_30_gram1932_checked

def box27686_30_gram1922 : Tree 12 := .split 0 0x0 1 7 (-40828986136859) box27686_30_gram1923 box27686_30_gram1928
theorem box27686_30_gram1922_checked : box27686_30_gram1922.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1906_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1922_run box27686_30_gram1922_left_eq box27686_30_gram1922_right_eq box27686_30_gram1923_checked box27686_30_gram1928_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

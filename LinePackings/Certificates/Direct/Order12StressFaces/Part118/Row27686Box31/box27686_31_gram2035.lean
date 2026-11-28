module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram2035_run : box27686_31_gram2034_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2034_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2034_left

private def box27686_31_gram2035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2034_left 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2035_left : Option (Grid 12) := box27686_31_gram2035_leftRows.map Grid.ofRows
private theorem box27686_31_gram2035_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2034_left 0 0 1 7 (-41300402572187) false = box27686_31_gram2035_left := by decide +kernel

private def box27686_31_gram2035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2034_left 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2035_right : Option (Grid 12) := box27686_31_gram2035_rightRows.map Grid.ofRows
private theorem box27686_31_gram2035_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2034_left 0 0 1 7 (-41300402572187) true = box27686_31_gram2035_right := by decide +kernel

private def box27686_31_gram2036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2035_left.bind (run row27686Orientation.signs 26 0x98407653637284a0807387a181939840849384a0984040318073914354714371327084a743a787a3a073a07275a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram2036_run0 : Option (Grid 12) := box27686_31_gram2036_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2036_run0_eq : (box27686_31_gram2035_left.bind (run row27686Orientation.signs 26 0x98407653637284a0807387a181939840849384a0984040318073914354714371327084a743a787a3a073a07275a1a471a3717031)) = box27686_31_gram2036_run0 := by decide +kernel

private theorem box27686_31_gram2036_run : box27686_31_gram2035_left.bind (run row27686Orientation.signs 26 0x98407653637284a0807387a181939840849384a0984040318073914354714371327084a743a787a3a073a07275a1a471a3717031) = box27686_31_gram2036_run0 :=
  box27686_31_gram2036_run0_eq

private def box27686_31_gram2036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2036_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram2036_left : Option (Grid 12) := box27686_31_gram2036_leftRows.map Grid.ofRows
private theorem box27686_31_gram2036_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2036_run0 0 0 3 7 (74960377582070) false = box27686_31_gram2036_left := by decide +kernel

private def box27686_31_gram2036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2036_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram2036_right : Option (Grid 12) := box27686_31_gram2036_rightRows.map Grid.ofRows
private theorem box27686_31_gram2036_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2036_run0 0 0 3 7 (74960377582070) true = box27686_31_gram2036_right := by decide +kernel

private def box27686_31_gram2037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2036_left.bind (run row27686Orientation.signs 32 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175762161a5a65376536352a940984097838273527321738073975387a184a19541534140313270984084a787a384938193a983a07391436372a371537143717031))).map Grid.toRows)
private def box27686_31_gram2037_run0 : Option (Grid 12) := box27686_31_gram2037_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2037_run0_eq : (box27686_31_gram2036_left.bind (run row27686Orientation.signs 32 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175762161a5a65376536352a940984097838273527321738073975387a184a19541534140313270984084a787a384938193a983a07391436372a371537143717031)) = box27686_31_gram2037_run0 := by decide +kernel

private def box27686_31_gram2037_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2037_run0.bind (run row27686Orientation.signs 32 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175))).map Grid.toRows)
private def box27686_31_gram2037_run32 : Option (Grid 12) := box27686_31_gram2037_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2037_run32_eq : (box27686_31_gram2037_run0.bind (run row27686Orientation.signs 32 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175)) = box27686_31_gram2037_run32 := by decide +kernel

private def box27686_31_gram2037_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2037_run32.bind (run row27686Orientation.signs 4 0x86b996b861759671))).map Grid.toRows)
private def box27686_31_gram2037_run64 : Option (Grid 12) := box27686_31_gram2037_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2037_run64_eq : (box27686_31_gram2037_run32.bind (run row27686Orientation.signs 4 0x86b996b861759671)) = box27686_31_gram2037_run64 := by decide +kernel

private theorem box27686_31_gram2037_run : box27686_31_gram2036_left.bind (run row27686Orientation.signs 68 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175762161a5a65376536352a940984097838273527321738073975387a184a19541534140313270984084a787a384938193a983a07391436372a371537143717031) = box27686_31_gram2037_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175762161a5a65376536352a940984097838273527321738073975387a184a19541534140313270984084a787a384938193a983a07391436372a371537143717031 box27686_31_gram2037_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175 box27686_31_gram2037_run32_eq (box27686_31_gram2037_run64_eq))

private def box27686_31_gram2037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2037_run64 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2037_left : Option (Grid 12) := box27686_31_gram2037_leftRows.map Grid.ofRows
private theorem box27686_31_gram2037_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2037_run64 0 0 1 10 (103255660246078) false = box27686_31_gram2037_left := by decide +kernel

private def box27686_31_gram2037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2037_run64 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2037_right : Option (Grid 12) := box27686_31_gram2037_rightRows.map Grid.ofRows
private theorem box27686_31_gram2037_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2037_run64 0 0 1 10 (103255660246078) true = box27686_31_gram2037_right := by decide +kernel

private def box27686_31_gram2038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2037_left.bind (run row27686Orientation.signs 31 0x409898b6807387a184a19671403186217621984086b996b843a798b6617598a384939783827381738073975387a175a184a19671a471a371826186217621))).map Grid.toRows)
private def box27686_31_gram2038_run0 : Option (Grid 12) := box27686_31_gram2038_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2038_run0_eq : (box27686_31_gram2037_left.bind (run row27686Orientation.signs 31 0x409898b6807387a184a19671403186217621984086b996b843a798b6617598a384939783827381738073975387a175a184a19671a471a371826186217621)) = box27686_31_gram2038_run0 := by decide +kernel

private theorem box27686_31_gram2038_run : box27686_31_gram2037_left.bind (run row27686Orientation.signs 31 0x409898b6807387a184a19671403186217621984086b996b843a798b6617598a384939783827381738073975387a175a184a19671a471a371826186217621) = box27686_31_gram2038_run0 :=
  box27686_31_gram2038_run0_eq

def box27686_31_gram2038 : Tree 12 := .close 31 0x409898b6807387a184a19671403186217621984086b996b843a798b6617598a384939783827381738073975387a175a184a19671a471a371826186217621
private theorem box27686_31_gram2038_checked : box27686_31_gram2038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2037_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2038_run (by decide +kernel)

private def box27686_31_gram2039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2037_right.bind (run row27686Orientation.signs 27 0x409898b698a3807387a184a19671403186217621a94086b996b843a798b6617598a3978382738173a073975387a175a19671a471a371))).map Grid.toRows)
private def box27686_31_gram2039_run0 : Option (Grid 12) := box27686_31_gram2039_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2039_run0_eq : (box27686_31_gram2037_right.bind (run row27686Orientation.signs 27 0x409898b698a3807387a184a19671403186217621a94086b996b843a798b6617598a3978382738173a073975387a175a19671a471a371)) = box27686_31_gram2039_run0 := by decide +kernel

private theorem box27686_31_gram2039_run : box27686_31_gram2037_right.bind (run row27686Orientation.signs 27 0x409898b698a3807387a184a19671403186217621a94086b996b843a798b6617598a3978382738173a073975387a175a19671a471a371) = box27686_31_gram2039_run0 :=
  box27686_31_gram2039_run0_eq

def box27686_31_gram2039 : Tree 12 := .close 27 0x409898b698a3807387a184a19671403186217621a94086b996b843a798b6617598a3978382738173a073975387a175a19671a471a371
private theorem box27686_31_gram2039_checked : box27686_31_gram2039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2037_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2039_run (by decide +kernel)

def box27686_31_gram2037 : Tree 12 := .split 68 0x86b996b861759671762186b996b8617596718621762186b996b8617596718621762186b996b8617596718621762186b996b861759671862176216175762161757621617576216175762161a5a65376536352a940984097838273527321738073975387a184a19541534140313270984084a787a384938193a983a07391436372a371537143717031 1 10 (103255660246078) box27686_31_gram2038 box27686_31_gram2039
private theorem box27686_31_gram2037_checked : box27686_31_gram2037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2036_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2037_run box27686_31_gram2037_left_eq box27686_31_gram2037_right_eq box27686_31_gram2038_checked box27686_31_gram2039_checked

private def box27686_31_gram2040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2036_right.bind (run row27686Orientation.signs 18 0x2173984384a1534198a084a03270a94084938193a983a07380736372a371537143717031))).map Grid.toRows)
private def box27686_31_gram2040_run0 : Option (Grid 12) := box27686_31_gram2040_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2040_run0_eq : (box27686_31_gram2036_right.bind (run row27686Orientation.signs 18 0x2173984384a1534198a084a03270a94084938193a983a07380736372a371537143717031)) = box27686_31_gram2040_run0 := by decide +kernel

private theorem box27686_31_gram2040_run : box27686_31_gram2036_right.bind (run row27686Orientation.signs 18 0x2173984384a1534198a084a03270a94084938193a983a07380736372a371537143717031) = box27686_31_gram2040_run0 :=
  box27686_31_gram2040_run0_eq

private def box27686_31_gram2040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2040_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2040_left : Option (Grid 12) := box27686_31_gram2040_leftRows.map Grid.ofRows
private theorem box27686_31_gram2040_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2040_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2040_left := by decide +kernel

private def box27686_31_gram2040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2040_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2040_right : Option (Grid 12) := box27686_31_gram2040_rightRows.map Grid.ofRows
private theorem box27686_31_gram2040_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2040_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2040_right := by decide +kernel

private def box27686_31_gram2041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2040_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696718671762186b996b86175967186217621617598a397838273975387a195417621a94061a58173a6539143635287a153715341403143a752738173765387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2041_run0 : Option (Grid 12) := box27686_31_gram2041_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2041_run0_eq : (box27686_31_gram2040_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696718671762186b996b86175967186217621617598a397838273975387a195417621a94061a58173a6539143635287a153715341403143a752738173765387a175a154a1a471a371)) = box27686_31_gram2041_run0 := by decide +kernel

private def box27686_31_gram2041_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2041_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b696718671762186b9))).map Grid.toRows)
private def box27686_31_gram2041_run32 : Option (Grid 12) := box27686_31_gram2041_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2041_run32_eq : (box27686_31_gram2041_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b696718671762186b9)) = box27686_31_gram2041_run32 := by decide +kernel

private theorem box27686_31_gram2041_run : box27686_31_gram2040_left.bind (run row27686Orientation.signs 40 0x826186b996b898b696718671762186b996b86175967186217621617598a397838273975387a195417621a94061a58173a6539143635287a153715341403143a752738173765387a175a154a1a471a371) = box27686_31_gram2041_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b898b696718671762186b996b86175967186217621617598a397838273975387a195417621a94061a58173a6539143635287a153715341403143a752738173765387a175a154a1a471a371 box27686_31_gram2041_run0_eq (box27686_31_gram2041_run32_eq)

def box27686_31_gram2041 : Tree 12 := .close 40 0x826186b996b898b696718671762186b996b86175967186217621617598a397838273975387a195417621a94061a58173a6539143635287a153715341403143a752738173765387a175a154a1a471a371
private theorem box27686_31_gram2041_checked : box27686_31_gram2041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2040_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2041_run (by decide +kernel)

private def box27686_31_gram2042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2040_right.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b896756175967186217621617598a382738073975395417621a94061a581939783a6537653914363525371403143a787a35273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram2042_run0 : Option (Grid 12) := box27686_31_gram2042_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2042_run0_eq : (box27686_31_gram2040_right.bind (run row27686Orientation.signs 32 0x90a898b696718671762186b996b896756175967186217621617598a382738073975395417621a94061a581939783a6537653914363525371403143a787a35273a07375a154a1a471a371)) = box27686_31_gram2042_run0 := by decide +kernel

private def box27686_31_gram2042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2042_run0.bind (run row27686Orientation.signs 5 0x90a898b6967186717621))).map Grid.toRows)
private def box27686_31_gram2042_run32 : Option (Grid 12) := box27686_31_gram2042_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2042_run32_eq : (box27686_31_gram2042_run0.bind (run row27686Orientation.signs 5 0x90a898b6967186717621)) = box27686_31_gram2042_run32 := by decide +kernel

private theorem box27686_31_gram2042_run : box27686_31_gram2040_right.bind (run row27686Orientation.signs 37 0x90a898b696718671762186b996b896756175967186217621617598a382738073975395417621a94061a581939783a6537653914363525371403143a787a35273a07375a154a1a471a371) = box27686_31_gram2042_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x90a898b696718671762186b996b896756175967186217621617598a382738073975395417621a94061a581939783a6537653914363525371403143a787a35273a07375a154a1a471a371 box27686_31_gram2042_run0_eq (box27686_31_gram2042_run32_eq)

def box27686_31_gram2042 : Tree 12 := .close 37 0x90a898b696718671762186b996b896756175967186217621617598a382738073975395417621a94061a581939783a6537653914363525371403143a787a35273a07375a154a1a471a371
private theorem box27686_31_gram2042_checked : box27686_31_gram2042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2040_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2042_run (by decide +kernel)

def box27686_31_gram2040 : Tree 12 := .split 18 0x2173984384a1534198a084a03270a94084938193a983a07380736372a371537143717031 1 10 (103255660246078) box27686_31_gram2041 box27686_31_gram2042
private theorem box27686_31_gram2040_checked : box27686_31_gram2040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2036_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2040_run box27686_31_gram2040_left_eq box27686_31_gram2040_right_eq box27686_31_gram2041_checked box27686_31_gram2042_checked

def box27686_31_gram2036 : Tree 12 := .split 26 0x98407653637284a0807387a181939840849384a0984040318073914354714371327084a743a787a3a073a07275a1a471a3717031 3 7 (74960377582070) box27686_31_gram2037 box27686_31_gram2040
private theorem box27686_31_gram2036_checked : box27686_31_gram2036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2035_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2036_run box27686_31_gram2036_left_eq box27686_31_gram2036_right_eq box27686_31_gram2037_checked box27686_31_gram2040_checked

private def box27686_31_gram2043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2035_right.bind (run row27686Orientation.signs 8 0x6372327087a375a1a471a37176517031))).map Grid.toRows)
private def box27686_31_gram2043_run0 : Option (Grid 12) := box27686_31_gram2043_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2043_run0_eq : (box27686_31_gram2035_right.bind (run row27686Orientation.signs 8 0x6372327087a375a1a471a37176517031)) = box27686_31_gram2043_run0 := by decide +kernel

private theorem box27686_31_gram2043_run : box27686_31_gram2035_right.bind (run row27686Orientation.signs 8 0x6372327087a375a1a471a37176517031) = box27686_31_gram2043_run0 :=
  box27686_31_gram2043_run0_eq

private def box27686_31_gram2043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2043_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram2043_left : Option (Grid 12) := box27686_31_gram2043_leftRows.map Grid.ofRows
private theorem box27686_31_gram2043_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2043_run0 0 0 3 7 (74960377582070) false = box27686_31_gram2043_left := by decide +kernel

private def box27686_31_gram2043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2043_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram2043_right : Option (Grid 12) := box27686_31_gram2043_rightRows.map Grid.ofRows
private theorem box27686_31_gram2043_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2043_run0 0 0 3 7 (74960377582070) true = box27686_31_gram2043_right := by decide +kernel

private def box27686_31_gram2044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2043_left.bind (run row27686Orientation.signs 18 0x84a76175817387a17621817387a161a581732173a6537653635287a13270527353717031))).map Grid.toRows)
private def box27686_31_gram2044_run0 : Option (Grid 12) := box27686_31_gram2044_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2044_run0_eq : (box27686_31_gram2043_left.bind (run row27686Orientation.signs 18 0x84a76175817387a17621817387a161a581732173a6537653635287a13270527353717031)) = box27686_31_gram2044_run0 := by decide +kernel

private theorem box27686_31_gram2044_run : box27686_31_gram2043_left.bind (run row27686Orientation.signs 18 0x84a76175817387a17621817387a161a581732173a6537653635287a13270527353717031) = box27686_31_gram2044_run0 :=
  box27686_31_gram2044_run0_eq

private def box27686_31_gram2044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2044_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2044_left : Option (Grid 12) := box27686_31_gram2044_leftRows.map Grid.ofRows
private theorem box27686_31_gram2044_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2044_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2044_left := by decide +kernel

private def box27686_31_gram2044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2044_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2044_right : Option (Grid 12) := box27686_31_gram2044_rightRows.map Grid.ofRows
private theorem box27686_31_gram2044_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2044_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2044_right := by decide +kernel

private def box27686_31_gram2045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2044_left.bind (run row27686Orientation.signs 32 0x61757621984096b8617597838173807387a184a1867140519541762198406175817380735073914387a184a153714051762143a761758173507387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2045_run0 : Option (Grid 12) := box27686_31_gram2045_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2045_run0_eq : (box27686_31_gram2044_left.bind (run row27686Orientation.signs 32 0x61757621984096b8617597838173807387a184a1867140519541762198406175817380735073914387a184a153714051762143a761758173507387a175a154a1a471a3717621)) = box27686_31_gram2045_run0 := by decide +kernel

private def box27686_31_gram2045_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2045_run0.bind (run row27686Orientation.signs 3 0x617576219840))).map Grid.toRows)
private def box27686_31_gram2045_run32 : Option (Grid 12) := box27686_31_gram2045_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2045_run32_eq : (box27686_31_gram2045_run0.bind (run row27686Orientation.signs 3 0x617576219840)) = box27686_31_gram2045_run32 := by decide +kernel

private theorem box27686_31_gram2045_run : box27686_31_gram2044_left.bind (run row27686Orientation.signs 35 0x61757621984096b8617597838173807387a184a1867140519541762198406175817380735073914387a184a153714051762143a761758173507387a175a154a1a471a3717621) = box27686_31_gram2045_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61757621984096b8617597838173807387a184a1867140519541762198406175817380735073914387a184a153714051762143a761758173507387a175a154a1a471a3717621 box27686_31_gram2045_run0_eq (box27686_31_gram2045_run32_eq)

private def box27686_31_gram2045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2045_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2045_left : Option (Grid 12) := box27686_31_gram2045_leftRows.map Grid.ofRows
private theorem box27686_31_gram2045_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2045_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2045_left := by decide +kernel

private def box27686_31_gram2045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2045_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2045_right : Option (Grid 12) := box27686_31_gram2045_rightRows.map Grid.ofRows
private theorem box27686_31_gram2045_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2045_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2045_right := by decide +kernel

private def box27686_31_gram2046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2045_left.bind (run row27686Orientation.signs 17 0x98b6967597539843954386718471547153714371762143a7617587a175a184a1a471))).map Grid.toRows)
private def box27686_31_gram2046_run0 : Option (Grid 12) := box27686_31_gram2046_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2046_run0_eq : (box27686_31_gram2045_left.bind (run row27686Orientation.signs 17 0x98b6967597539843954386718471547153714371762143a7617587a175a184a1a471)) = box27686_31_gram2046_run0 := by decide +kernel

private theorem box27686_31_gram2046_run : box27686_31_gram2045_left.bind (run row27686Orientation.signs 17 0x98b6967597539843954386718471547153714371762143a7617587a175a184a1a471) = box27686_31_gram2046_run0 :=
  box27686_31_gram2046_run0_eq

def box27686_31_gram2046 : Tree 12 := .close 17 0x98b6967597539843954386718471547153714371762143a7617587a175a184a1a471
private theorem box27686_31_gram2046_checked : box27686_31_gram2046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2045_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2046_run (by decide +kernel)

private def box27686_31_gram2047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2045_right.bind (run row27686Orientation.signs 26 0x528685738273527387a185a1867153717621327086b996b898b696756175957481732173975387a175a186715471537170317621))).map Grid.toRows)
private def box27686_31_gram2047_run0 : Option (Grid 12) := box27686_31_gram2047_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2047_run0_eq : (box27686_31_gram2045_right.bind (run row27686Orientation.signs 26 0x528685738273527387a185a1867153717621327086b996b898b696756175957481732173975387a175a186715471537170317621)) = box27686_31_gram2047_run0 := by decide +kernel

private theorem box27686_31_gram2047_run : box27686_31_gram2045_right.bind (run row27686Orientation.signs 26 0x528685738273527387a185a1867153717621327086b996b898b696756175957481732173975387a175a186715471537170317621) = box27686_31_gram2047_run0 :=
  box27686_31_gram2047_run0_eq

def box27686_31_gram2047 : Tree 12 := .close 26 0x528685738273527387a185a1867153717621327086b996b898b696756175957481732173975387a175a186715471537170317621
private theorem box27686_31_gram2047_checked : box27686_31_gram2047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2045_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2047_run (by decide +kernel)

def box27686_31_gram2045 : Tree 12 := .split 35 0x61757621984096b8617597838173807387a184a1867140519541762198406175817380735073914387a184a153714051762143a761758173507387a175a154a1a471a3717621 1 7 (-35863253350089) box27686_31_gram2046 box27686_31_gram2047
private theorem box27686_31_gram2045_checked : box27686_31_gram2045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2044_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2045_run box27686_31_gram2045_left_eq box27686_31_gram2045_right_eq box27686_31_gram2046_checked box27686_31_gram2047_checked

private def box27686_31_gram2048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2044_right.bind (run row27686Orientation.signs 32 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b58687a185a1b7818671405195417621b1756175b7949783857381735073914387a1b78153717621984043a7b17561758173807387a175a184a154a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2048_run0 : Option (Grid 12) := box27686_31_gram2048_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2048_run0_eq : (box27686_31_gram2044_right.bind (run row27686Orientation.signs 32 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b58687a185a1b7818671405195417621b1756175b7949783857381735073914387a1b78153717621984043a7b17561758173807387a175a184a154a1a471a3717621)) = box27686_31_gram2048_run0 := by decide +kernel

private def box27686_31_gram2048_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2048_run0.bind (run row27686Orientation.signs 32 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b586))).map Grid.toRows)
private def box27686_31_gram2048_run32 : Option (Grid 12) := box27686_31_gram2048_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2048_run32_eq : (box27686_31_gram2048_run0.bind (run row27686Orientation.signs 32 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b586)) = box27686_31_gram2048_run32 := by decide +kernel

private def box27686_31_gram2048_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2048_run32.bind (run row27686Orientation.signs 9 0x96b8b586b176b193b781b38186719840b176))).map Grid.toRows)
private def box27686_31_gram2048_run64 : Option (Grid 12) := box27686_31_gram2048_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2048_run64_eq : (box27686_31_gram2048_run32.bind (run row27686Orientation.signs 9 0x96b8b586b176b193b781b38186719840b176)) = box27686_31_gram2048_run64 := by decide +kernel

private theorem box27686_31_gram2048_run : box27686_31_gram2044_right.bind (run row27686Orientation.signs 73 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b58687a185a1b7818671405195417621b1756175b7949783857381735073914387a1b78153717621984043a7b17561758173807387a175a184a154a1a471a3717621) = box27686_31_gram2048_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b58687a185a1b7818671405195417621b1756175b7949783857381735073914387a1b78153717621984043a7b17561758173807387a175a184a154a1a471a3717621 box27686_31_gram2048_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b586 box27686_31_gram2048_run32_eq (box27686_31_gram2048_run64_eq))

private def box27686_31_gram2048_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2048_run64 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2048_left : Option (Grid 12) := box27686_31_gram2048_leftRows.map Grid.ofRows
private theorem box27686_31_gram2048_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2048_run64 0 0 1 7 (-35863253350089) false = box27686_31_gram2048_left := by decide +kernel

private def box27686_31_gram2048_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2048_run64 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2048_right : Option (Grid 12) := box27686_31_gram2048_rightRows.map Grid.ofRows
private theorem box27686_31_gram2048_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2048_run64 0 0 1 7 (-35863253350089) true = box27686_31_gram2048_right := by decide +kernel

private def box27686_31_gram2049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2048_left.bind (run row27686Orientation.signs 29 0x21b8b19898b6b17696756175b265b59397838273527381732173975398439543914387a175a184a154a1b781b3818671a4715471537143717621))).map Grid.toRows)
private def box27686_31_gram2049_run0 : Option (Grid 12) := box27686_31_gram2049_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2049_run0_eq : (box27686_31_gram2048_left.bind (run row27686Orientation.signs 29 0x21b8b19898b6b17696756175b265b59397838273527381732173975398439543914387a175a184a154a1b781b3818671a4715471537143717621)) = box27686_31_gram2049_run0 := by decide +kernel

private theorem box27686_31_gram2049_run : box27686_31_gram2048_left.bind (run row27686Orientation.signs 29 0x21b8b19898b6b17696756175b265b59397838273527381732173975398439543914387a175a184a154a1b781b3818671a4715471537143717621) = box27686_31_gram2049_run0 :=
  box27686_31_gram2049_run0_eq

def box27686_31_gram2049 : Tree 12 := .close 29 0x21b8b19898b6b17696756175b265b59397838273527381732173975398439543914387a175a184a154a1b781b3818671a4715471537143717621
private theorem box27686_31_gram2049_checked : box27686_31_gram2049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2048_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2049_run (by decide +kernel)

private def box27686_31_gram2050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2048_right.bind (run row27686Orientation.signs 22 0x873287a18261327086b996b898b69675617595749783827381732173975387a175a186715471537170317621))).map Grid.toRows)
private def box27686_31_gram2050_run0 : Option (Grid 12) := box27686_31_gram2050_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2050_run0_eq : (box27686_31_gram2048_right.bind (run row27686Orientation.signs 22 0x873287a18261327086b996b898b69675617595749783827381732173975387a175a186715471537170317621)) = box27686_31_gram2050_run0 := by decide +kernel

private theorem box27686_31_gram2050_run : box27686_31_gram2048_right.bind (run row27686Orientation.signs 22 0x873287a18261327086b996b898b69675617595749783827381732173975387a175a186715471537170317621) = box27686_31_gram2050_run0 :=
  box27686_31_gram2050_run0_eq

def box27686_31_gram2050 : Tree 12 := .close 22 0x873287a18261327086b996b898b69675617595749783827381732173975387a175a186715471537170317621
private theorem box27686_31_gram2050_checked : box27686_31_gram2050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2048_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2050_run (by decide +kernel)

def box27686_31_gram2048 : Tree 12 := .split 73 0x96b8b586b176b193b781b38186719840b176b1938173807387a185a184a1b781b381b1766175b193817387a1b781b3817621b1766175b193817387a1b781b3817621b176b785b1756175b16585738173b58687a185a1b7818671405195417621b1756175b7949783857381735073914387a1b78153717621984043a7b17561758173807387a175a184a154a1a471a3717621 1 7 (-35863253350089) box27686_31_gram2049 box27686_31_gram2050
private theorem box27686_31_gram2048_checked : box27686_31_gram2048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2044_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2048_run box27686_31_gram2048_left_eq box27686_31_gram2048_right_eq box27686_31_gram2049_checked box27686_31_gram2050_checked

def box27686_31_gram2044 : Tree 12 := .split 18 0x84a76175817387a17621817387a161a581732173a6537653635287a13270527353717031 1 10 (103255660246078) box27686_31_gram2045 box27686_31_gram2048
private theorem box27686_31_gram2044_checked : box27686_31_gram2044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2043_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2044_run box27686_31_gram2044_left_eq box27686_31_gram2044_right_eq box27686_31_gram2045_checked box27686_31_gram2048_checked

private def box27686_31_gram2051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2043_right.bind (run row27686Orientation.signs 28 0x6175817387a176216175817387a176216175817387a17621817387a161a581732173a6537653635287a15031327052738173a37153717031))).map Grid.toRows)
private def box27686_31_gram2051_run0 : Option (Grid 12) := box27686_31_gram2051_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2051_run0_eq : (box27686_31_gram2043_right.bind (run row27686Orientation.signs 28 0x6175817387a176216175817387a176216175817387a17621817387a161a581732173a6537653635287a15031327052738173a37153717031)) = box27686_31_gram2051_run0 := by decide +kernel

private theorem box27686_31_gram2051_run : box27686_31_gram2043_right.bind (run row27686Orientation.signs 28 0x6175817387a176216175817387a176216175817387a17621817387a161a581732173a6537653635287a15031327052738173a37153717031) = box27686_31_gram2051_run0 :=
  box27686_31_gram2051_run0_eq

private def box27686_31_gram2051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2051_run0 0 0 1 10 (103255660246078) false).map Grid.toRows)
private def box27686_31_gram2051_left : Option (Grid 12) := box27686_31_gram2051_leftRows.map Grid.ofRows
private theorem box27686_31_gram2051_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2051_run0 0 0 1 10 (103255660246078) false = box27686_31_gram2051_left := by decide +kernel

private def box27686_31_gram2051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2051_run0 0 0 1 10 (103255660246078) true).map Grid.toRows)
private def box27686_31_gram2051_right : Option (Grid 12) := box27686_31_gram2051_rightRows.map Grid.ofRows
private theorem box27686_31_gram2051_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2051_run0 0 0 1 10 (103255660246078) true = box27686_31_gram2051_right := by decide +kernel

private def box27686_31_gram2052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2051_left.bind (run row27686Orientation.signs 32 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a1867176219840617581738073975387a184a1405195417621617581735073914387a15371762184a743a76175817387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2052_run0 : Option (Grid 12) := box27686_31_gram2052_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2052_run0_eq : (box27686_31_gram2051_left.bind (run row27686Orientation.signs 32 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a1867176219840617581738073975387a184a1405195417621617581735073914387a15371762184a743a76175817387a175a154a1a471a3717621)) = box27686_31_gram2052_run0 := by decide +kernel

private def box27686_31_gram2052_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2052_run0.bind (run row27686Orientation.signs 32 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173))).map Grid.toRows)
private def box27686_31_gram2052_run32 : Option (Grid 12) := box27686_31_gram2052_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2052_run32_eq : (box27686_31_gram2052_run0.bind (run row27686Orientation.signs 32 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173)) = box27686_31_gram2052_run32 := by decide +kernel

private def box27686_31_gram2052_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2052_run32.bind (run row27686Orientation.signs 32 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b661759783))).map Grid.toRows)
private def box27686_31_gram2052_run64 : Option (Grid 12) := box27686_31_gram2052_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2052_run64_eq : (box27686_31_gram2052_run32.bind (run row27686Orientation.signs 32 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b661759783)) = box27686_31_gram2052_run64 := by decide +kernel

private def box27686_31_gram2052_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2052_run64.bind (run row27686Orientation.signs 5 0x96b898b69671984096b8))).map Grid.toRows)
private def box27686_31_gram2052_run96 : Option (Grid 12) := box27686_31_gram2052_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2052_run96_eq : (box27686_31_gram2052_run64.bind (run row27686Orientation.signs 5 0x96b898b69671984096b8)) = box27686_31_gram2052_run96 := by decide +kernel

private theorem box27686_31_gram2052_run : box27686_31_gram2051_left.bind (run row27686Orientation.signs 101 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a1867176219840617581738073975387a184a1405195417621617581735073914387a15371762184a743a76175817387a175a154a1a471a3717621) = box27686_31_gram2052_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a1867176219840617581738073975387a184a1405195417621617581735073914387a15371762184a743a76175817387a175a154a1a471a3717621 box27686_31_gram2052_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173 box27686_31_gram2052_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b661759783 box27686_31_gram2052_run64_eq (box27686_31_gram2052_run96_eq)))

private def box27686_31_gram2052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2052_run96 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2052_left : Option (Grid 12) := box27686_31_gram2052_leftRows.map Grid.ofRows
private theorem box27686_31_gram2052_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2052_run96 0 0 1 7 (-35863253350089) false = box27686_31_gram2052_left := by decide +kernel

private def box27686_31_gram2052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2052_run96 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2052_right : Option (Grid 12) := box27686_31_gram2052_rightRows.map Grid.ofRows
private theorem box27686_31_gram2052_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2052_run96 0 0 1 7 (-35863253350089) true = box27686_31_gram2052_right := by decide +kernel

private def box27686_31_gram2053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2052_left.bind (run row27686Orientation.signs 13 0x86b996b898b6967595749783975387a175a18671547153717621))).map Grid.toRows)
private def box27686_31_gram2053_run0 : Option (Grid 12) := box27686_31_gram2053_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2053_run0_eq : (box27686_31_gram2052_left.bind (run row27686Orientation.signs 13 0x86b996b898b6967595749783975387a175a18671547153717621)) = box27686_31_gram2053_run0 := by decide +kernel

private theorem box27686_31_gram2053_run : box27686_31_gram2052_left.bind (run row27686Orientation.signs 13 0x86b996b898b6967595749783975387a175a18671547153717621) = box27686_31_gram2053_run0 :=
  box27686_31_gram2053_run0_eq

def box27686_31_gram2053 : Tree 12 := .close 13 0x86b996b898b6967595749783975387a175a18671547153717621
private theorem box27686_31_gram2053_checked : box27686_31_gram2053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2052_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2053_run (by decide +kernel)

private def box27686_31_gram2054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2052_right.bind (run row27686Orientation.signs 16 0x826186b996b898b6967561759574978382738173975375a18671547153717621))).map Grid.toRows)
private def box27686_31_gram2054_run0 : Option (Grid 12) := box27686_31_gram2054_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2054_run0_eq : (box27686_31_gram2052_right.bind (run row27686Orientation.signs 16 0x826186b996b898b6967561759574978382738173975375a18671547153717621)) = box27686_31_gram2054_run0 := by decide +kernel

private theorem box27686_31_gram2054_run : box27686_31_gram2052_right.bind (run row27686Orientation.signs 16 0x826186b996b898b6967561759574978382738173975375a18671547153717621) = box27686_31_gram2054_run0 :=
  box27686_31_gram2054_run0_eq

def box27686_31_gram2054 : Tree 12 := .close 16 0x826186b996b898b6967561759574978382738173975375a18671547153717621
private theorem box27686_31_gram2054_checked : box27686_31_gram2054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2052_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2054_run (by decide +kernel)

def box27686_31_gram2052 : Tree 12 := .split 101 0x96b898b69671984096b898b6978384a1967196b898b697839671867196b898b66175978387a1967186717621984096b898b697838173807387a184a196718671984096b898b66175978381738073967186717621984096b898b66175978387a184a1967186717621984096b898b6617597838173807387a184a1967186717621984096b8617597838173807387a184a1867176219840617581738073975387a184a1405195417621617581735073914387a15371762184a743a76175817387a175a154a1a471a3717621 1 7 (-35863253350089) box27686_31_gram2053 box27686_31_gram2054
private theorem box27686_31_gram2052_checked : box27686_31_gram2052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2051_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2052_run box27686_31_gram2052_left_eq box27686_31_gram2052_right_eq box27686_31_gram2053_checked box27686_31_gram2054_checked

private def box27686_31_gram2055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2051_right.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175978381738073975387a184a1867140519541762198406175817380735073914387a184a153714051762184a743a761758173507387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram2055_run0 : Option (Grid 12) := box27686_31_gram2055_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2055_run0_eq : (box27686_31_gram2051_right.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175978381738073975387a184a1867140519541762198406175817380735073914387a184a153714051762184a743a761758173507387a175a154a1a471a3717621)) = box27686_31_gram2055_run0 := by decide +kernel

private def box27686_31_gram2055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2055_run0.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175))).map Grid.toRows)
private def box27686_31_gram2055_run32 : Option (Grid 12) := box27686_31_gram2055_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2055_run32_eq : (box27686_31_gram2055_run0.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175)) = box27686_31_gram2055_run32 := by decide +kernel

private def box27686_31_gram2055_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2055_run32.bind (run row27686Orientation.signs 16 0x608280726072706287a1768160818671826186b996b898b69675617597838273))).map Grid.toRows)
private def box27686_31_gram2055_run64 : Option (Grid 12) := box27686_31_gram2055_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2055_run64_eq : (box27686_31_gram2055_run32.bind (run row27686Orientation.signs 16 0x608280726072706287a1768160818671826186b996b898b69675617597838273)) = box27686_31_gram2055_run64 := by decide +kernel

private theorem box27686_31_gram2055_run : box27686_31_gram2051_right.bind (run row27686Orientation.signs 80 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175978381738073975387a184a1867140519541762198406175817380735073914387a184a153714051762184a743a761758173507387a175a154a1a471a3717621) = box27686_31_gram2055_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175978381738073975387a184a1867140519541762198406175817380735073914387a184a153714051762184a743a761758173507387a175a154a1a471a3717621 box27686_31_gram2055_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175 box27686_31_gram2055_run32_eq (box27686_31_gram2055_run64_eq))

def box27686_31_gram2055 : Tree 12 := .close 80 0x608280726072706287a1768160818671826186b996b898b696756175978382738173807387a186717621984086b996b898b69675617597838173807387a184a186717621984096b898b661758173807387a184a1967186717621984096b86175978381738073975387a184a1867140519541762198406175817380735073914387a184a153714051762184a743a761758173507387a175a154a1a471a3717621
private theorem box27686_31_gram2055_checked : box27686_31_gram2055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2051_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2055_run (by decide +kernel)

def box27686_31_gram2051 : Tree 12 := .split 28 0x6175817387a176216175817387a176216175817387a17621817387a161a581732173a6537653635287a15031327052738173a37153717031 1 10 (103255660246078) box27686_31_gram2052 box27686_31_gram2055
private theorem box27686_31_gram2051_checked : box27686_31_gram2051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2043_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2051_run box27686_31_gram2051_left_eq box27686_31_gram2051_right_eq box27686_31_gram2052_checked box27686_31_gram2055_checked

def box27686_31_gram2043 : Tree 12 := .split 8 0x6372327087a375a1a471a37176517031 3 7 (74960377582070) box27686_31_gram2044 box27686_31_gram2051
private theorem box27686_31_gram2043_checked : box27686_31_gram2043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2035_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2043_run box27686_31_gram2043_left_eq box27686_31_gram2043_right_eq box27686_31_gram2044_checked box27686_31_gram2051_checked

def box27686_31_gram2035 : Tree 12 := .split 0 0x0 1 7 (-41300402572187) box27686_31_gram2036 box27686_31_gram2043
theorem box27686_31_gram2035_checked : box27686_31_gram2035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2034_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2035_run box27686_31_gram2035_left_eq box27686_31_gram2035_right_eq box27686_31_gram2036_checked box27686_31_gram2043_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

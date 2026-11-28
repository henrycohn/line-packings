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
private def box27686_23_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1940_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_23_gram1941_run0 : Option (Grid 12) := box27686_23_gram1941_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1941_run0_eq : (box27686_23_gram1940_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_23_gram1941_run0 := by decide +kernel

private theorem box27686_23_gram1941_run : box27686_23_gram1940_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_23_gram1941_run0 :=
  box27686_23_gram1941_run0_eq

private def box27686_23_gram1941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1941_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1941_left : Option (Grid 12) := box27686_23_gram1941_leftRows.map Grid.ofRows
private theorem box27686_23_gram1941_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1941_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1941_left := by decide +kernel

private def box27686_23_gram1941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1941_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1941_right : Option (Grid 12) := box27686_23_gram1941_rightRows.map Grid.ofRows
private theorem box27686_23_gram1941_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1941_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1941_right := by decide +kernel

private def box27686_23_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1941_left.bind (run row27686Orientation.signs 4 0x63723270a0727031))).map Grid.toRows)
private def box27686_23_gram1942_run0 : Option (Grid 12) := box27686_23_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1942_run0_eq : (box27686_23_gram1941_left.bind (run row27686Orientation.signs 4 0x63723270a0727031)) = box27686_23_gram1942_run0 := by decide +kernel

private theorem box27686_23_gram1942_run : box27686_23_gram1941_left.bind (run row27686Orientation.signs 4 0x63723270a0727031) = box27686_23_gram1942_run0 :=
  box27686_23_gram1942_run0_eq

private def box27686_23_gram1942_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1942_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1942_left : Option (Grid 12) := box27686_23_gram1942_leftRows.map Grid.ofRows
private theorem box27686_23_gram1942_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1942_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1942_left := by decide +kernel

private def box27686_23_gram1942_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1942_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1942_right : Option (Grid 12) := box27686_23_gram1942_rightRows.map Grid.ofRows
private theorem box27686_23_gram1942_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1942_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1942_right := by decide +kernel

private def box27686_23_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1942_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_23_gram1943_run0 : Option (Grid 12) := box27686_23_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1943_run0_eq : (box27686_23_gram1942_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_23_gram1943_run0 := by decide +kernel

private theorem box27686_23_gram1943_run : box27686_23_gram1942_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_23_gram1943_run0 :=
  box27686_23_gram1943_run0_eq

private def box27686_23_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1943_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1943_left : Option (Grid 12) := box27686_23_gram1943_leftRows.map Grid.ofRows
private theorem box27686_23_gram1943_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1943_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1943_left := by decide +kernel

private def box27686_23_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1943_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1943_right : Option (Grid 12) := box27686_23_gram1943_rightRows.map Grid.ofRows
private theorem box27686_23_gram1943_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1943_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1943_right := by decide +kernel

private def box27686_23_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1943_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984061759731762184a061a584938273817321738073a65376539143635287a14031327043a787a35273a073a371537143717031))).map Grid.toRows)
private def box27686_23_gram1944_run0 : Option (Grid 12) := box27686_23_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1944_run0_eq : (box27686_23_gram1943_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984061759731762184a061a584938273817321738073a65376539143635287a14031327043a787a35273a073a371537143717031)) = box27686_23_gram1944_run0 := by decide +kernel

private theorem box27686_23_gram1944_run : box27686_23_gram1943_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967186217621984061759731762184a061a584938273817321738073a65376539143635287a14031327043a787a35273a073a371537143717031) = box27686_23_gram1944_run0 :=
  box27686_23_gram1944_run0_eq

def box27686_23_gram1944 : Tree 12 := .close 32 0x86b996b898b6967186217621984061759731762184a061a584938273817321738073a65376539143635287a14031327043a787a35273a073a371537143717031
private theorem box27686_23_gram1944_checked : box27686_23_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1943_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1944_run (by decide +kernel)

private def box27686_23_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1943_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967186717621984061759731762184a061a58493817321738073a6537653914363524031327043a787a35273a073a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1945_run0 : Option (Grid 12) := box27686_23_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1945_run0_eq : (box27686_23_gram1943_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967186717621984061759731762184a061a58493817321738073a6537653914363524031327043a787a35273a073a3715371437170313270)) = box27686_23_gram1945_run0 := by decide +kernel

private theorem box27686_23_gram1945_run : box27686_23_gram1943_right.bind (run row27686Orientation.signs 31 0x86b996b898b6967186717621984061759731762184a061a58493817321738073a6537653914363524031327043a787a35273a073a3715371437170313270) = box27686_23_gram1945_run0 :=
  box27686_23_gram1945_run0_eq

def box27686_23_gram1945 : Tree 12 := .close 31 0x86b996b898b6967186717621984061759731762184a061a58493817321738073a6537653914363524031327043a787a35273a073a3715371437170313270
private theorem box27686_23_gram1945_checked : box27686_23_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1943_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1945_run (by decide +kernel)

def box27686_23_gram1943 : Tree 12 := .split 2 0x75a1a471 3 7 (72105086089915) box27686_23_gram1944 box27686_23_gram1945
private theorem box27686_23_gram1943_checked : box27686_23_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1942_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1943_run box27686_23_gram1943_left_eq box27686_23_gram1943_right_eq box27686_23_gram1944_checked box27686_23_gram1945_checked

private def box27686_23_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1942_right.bind (run row27686Orientation.signs 27 0x617576216175762121a7a273217332a061a5a273a65376536352a051503132a0a2735273a073547153717051507387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1946_run0 : Option (Grid 12) := box27686_23_gram1946_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1946_run0_eq : (box27686_23_gram1942_right.bind (run row27686Orientation.signs 27 0x617576216175762121a7a273217332a061a5a273a65376536352a051503132a0a2735273a073547153717051507387a175a1a471a371)) = box27686_23_gram1946_run0 := by decide +kernel

private theorem box27686_23_gram1946_run : box27686_23_gram1942_right.bind (run row27686Orientation.signs 27 0x617576216175762121a7a273217332a061a5a273a65376536352a051503132a0a2735273a073547153717051507387a175a1a471a371) = box27686_23_gram1946_run0 :=
  box27686_23_gram1946_run0_eq

private def box27686_23_gram1946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1946_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1946_left : Option (Grid 12) := box27686_23_gram1946_leftRows.map Grid.ofRows
private theorem box27686_23_gram1946_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1946_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1946_left := by decide +kernel

private def box27686_23_gram1946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1946_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1946_right : Option (Grid 12) := box27686_23_gram1946_rightRows.map Grid.ofRows
private theorem box27686_23_gram1946_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1946_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1946_right := by decide +kernel

private def box27686_23_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1946_left.bind (run row27686Orientation.signs 32 0x1083817380a281628732826186b996b898b6617596718621762198a0a9406175827381732173a0738073975382a170519541973150314031762132a087a3a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1947_run0 : Option (Grid 12) := box27686_23_gram1947_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1947_run0_eq : (box27686_23_gram1946_left.bind (run row27686Orientation.signs 32 0x1083817380a281628732826186b996b898b6617596718621762198a0a9406175827381732173a0738073975382a170519541973150314031762132a087a3a2732173a0739143a072a371537143717031)) = box27686_23_gram1947_run0 := by decide +kernel

private def box27686_23_gram1947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1947_run0.bind (run row27686Orientation.signs 8 0x1083817380a281628732826186b996b8))).map Grid.toRows)
private def box27686_23_gram1947_run32 : Option (Grid 12) := box27686_23_gram1947_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1947_run32_eq : (box27686_23_gram1947_run0.bind (run row27686Orientation.signs 8 0x1083817380a281628732826186b996b8)) = box27686_23_gram1947_run32 := by decide +kernel

private theorem box27686_23_gram1947_run : box27686_23_gram1946_left.bind (run row27686Orientation.signs 40 0x1083817380a281628732826186b996b898b6617596718621762198a0a9406175827381732173a0738073975382a170519541973150314031762132a087a3a2732173a0739143a072a371537143717031) = box27686_23_gram1947_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x1083817380a281628732826186b996b898b6617596718621762198a0a9406175827381732173a0738073975382a170519541973150314031762132a087a3a2732173a0739143a072a371537143717031 box27686_23_gram1947_run0_eq (box27686_23_gram1947_run32_eq)

def box27686_23_gram1947 : Tree 12 := .close 40 0x1083817380a281628732826186b996b898b6617596718621762198a0a9406175827381732173a0738073975382a170519541973150314031762132a087a3a2732173a0739143a072a371537143717031
private theorem box27686_23_gram1947_checked : box27686_23_gram1947.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1946_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1947_run (by decide +kernel)

private def box27686_23_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1946_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273217396718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1948_run0 : Option (Grid 12) := box27686_23_gram1948_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1948_run0_eq : (box27686_23_gram1946_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617581938273217396718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031)) = box27686_23_gram1948_run0 := by decide +kernel

private def box27686_23_gram1948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1948_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617581938273217396718621))).map Grid.toRows)
private def box27686_23_gram1948_run32 : Option (Grid 12) := box27686_23_gram1948_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1948_run32_eq : (box27686_23_gram1948_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617581938273217396718621)) = box27686_23_gram1948_run32 := by decide +kernel

private theorem box27686_23_gram1948_run : box27686_23_gram1946_right.bind (run row27686Orientation.signs 42 0x826186b996b898b6617581938273217396718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031) = box27686_23_gram1948_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b6617581938273217396718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031 box27686_23_gram1948_run0_eq (box27686_23_gram1948_run32_eq)

def box27686_23_gram1948 : Tree 12 := .close 42 0x826186b996b898b6617581938273217396718621762198a032a0a94021a76175a273827381732173a0738073975382a170519541973150314031762132a021a787a3a2732173a0739143a072a371537143717031
private theorem box27686_23_gram1948_checked : box27686_23_gram1948.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1946_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1948_run (by decide +kernel)

def box27686_23_gram1946 : Tree 12 := .split 27 0x617576216175762121a7a273217332a061a5a273a65376536352a051503132a0a2735273a073547153717051507387a175a1a471a371 3 7 (72105086089915) box27686_23_gram1947 box27686_23_gram1948
private theorem box27686_23_gram1946_checked : box27686_23_gram1946.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1942_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1946_run box27686_23_gram1946_left_eq box27686_23_gram1946_right_eq box27686_23_gram1947_checked box27686_23_gram1948_checked

def box27686_23_gram1942 : Tree 12 := .split 4 0x63723270a0727031 1 10 (128517674419536) box27686_23_gram1943 box27686_23_gram1946
private theorem box27686_23_gram1942_checked : box27686_23_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1941_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1942_run box27686_23_gram1942_left_eq box27686_23_gram1942_right_eq box27686_23_gram1943_checked box27686_23_gram1946_checked

private def box27686_23_gram1949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1941_right.bind (run row27686Orientation.signs 14 0x5371403132706320321043a72173a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_23_gram1949_run0 : Option (Grid 12) := box27686_23_gram1949_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1949_run0_eq : (box27686_23_gram1941_right.bind (run row27686Orientation.signs 14 0x5371403132706320321043a72173a072607275a15471a37143717031)) = box27686_23_gram1949_run0 := by decide +kernel

private theorem box27686_23_gram1949_run : box27686_23_gram1941_right.bind (run row27686Orientation.signs 14 0x5371403132706320321043a72173a072607275a15471a37143717031) = box27686_23_gram1949_run0 :=
  box27686_23_gram1949_run0_eq

private def box27686_23_gram1949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1949_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1949_left : Option (Grid 12) := box27686_23_gram1949_leftRows.map Grid.ofRows
private theorem box27686_23_gram1949_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1949_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1949_left := by decide +kernel

private def box27686_23_gram1949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1949_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1949_right : Option (Grid 12) := box27686_23_gram1949_rightRows.map Grid.ofRows
private theorem box27686_23_gram1949_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1949_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1949_right := by decide +kernel

private def box27686_23_gram1950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1949_left.bind (run row27686Orientation.signs 22 0x6175762132a06175a27387a1762161a581732173a6537653635232a087a3a2735273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1950_run0 : Option (Grid 12) := box27686_23_gram1950_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1950_run0_eq : (box27686_23_gram1949_left.bind (run row27686Orientation.signs 22 0x6175762132a06175a27387a1762161a581732173a6537653635232a087a3a2735273a07375a154a1a471a371)) = box27686_23_gram1950_run0 := by decide +kernel

private theorem box27686_23_gram1950_run : box27686_23_gram1949_left.bind (run row27686Orientation.signs 22 0x6175762132a06175a27387a1762161a581732173a6537653635232a087a3a2735273a07375a154a1a471a371) = box27686_23_gram1950_run0 :=
  box27686_23_gram1950_run0_eq

private def box27686_23_gram1950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1950_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1950_left : Option (Grid 12) := box27686_23_gram1950_leftRows.map Grid.ofRows
private theorem box27686_23_gram1950_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1950_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1950_left := by decide +kernel

private def box27686_23_gram1950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1950_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1950_right : Option (Grid 12) := box27686_23_gram1950_rightRows.map Grid.ofRows
private theorem box27686_23_gram1950_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1950_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1950_right := by decide +kernel

private def box27686_23_gram1951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1950_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6967564758671762186b996b898b664a5817321738671984096b884a798b69675617580739753605287a19671867195419731762132a0984084a76175a2735273817321738073914387a150314031762132a043a787a3a27381732173a0735073a072a37153717031))).map Grid.toRows)
private def box27686_23_gram1951_run0 : Option (Grid 12) := box27686_23_gram1951_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1951_run0_eq : (box27686_23_gram1950_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6967564758671762186b996b898b664a5817321738671984096b884a798b69675617580739753605287a19671867195419731762132a0984084a76175a2735273817321738073914387a150314031762132a043a787a3a27381732173a0735073a072a37153717031)) = box27686_23_gram1951_run0 := by decide +kernel

private def box27686_23_gram1951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1951_run0.bind (run row27686Orientation.signs 26 0x6431649063b996b8b39898b6967564758671762186b996b898b664a5817321738671984096b884a798b696756175807397536052))).map Grid.toRows)
private def box27686_23_gram1951_run32 : Option (Grid 12) := box27686_23_gram1951_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1951_run32_eq : (box27686_23_gram1951_run0.bind (run row27686Orientation.signs 26 0x6431649063b996b8b39898b6967564758671762186b996b898b664a5817321738671984096b884a798b696756175807397536052)) = box27686_23_gram1951_run32 := by decide +kernel

private theorem box27686_23_gram1951_run : box27686_23_gram1950_left.bind (run row27686Orientation.signs 58 0x6431649063b996b8b39898b6967564758671762186b996b898b664a5817321738671984096b884a798b69675617580739753605287a19671867195419731762132a0984084a76175a2735273817321738073914387a150314031762132a043a787a3a27381732173a0735073a072a37153717031) = box27686_23_gram1951_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x6431649063b996b8b39898b6967564758671762186b996b898b664a5817321738671984096b884a798b69675617580739753605287a19671867195419731762132a0984084a76175a2735273817321738073914387a150314031762132a043a787a3a27381732173a0735073a072a37153717031 box27686_23_gram1951_run0_eq (box27686_23_gram1951_run32_eq)

def box27686_23_gram1951 : Tree 12 := .close 58 0x6431649063b996b8b39898b6967564758671762186b996b898b664a5817321738671984096b884a798b69675617580739753605287a19671867195419731762132a0984084a76175a2735273817321738073914387a150314031762132a043a787a3a27381732173a0735073a072a37153717031
private theorem box27686_23_gram1951_checked : box27686_23_gram1951.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1950_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1951_run (by decide +kernel)

private def box27686_23_gram1952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1950_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6967561756081867164717621984086b996b898b69675617581732173975387a186719541762198a084a032a0a940974096b884a76175a273817321738073914387a186714031762198a032a0a94043a787a3a27381732173a0738073a0726072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1952_run0 : Option (Grid 12) := box27686_23_gram1952_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1952_run0_eq : (box27686_23_gram1950_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b6967561756081867164717621984086b996b898b69675617581732173975387a186719541762198a084a032a0a940974096b884a76175a273817321738073914387a186714031762198a032a0a94043a787a3a27381732173a0738073a0726072a371537143717031)) = box27686_23_gram1952_run0 := by decide +kernel

private def box27686_23_gram1952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1952_run0.bind (run row27686Orientation.signs 26 0x6431649063b996b8b39898b6967561756081867164717621984086b996b898b69675617581732173975387a186719541762198a0))).map Grid.toRows)
private def box27686_23_gram1952_run32 : Option (Grid 12) := box27686_23_gram1952_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1952_run32_eq : (box27686_23_gram1952_run0.bind (run row27686Orientation.signs 26 0x6431649063b996b8b39898b6967561756081867164717621984086b996b898b69675617581732173975387a186719541762198a0)) = box27686_23_gram1952_run32 := by decide +kernel

private theorem box27686_23_gram1952_run : box27686_23_gram1950_right.bind (run row27686Orientation.signs 58 0x6431649063b996b8b39898b6967561756081867164717621984086b996b898b69675617581732173975387a186719541762198a084a032a0a940974096b884a76175a273817321738073914387a186714031762198a032a0a94043a787a3a27381732173a0738073a0726072a371537143717031) = box27686_23_gram1952_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x6431649063b996b8b39898b6967561756081867164717621984086b996b898b69675617581732173975387a186719541762198a084a032a0a940974096b884a76175a273817321738073914387a186714031762198a032a0a94043a787a3a27381732173a0738073a0726072a371537143717031 box27686_23_gram1952_run0_eq (box27686_23_gram1952_run32_eq)

def box27686_23_gram1952 : Tree 12 := .close 58 0x6431649063b996b8b39898b6967561756081867164717621984086b996b898b69675617581732173975387a186719541762198a084a032a0a940974096b884a76175a273817321738073914387a186714031762198a032a0a94043a787a3a27381732173a0738073a0726072a371537143717031
private theorem box27686_23_gram1952_checked : box27686_23_gram1952.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1950_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1952_run (by decide +kernel)

def box27686_23_gram1950 : Tree 12 := .split 22 0x6175762132a06175a27387a1762161a581732173a6537653635232a087a3a2735273a07375a154a1a471a371 3 7 (72105086089915) box27686_23_gram1951 box27686_23_gram1952
private theorem box27686_23_gram1950_checked : box27686_23_gram1950.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1949_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1950_run box27686_23_gram1950_left_eq box27686_23_gram1950_right_eq box27686_23_gram1951_checked box27686_23_gram1952_checked

private def box27686_23_gram1953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1949_right.bind (run row27686Orientation.signs 32 0x617587a381732173a372762132a021a787a3a2732173a37232a0a273a37232a0a273a37232a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1953_run0 : Option (Grid 12) := box27686_23_gram1953_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1953_run0_eq : (box27686_23_gram1949_right.bind (run row27686Orientation.signs 32 0x617587a381732173a372762132a021a787a3a2732173a37232a0a273a37232a0a273a37232a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07387a175a154a1a471a371)) = box27686_23_gram1953_run0 := by decide +kernel

private def box27686_23_gram1953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1953_run0.bind (run row27686Orientation.signs 7 0x617587a381732173a372762132a0))).map Grid.toRows)
private def box27686_23_gram1953_run32 : Option (Grid 12) := box27686_23_gram1953_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1953_run32_eq : (box27686_23_gram1953_run0.bind (run row27686Orientation.signs 7 0x617587a381732173a372762132a0)) = box27686_23_gram1953_run32 := by decide +kernel

private theorem box27686_23_gram1953_run : box27686_23_gram1949_right.bind (run row27686Orientation.signs 39 0x617587a381732173a372762132a021a787a3a2732173a37232a0a273a37232a0a273a37232a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07387a175a154a1a471a371) = box27686_23_gram1953_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x617587a381732173a372762132a021a787a3a2732173a37232a0a273a37232a0a273a37232a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07387a175a154a1a471a371 box27686_23_gram1953_run0_eq (box27686_23_gram1953_run32_eq)

private def box27686_23_gram1953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1953_run32 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1953_left : Option (Grid 12) := box27686_23_gram1953_leftRows.map Grid.ofRows
private theorem box27686_23_gram1953_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1953_run32 0 0 3 7 (72105086089915) false = box27686_23_gram1953_left := by decide +kernel

private def box27686_23_gram1953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1953_run32 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1953_right : Option (Grid 12) := box27686_23_gram1953_rightRows.map Grid.ofRows
private theorem box27686_23_gram1953_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1953_run32 0 0 3 7 (72105086089915) true = box27686_23_gram1953_right := by decide +kernel

private def box27686_23_gram1954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1953_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975363719541973186217621984084a782a721a787a382a380a3a273827381732173a0739143a37232a043a787a3a273a072a3717031))).map Grid.toRows)
private def box27686_23_gram1954_run0 : Option (Grid 12) := box27686_23_gram1954_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1954_run0_eq : (box27686_23_gram1953_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975363719541973186217621984084a782a721a787a382a380a3a273827381732173a0739143a37232a043a787a3a273a072a3717031)) = box27686_23_gram1954_run0 := by decide +kernel

private theorem box27686_23_gram1954_run : box27686_23_gram1953_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675975363719541973186217621984084a782a721a787a382a380a3a273827381732173a0739143a37232a043a787a3a273a072a3717031) = box27686_23_gram1954_run0 :=
  box27686_23_gram1954_run0_eq

def box27686_23_gram1954 : Tree 12 := .close 32 0x63b996b8b39898b69675975363719541973186217621984084a782a721a787a382a380a3a273827381732173a0739143a37232a043a787a3a273a072a3717031
private theorem box27686_23_gram1954_checked : box27686_23_gram1954.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1953_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1954_run (by decide +kernel)

private def box27686_23_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1953_right.bind (run row27686Orientation.signs 32 0x63a996b898b696756375975395438671954153419731a6217621a94098402130321084a743a732a721a7617587a380a3a27381732173a07380739143a372a07287a1a3715371437170317621))).map Grid.toRows)
private def box27686_23_gram1955_run0 : Option (Grid 12) := box27686_23_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1955_run0_eq : (box27686_23_gram1953_right.bind (run row27686Orientation.signs 32 0x63a996b898b696756375975395438671954153419731a6217621a94098402130321084a743a732a721a7617587a380a3a27381732173a07380739143a372a07287a1a3715371437170317621)) = box27686_23_gram1955_run0 := by decide +kernel

private def box27686_23_gram1955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1955_run0.bind (run row27686Orientation.signs 6 0x63a996b898b6967563759753))).map Grid.toRows)
private def box27686_23_gram1955_run32 : Option (Grid 12) := box27686_23_gram1955_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1955_run32_eq : (box27686_23_gram1955_run0.bind (run row27686Orientation.signs 6 0x63a996b898b6967563759753)) = box27686_23_gram1955_run32 := by decide +kernel

private theorem box27686_23_gram1955_run : box27686_23_gram1953_right.bind (run row27686Orientation.signs 38 0x63a996b898b696756375975395438671954153419731a6217621a94098402130321084a743a732a721a7617587a380a3a27381732173a07380739143a372a07287a1a3715371437170317621) = box27686_23_gram1955_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63a996b898b696756375975395438671954153419731a6217621a94098402130321084a743a732a721a7617587a380a3a27381732173a07380739143a372a07287a1a3715371437170317621 box27686_23_gram1955_run0_eq (box27686_23_gram1955_run32_eq)

def box27686_23_gram1955 : Tree 12 := .close 38 0x63a996b898b696756375975395438671954153419731a6217621a94098402130321084a743a732a721a7617587a380a3a27381732173a07380739143a372a07287a1a3715371437170317621
private theorem box27686_23_gram1955_checked : box27686_23_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1953_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1955_run (by decide +kernel)

def box27686_23_gram1953 : Tree 12 := .split 39 0x617587a381732173a372762132a021a787a3a2732173a37232a0a273a37232a0a273a37232a0a051503161a5a2735073a653765363525341403132a043a7a2735273a07387a175a154a1a471a371 3 7 (72105086089915) box27686_23_gram1954 box27686_23_gram1955
private theorem box27686_23_gram1953_checked : box27686_23_gram1953.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1949_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1953_run box27686_23_gram1953_left_eq box27686_23_gram1953_right_eq box27686_23_gram1954_checked box27686_23_gram1955_checked

def box27686_23_gram1949 : Tree 12 := .split 14 0x5371403132706320321043a72173a072607275a15471a37143717031 1 10 (128517674419536) box27686_23_gram1950 box27686_23_gram1953
private theorem box27686_23_gram1949_checked : box27686_23_gram1949.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1941_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1949_run box27686_23_gram1949_left_eq box27686_23_gram1949_right_eq box27686_23_gram1950_checked box27686_23_gram1953_checked

def box27686_23_gram1941 : Tree 12 := .split 2 0x43a7a371 1 7 (-37428029159915) box27686_23_gram1942 box27686_23_gram1949
theorem box27686_23_gram1941_checked : box27686_23_gram1941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1940_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1941_run box27686_23_gram1941_left_eq box27686_23_gram1941_right_eq box27686_23_gram1942_checked box27686_23_gram1949_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

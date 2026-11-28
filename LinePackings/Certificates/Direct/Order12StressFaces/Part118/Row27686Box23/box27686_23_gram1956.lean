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
private def box27686_23_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1940_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_23_gram1956_run0 : Option (Grid 12) := box27686_23_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1956_run0_eq : (box27686_23_gram1940_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_23_gram1956_run0 := by decide +kernel

private theorem box27686_23_gram1956_run : box27686_23_gram1940_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_23_gram1956_run0 :=
  box27686_23_gram1956_run0_eq

private def box27686_23_gram1956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1956_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1956_left : Option (Grid 12) := box27686_23_gram1956_leftRows.map Grid.ofRows
private theorem box27686_23_gram1956_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1956_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1956_left := by decide +kernel

private def box27686_23_gram1956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1956_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1956_right : Option (Grid 12) := box27686_23_gram1956_rightRows.map Grid.ofRows
private theorem box27686_23_gram1956_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1956_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1956_right := by decide +kernel

private def box27686_23_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1956_left.bind (run row27686Orientation.signs 2 0xa0727031))).map Grid.toRows)
private def box27686_23_gram1957_run0 : Option (Grid 12) := box27686_23_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1957_run0_eq : (box27686_23_gram1956_left.bind (run row27686Orientation.signs 2 0xa0727031)) = box27686_23_gram1957_run0 := by decide +kernel

private theorem box27686_23_gram1957_run : box27686_23_gram1956_left.bind (run row27686Orientation.signs 2 0xa0727031) = box27686_23_gram1957_run0 :=
  box27686_23_gram1957_run0_eq

private def box27686_23_gram1957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1957_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1957_left : Option (Grid 12) := box27686_23_gram1957_leftRows.map Grid.ofRows
private theorem box27686_23_gram1957_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1957_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1957_left := by decide +kernel

private def box27686_23_gram1957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1957_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1957_right : Option (Grid 12) := box27686_23_gram1957_rightRows.map Grid.ofRows
private theorem box27686_23_gram1957_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1957_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1957_right := by decide +kernel

private def box27686_23_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1957_left.bind (run row27686Orientation.signs 14 0x7653637232707051503154715371403143a787a3507375a1a471a371))).map Grid.toRows)
private def box27686_23_gram1958_run0 : Option (Grid 12) := box27686_23_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1958_run0_eq : (box27686_23_gram1957_left.bind (run row27686Orientation.signs 14 0x7653637232707051503154715371403143a787a3507375a1a471a371)) = box27686_23_gram1958_run0 := by decide +kernel

private theorem box27686_23_gram1958_run : box27686_23_gram1957_left.bind (run row27686Orientation.signs 14 0x7653637232707051503154715371403143a787a3507375a1a471a371) = box27686_23_gram1958_run0 :=
  box27686_23_gram1958_run0_eq

private def box27686_23_gram1958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1958_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1958_left : Option (Grid 12) := box27686_23_gram1958_leftRows.map Grid.ofRows
private theorem box27686_23_gram1958_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1958_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1958_left := by decide +kernel

private def box27686_23_gram1958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1958_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1958_right : Option (Grid 12) := box27686_23_gram1958_rightRows.map Grid.ofRows
private theorem box27686_23_gram1958_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1958_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1958_right := by decide +kernel

private def box27686_23_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1958_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176219840617521738073975387a195419731762184a0327061a5849381932173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1959_run0 : Option (Grid 12) := box27686_23_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1959_run0_eq : (box27686_23_gram1958_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671867176219840617521738073975387a195419731762184a0327061a5849381932173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270)) = box27686_23_gram1959_run0 := by decide +kernel

private def box27686_23_gram1959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1959_run0.bind (run row27686Orientation.signs 13 0x86b996b898b69671867176219840617521738073975387a19541))).map Grid.toRows)
private def box27686_23_gram1959_run32 : Option (Grid 12) := box27686_23_gram1959_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1959_run32_eq : (box27686_23_gram1959_run0.bind (run row27686Orientation.signs 13 0x86b996b898b69671867176219840617521738073975387a19541)) = box27686_23_gram1959_run32 := by decide +kernel

private theorem box27686_23_gram1959_run : box27686_23_gram1958_left.bind (run row27686Orientation.signs 45 0x86b996b898b69671867176219840617521738073975387a195419731762184a0327061a5849381932173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270) = box27686_23_gram1959_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b69671867176219840617521738073975387a195419731762184a0327061a5849381932173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270 box27686_23_gram1959_run0_eq (box27686_23_gram1959_run32_eq)

def box27686_23_gram1959 : Tree 12 := .close 45 0x86b996b898b69671867176219840617521738073975387a195419731762184a0327061a5849381932173a0738073a65376539143635270515031403198a03270a94043a787a35273a07380736372a072a3715371437170313270
private theorem box27686_23_gram1959_checked : box27686_23_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1958_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1959_run (by decide +kernel)

private def box27686_23_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1958_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661759671867182618621762196b8617586217621984061a5a62184a061a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1960_run0 : Option (Grid 12) := box27686_23_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1960_run0_eq : (box27686_23_gram1958_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661759671867182618621762196b8617586217621984061a5a62184a061a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a371537143717031)) = box27686_23_gram1960_run0 := by decide +kernel

private def box27686_23_gram1960_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1960_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661759671867182618621762196b8617586217621984061a5a62184a061a58073))).map Grid.toRows)
private def box27686_23_gram1960_run32 : Option (Grid 12) := box27686_23_gram1960_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1960_run32_eq : (box27686_23_gram1960_run0.bind (run row27686Orientation.signs 20 0x862186b996b898b661759671867182618621762196b8617586217621984061a5a62184a061a58073)) = box27686_23_gram1960_run32 := by decide +kernel

private theorem box27686_23_gram1960_run : box27686_23_gram1958_right.bind (run row27686Orientation.signs 52 0x862186b996b898b661759671867182618621762196b8617586217621984061a5a62184a061a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a371537143717031) = box27686_23_gram1960_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b898b661759671867182618621762196b8617586217621984061a5a62184a061a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a371537143717031 box27686_23_gram1960_run0_eq (box27686_23_gram1960_run32_eq)

def box27686_23_gram1960 : Tree 12 := .close 52 0x862186b996b898b661759671867182618621762196b8617586217621984061a5a62184a061a580739753a6537653635287a19541973121a784938193a27382735273217391436372403198a03270a94043a732a787a3a073807376536372a072a371537143717031
private theorem box27686_23_gram1960_checked : box27686_23_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1958_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1960_run (by decide +kernel)

def box27686_23_gram1958 : Tree 12 := .split 14 0x7653637232707051503154715371403143a787a3507375a1a471a371 3 7 (83941262431810) box27686_23_gram1959 box27686_23_gram1960
private theorem box27686_23_gram1958_checked : box27686_23_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1957_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1958_run box27686_23_gram1958_left_eq box27686_23_gram1958_right_eq box27686_23_gram1959_checked box27686_23_gram1960_checked

private def box27686_23_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1957_right.bind (run row27686Orientation.signs 23 0x637232a0a27352737653637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507375a1a471a371))).map Grid.toRows)
private def box27686_23_gram1961_run0 : Option (Grid 12) := box27686_23_gram1961_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1961_run0_eq : (box27686_23_gram1957_right.bind (run row27686Orientation.signs 23 0x637232a0a27352737653637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507375a1a471a371)) = box27686_23_gram1961_run0 := by decide +kernel

private theorem box27686_23_gram1961_run : box27686_23_gram1957_right.bind (run row27686Orientation.signs 23 0x637232a0a27352737653637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507375a1a471a371) = box27686_23_gram1961_run0 :=
  box27686_23_gram1961_run0_eq

private def box27686_23_gram1961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1961_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1961_left : Option (Grid 12) := box27686_23_gram1961_leftRows.map Grid.ofRows
private theorem box27686_23_gram1961_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1961_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1961_left := by decide +kernel

private def box27686_23_gram1961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1961_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1961_right : Option (Grid 12) := box27686_23_gram1961_rightRows.map Grid.ofRows
private theorem box27686_23_gram1961_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1961_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1961_right := by decide +kernel

private def box27686_23_gram1962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1961_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a38193a273a37296718621762198a032a0a9409740213021a76175a27382738073975395414031762132a0213032a721a761a587a3a273a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_23_gram1962_run0 : Option (Grid 12) := box27686_23_gram1962_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1962_run0_eq : (box27686_23_gram1961_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617582a38193a273a37296718621762198a032a0a9409740213021a76175a27382738073975395414031762132a0213032a721a761a587a3a273a65376539143a0726352a371537143717031)) = box27686_23_gram1962_run0 := by decide +kernel

private def box27686_23_gram1962_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1962_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617582a38193a273a3729671))).map Grid.toRows)
private def box27686_23_gram1962_run32 : Option (Grid 12) := box27686_23_gram1962_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1962_run32_eq : (box27686_23_gram1962_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6617582a38193a273a3729671)) = box27686_23_gram1962_run32 := by decide +kernel

private theorem box27686_23_gram1962_run : box27686_23_gram1961_left.bind (run row27686Orientation.signs 42 0x826186b996b898b6617582a38193a273a37296718621762198a032a0a9409740213021a76175a27382738073975395414031762132a0213032a721a761a587a3a273a65376539143a0726352a371537143717031) = box27686_23_gram1962_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b6617582a38193a273a37296718621762198a032a0a9409740213021a76175a27382738073975395414031762132a0213032a721a761a587a3a273a65376539143a0726352a371537143717031 box27686_23_gram1962_run0_eq (box27686_23_gram1962_run32_eq)

def box27686_23_gram1962 : Tree 12 := .close 42 0x826186b996b898b6617582a38193a273a37296718621762198a032a0a9409740213021a76175a27382738073975395414031762132a0213032a721a761a587a3a273a65376539143a0726352a371537143717031
private theorem box27686_23_gram1962_checked : box27686_23_gram1962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1961_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1962_run (by decide +kernel)

private def box27686_23_gram1963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1961_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a073a65376539143a0726352a371537143717031))).map Grid.toRows)
private def box27686_23_gram1963_run0 : Option (Grid 12) := box27686_23_gram1963_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1963_run0_eq : (box27686_23_gram1961_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a073a65376539143a0726352a371537143717031)) = box27686_23_gram1963_run0 := by decide +kernel

private def box27686_23_gram1963_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1963_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6637596718671762198a0a9409740))).map Grid.toRows)
private def box27686_23_gram1963_run32 : Option (Grid 12) := box27686_23_gram1963_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1963_run32_eq : (box27686_23_gram1963_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b6637596718671762198a0a9409740)) = box27686_23_gram1963_run32 := by decide +kernel

private theorem box27686_23_gram1963_run : box27686_23_gram1961_right.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6637596718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a073a65376539143a0726352a371537143717031) = box27686_23_gram1963_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6637596718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a073a65376539143a0726352a371537143717031 box27686_23_gram1963_run0_eq (box27686_23_gram1963_run32_eq)

def box27686_23_gram1963 : Tree 12 := .close 43 0x63b996b8b39898b6637596718671762198a0a94097402130321021a7617587a3a273817380739753a372a051954150314031762132a0213032a721a761a587a3a273a073a65376539143a0726352a371537143717031
private theorem box27686_23_gram1963_checked : box27686_23_gram1963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1961_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1963_run (by decide +kernel)

def box27686_23_gram1961 : Tree 12 := .split 23 0x637232a0a27352737653637232a0a27376a2a051503132a0a2735471537132a032a7a273a073507375a1a471a371 3 7 (83941262431810) box27686_23_gram1962 box27686_23_gram1963
private theorem box27686_23_gram1961_checked : box27686_23_gram1961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1957_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1961_run box27686_23_gram1961_left_eq box27686_23_gram1961_right_eq box27686_23_gram1962_checked box27686_23_gram1963_checked

def box27686_23_gram1957 : Tree 12 := .split 2 0xa0727031 1 10 (128517674419536) box27686_23_gram1958 box27686_23_gram1961
private theorem box27686_23_gram1957_checked : box27686_23_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1956_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1957_run box27686_23_gram1957_left_eq box27686_23_gram1957_right_eq box27686_23_gram1958_checked box27686_23_gram1961_checked

private def box27686_23_gram1964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1956_right.bind (run row27686Orientation.signs 6 0x63203270a072607254717031))).map Grid.toRows)
private def box27686_23_gram1964_run0 : Option (Grid 12) := box27686_23_gram1964_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1964_run0_eq : (box27686_23_gram1956_right.bind (run row27686Orientation.signs 6 0x63203270a072607254717031)) = box27686_23_gram1964_run0 := by decide +kernel

private theorem box27686_23_gram1964_run : box27686_23_gram1956_right.bind (run row27686Orientation.signs 6 0x63203270a072607254717031) = box27686_23_gram1964_run0 :=
  box27686_23_gram1964_run0_eq

private def box27686_23_gram1964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1964_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1964_left : Option (Grid 12) := box27686_23_gram1964_leftRows.map Grid.ofRows
private theorem box27686_23_gram1964_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1964_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1964_left := by decide +kernel

private def box27686_23_gram1964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1964_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1964_right : Option (Grid 12) := box27686_23_gram1964_rightRows.map Grid.ofRows
private theorem box27686_23_gram1964_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1964_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1964_right := by decide +kernel

private def box27686_23_gram1965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1964_left.bind (run row27686Orientation.signs 10 0x63525273537132a0a273a07375a154a1a471a371))).map Grid.toRows)
private def box27686_23_gram1965_run0 : Option (Grid 12) := box27686_23_gram1965_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1965_run0_eq : (box27686_23_gram1964_left.bind (run row27686Orientation.signs 10 0x63525273537132a0a273a07375a154a1a471a371)) = box27686_23_gram1965_run0 := by decide +kernel

private theorem box27686_23_gram1965_run : box27686_23_gram1964_left.bind (run row27686Orientation.signs 10 0x63525273537132a0a273a07375a154a1a471a371) = box27686_23_gram1965_run0 :=
  box27686_23_gram1965_run0_eq

private def box27686_23_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1965_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1965_left : Option (Grid 12) := box27686_23_gram1965_leftRows.map Grid.ofRows
private theorem box27686_23_gram1965_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1965_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1965_left := by decide +kernel

private def box27686_23_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1965_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1965_right : Option (Grid 12) := box27686_23_gram1965_rightRows.map Grid.ofRows
private theorem box27686_23_gram1965_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1965_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1965_right := by decide +kernel

private def box27686_23_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1965_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586716371762186b996b898b6967561752173975386719541762198a032a0a940974021a76175a273817321738073914387a14031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031))).map Grid.toRows)
private def box27686_23_gram1966_run0 : Option (Grid 12) := box27686_23_gram1966_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1966_run0_eq : (box27686_23_gram1965_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586716371762186b996b898b6967561752173975386719541762198a032a0a940974021a76175a273817321738073914387a14031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031)) = box27686_23_gram1966_run0 := by decide +kernel

private def box27686_23_gram1966_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1966_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967586716371762186b996b898b6967561752173))).map Grid.toRows)
private def box27686_23_gram1966_run32 : Option (Grid 12) := box27686_23_gram1966_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1966_run32_eq : (box27686_23_gram1966_run0.bind (run row27686Orientation.signs 14 0x63b996b8b39898b6967586716371762186b996b898b6967561752173)) = box27686_23_gram1966_run32 := by decide +kernel

private theorem box27686_23_gram1966_run : box27686_23_gram1965_left.bind (run row27686Orientation.signs 46 0x63b996b8b39898b6967586716371762186b996b898b6967561752173975386719541762198a032a0a940974021a76175a273817321738073914387a14031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031) = box27686_23_gram1966_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63b996b8b39898b6967586716371762186b996b898b6967561752173975386719541762198a032a0a940974021a76175a273817321738073914387a14031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031 box27686_23_gram1966_run0_eq (box27686_23_gram1966_run32_eq)

def box27686_23_gram1966 : Tree 12 := .close 46 0x63b996b8b39898b6967586716371762186b996b898b6967561752173975386719541762198a032a0a940974021a76175a273817321738073914387a14031762132a043a761a587a3a2732173a073a6537653a0726352a37153717031
private theorem box27686_23_gram1966_checked : box27686_23_gram1966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1965_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1966_run (by decide +kernel)

private def box27686_23_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1965_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a94061758173217380739143403176219740213043a732a721a761a587a3a073a6537653a072a371537143717031))).map Grid.toRows)
private def box27686_23_gram1967_run0 : Option (Grid 12) := box27686_23_gram1967_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1967_run0_eq : (box27686_23_gram1965_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a94061758173217380739143403176219740213043a732a721a761a587a3a073a6537653a072a371537143717031)) = box27686_23_gram1967_run0 := by decide +kernel

private theorem box27686_23_gram1967_run : box27686_23_gram1965_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675975386719541762198a0a94061758173217380739143403176219740213043a732a721a761a587a3a073a6537653a072a371537143717031) = box27686_23_gram1967_run0 :=
  box27686_23_gram1967_run0_eq

def box27686_23_gram1967 : Tree 12 := .close 32 0x86b996b898b69675975386719541762198a0a94061758173217380739143403176219740213043a732a721a761a587a3a073a6537653a072a371537143717031
private theorem box27686_23_gram1967_checked : box27686_23_gram1967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1965_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1967_run (by decide +kernel)

def box27686_23_gram1965 : Tree 12 := .split 10 0x63525273537132a0a273a07375a154a1a471a371 3 7 (83941262431810) box27686_23_gram1966 box27686_23_gram1967
private theorem box27686_23_gram1965_checked : box27686_23_gram1965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1964_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1965_run box27686_23_gram1965_left_eq box27686_23_gram1965_right_eq box27686_23_gram1966_checked box27686_23_gram1967_checked

private def box27686_23_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1964_right.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371))).map Grid.toRows)
private def box27686_23_gram1968_run0 : Option (Grid 12) := box27686_23_gram1968_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1968_run0_eq : (box27686_23_gram1964_right.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371)) = box27686_23_gram1968_run0 := by decide +kernel

private theorem box27686_23_gram1968_run : box27686_23_gram1964_right.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371) = box27686_23_gram1968_run0 :=
  box27686_23_gram1968_run0_eq

def box27686_23_gram1968 : Tree 12 := .close 17 0x312032a721a7a273a372a3212130321021a7a273a37232a0213032a7a273a073a371
private theorem box27686_23_gram1968_checked : box27686_23_gram1968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1964_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1968_run (by decide +kernel)

def box27686_23_gram1964 : Tree 12 := .split 6 0x63203270a072607254717031 1 10 (128517674419536) box27686_23_gram1965 box27686_23_gram1968
private theorem box27686_23_gram1964_checked : box27686_23_gram1964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1956_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1964_run box27686_23_gram1964_left_eq box27686_23_gram1964_right_eq box27686_23_gram1965_checked box27686_23_gram1968_checked

def box27686_23_gram1956 : Tree 12 := .split 2 0x43a7a371 1 7 (-37428029159915) box27686_23_gram1957 box27686_23_gram1964
theorem box27686_23_gram1956_checked : box27686_23_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1940_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1956_run box27686_23_gram1956_left_eq box27686_23_gram1956_right_eq box27686_23_gram1957_checked box27686_23_gram1964_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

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
private def box27686_29_gram2762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2746_right.bind (run row27686Orientation.signs 1 0x82a1))).map Grid.toRows)
private def box27686_29_gram2762_run0 : Option (Grid 12) := box27686_29_gram2762_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2762_run0_eq : (box27686_29_gram2746_right.bind (run row27686Orientation.signs 1 0x82a1)) = box27686_29_gram2762_run0 := by decide +kernel

private theorem box27686_29_gram2762_run : box27686_29_gram2746_right.bind (run row27686Orientation.signs 1 0x82a1) = box27686_29_gram2762_run0 :=
  box27686_29_gram2762_run0_eq

private def box27686_29_gram2762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2762_run0 0 0 1 7 (-62419363790849) false).map Grid.toRows)
private def box27686_29_gram2762_left : Option (Grid 12) := box27686_29_gram2762_leftRows.map Grid.ofRows
private theorem box27686_29_gram2762_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2762_run0 0 0 1 7 (-62419363790849) false = box27686_29_gram2762_left := by decide +kernel

private def box27686_29_gram2762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2762_run0 0 0 1 7 (-62419363790849) true).map Grid.toRows)
private def box27686_29_gram2762_right : Option (Grid 12) := box27686_29_gram2762_rightRows.map Grid.ofRows
private theorem box27686_29_gram2762_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2762_run0 0 0 1 7 (-62419363790849) true = box27686_29_gram2762_right := by decide +kernel

private def box27686_29_gram2763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2762_left.bind (run row27686Orientation.signs 7 0xa0519731507375a1a47163717031))).map Grid.toRows)
private def box27686_29_gram2763_run0 : Option (Grid 12) := box27686_29_gram2763_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2763_run0_eq : (box27686_29_gram2762_left.bind (run row27686Orientation.signs 7 0xa0519731507375a1a47163717031)) = box27686_29_gram2763_run0 := by decide +kernel

private theorem box27686_29_gram2763_run : box27686_29_gram2762_left.bind (run row27686Orientation.signs 7 0xa0519731507375a1a47163717031) = box27686_29_gram2763_run0 :=
  box27686_29_gram2763_run0_eq

private def box27686_29_gram2763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2763_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2763_left : Option (Grid 12) := box27686_29_gram2763_leftRows.map Grid.ofRows
private theorem box27686_29_gram2763_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2763_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2763_left := by decide +kernel

private def box27686_29_gram2763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2763_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2763_right : Option (Grid 12) := box27686_29_gram2763_rightRows.map Grid.ofRows
private theorem box27686_29_gram2763_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2763_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2763_right := by decide +kernel

private def box27686_29_gram2764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2763_left.bind (run row27686Orientation.signs 32 0x8193984080738471819387a19840819384719840807387a18471819398408471849381939840217380739143904363724031327084a743a787a3a37153717031))).map Grid.toRows)
private def box27686_29_gram2764_run0 : Option (Grid 12) := box27686_29_gram2764_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2764_run0_eq : (box27686_29_gram2763_left.bind (run row27686Orientation.signs 32 0x8193984080738471819387a19840819384719840807387a18471819398408471849381939840217380739143904363724031327084a743a787a3a37153717031)) = box27686_29_gram2764_run0 := by decide +kernel

private theorem box27686_29_gram2764_run : box27686_29_gram2763_left.bind (run row27686Orientation.signs 32 0x8193984080738471819387a19840819384719840807387a18471819398408471849381939840217380739143904363724031327084a743a787a3a37153717031) = box27686_29_gram2764_run0 :=
  box27686_29_gram2764_run0_eq

private def box27686_29_gram2764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2764_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2764_left : Option (Grid 12) := box27686_29_gram2764_leftRows.map Grid.ofRows
private theorem box27686_29_gram2764_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2764_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2764_left := by decide +kernel

private def box27686_29_gram2764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2764_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2764_right : Option (Grid 12) := box27686_29_gram2764_rightRows.map Grid.ofRows
private theorem box27686_29_gram2764_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2764_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2764_right := by decide +kernel

private def box27686_29_gram2765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2764_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762186b996b861a596a397838273984387a184a1a6218621974061a58193a2738273a65376539143635253714031a940984043a7a6755273807387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram2765_run0 : Option (Grid 12) := box27686_29_gram2765_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2765_run0_eq : (box27686_29_gram2764_left.bind (run row27686Orientation.signs 32 0x98b6967595718621762186b996b861a596a397838273984387a184a1a6218621974061a58193a2738273a65376539143635253714031a940984043a7a6755273807387a175a1a471a371)) = box27686_29_gram2765_run0 := by decide +kernel

private def box27686_29_gram2765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2765_run0.bind (run row27686Orientation.signs 5 0x98b69675957186217621))).map Grid.toRows)
private def box27686_29_gram2765_run32 : Option (Grid 12) := box27686_29_gram2765_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2765_run32_eq : (box27686_29_gram2765_run0.bind (run row27686Orientation.signs 5 0x98b69675957186217621)) = box27686_29_gram2765_run32 := by decide +kernel

private theorem box27686_29_gram2765_run : box27686_29_gram2764_left.bind (run row27686Orientation.signs 37 0x98b6967595718621762186b996b861a596a397838273984387a184a1a6218621974061a58193a2738273a65376539143635253714031a940984043a7a6755273807387a175a1a471a371) = box27686_29_gram2765_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b6967595718621762186b996b861a596a397838273984387a184a1a6218621974061a58193a2738273a65376539143635253714031a940984043a7a6755273807387a175a1a471a371 box27686_29_gram2765_run0_eq (box27686_29_gram2765_run32_eq)

def box27686_29_gram2765 : Tree 12 := .close 37 0x98b6967595718621762186b996b861a596a397838273984387a184a1a6218621974061a58193a2738273a65376539143635253714031a940984043a7a6755273807387a175a1a471a371
private theorem box27686_29_gram2765_checked : box27686_29_gram2765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2764_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2765_run (by decide +kernel)

private def box27686_29_gram2766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2764_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b1838621762121a0984086b996b8b39861a596a38193827380739843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6537653984391439043635284715371403132a043a7a6755273a07387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_29_gram2766_run0 : Option (Grid 12) := box27686_29_gram2766_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2766_run0_eq : (box27686_29_gram2764_right.bind (run row27686Orientation.signs 32 0x61b8b19898b696756175b1838621762121a0984086b996b8b39861a596a38193827380739843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6537653984391439043635284715371403132a043a7a6755273a07387a175a182a1a471a371a051)) = box27686_29_gram2766_run0 := by decide +kernel

private def box27686_29_gram2766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2766_run0.bind (run row27686Orientation.signs 23 0x61b8b19898b696756175b1838621762121a0984086b996b8b39861a596a38193827380739843635287a184a19571))).map Grid.toRows)
private def box27686_29_gram2766_run32 : Option (Grid 12) := box27686_29_gram2766_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2766_run32_eq : (box27686_29_gram2766_run0.bind (run row27686Orientation.signs 23 0x61b8b19898b696756175b1838621762121a0984086b996b8b39861a596a38193827380739843635287a184a19571)) = box27686_29_gram2766_run32 := by decide +kernel

private theorem box27686_29_gram2766_run : box27686_29_gram2764_right.bind (run row27686Orientation.signs 55 0x61b8b19898b696756175b1838621762121a0984086b996b8b39861a596a38193827380739843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6537653984391439043635284715371403132a043a7a6755273a07387a175a182a1a471a371a051) = box27686_29_gram2766_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x61b8b19898b696756175b1838621762121a0984086b996b8b39861a596a38193827380739843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6537653984391439043635284715371403132a043a7a6755273a07387a175a182a1a471a371a051 box27686_29_gram2766_run0_eq (box27686_29_gram2766_run32_eq)

def box27686_29_gram2766 : Tree 12 := .close 55 0x61b8b19898b696756175b1838621762121a0984086b996b8b39861a596a38193827380739843635287a184a19571a0515031a6218621a940974061a584938193a27382735273a6537653984391439043635284715371403132a043a7a6755273a07387a175a182a1a471a371a051
private theorem box27686_29_gram2766_checked : box27686_29_gram2766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2764_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2766_run (by decide +kernel)

def box27686_29_gram2764 : Tree 12 := .split 32 0x8193984080738471819387a19840819384719840807387a18471819398408471849381939840217380739143904363724031327084a743a787a3a37153717031 1 10 (136203488554297) box27686_29_gram2765 box27686_29_gram2766
private theorem box27686_29_gram2764_checked : box27686_29_gram2764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2763_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2764_run box27686_29_gram2764_left_eq box27686_29_gram2764_right_eq box27686_29_gram2765_checked box27686_29_gram2766_checked

private def box27686_29_gram2767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2763_right.bind (run row27686Orientation.signs 26 0x637284717653637287a18193984384a098408493217380739143904340313270984084a743a787a380a3a073a371537132717031))).map Grid.toRows)
private def box27686_29_gram2767_run0 : Option (Grid 12) := box27686_29_gram2767_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2767_run0_eq : (box27686_29_gram2763_right.bind (run row27686Orientation.signs 26 0x637284717653637287a18193984384a098408493217380739143904340313270984084a743a787a380a3a073a371537132717031)) = box27686_29_gram2767_run0 := by decide +kernel

private theorem box27686_29_gram2767_run : box27686_29_gram2763_right.bind (run row27686Orientation.signs 26 0x637284717653637287a18193984384a098408493217380739143904340313270984084a743a787a380a3a073a371537132717031) = box27686_29_gram2767_run0 :=
  box27686_29_gram2767_run0_eq

private def box27686_29_gram2767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2767_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2767_left : Option (Grid 12) := box27686_29_gram2767_leftRows.map Grid.ofRows
private theorem box27686_29_gram2767_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2767_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2767_left := by decide +kernel

private def box27686_29_gram2767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2767_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2767_right : Option (Grid 12) := box27686_29_gram2767_rightRows.map Grid.ofRows
private theorem box27686_29_gram2767_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2767_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2767_right := by decide +kernel

private def box27686_29_gram2768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2767_left.bind (run row27686Orientation.signs 29 0x826186b996b8967561758273984387a184a19671957186217621974061a581938273a6537653914363525371984043a7527387a175a1a471a371))).map Grid.toRows)
private def box27686_29_gram2768_run0 : Option (Grid 12) := box27686_29_gram2768_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2768_run0_eq : (box27686_29_gram2767_left.bind (run row27686Orientation.signs 29 0x826186b996b8967561758273984387a184a19671957186217621974061a581938273a6537653914363525371984043a7527387a175a1a471a371)) = box27686_29_gram2768_run0 := by decide +kernel

private theorem box27686_29_gram2768_run : box27686_29_gram2767_left.bind (run row27686Orientation.signs 29 0x826186b996b8967561758273984387a184a19671957186217621974061a581938273a6537653914363525371984043a7527387a175a1a471a371) = box27686_29_gram2768_run0 :=
  box27686_29_gram2768_run0_eq

def box27686_29_gram2768 : Tree 12 := .close 29 0x826186b996b8967561758273984387a184a19671957186217621974061a581938273a6537653914363525371984043a7527387a175a1a471a371
private theorem box27686_29_gram2768_checked : box27686_29_gram2768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2767_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2768_run (by decide +kernel)

private def box27686_29_gram2769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2767_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b89675617582738073984387a184a1957197418621762161a581938273a6537653984391436352537143a7527387a175a182a1a471a371))).map Grid.toRows)
private def box27686_29_gram2769_run0 : Option (Grid 12) := box27686_29_gram2769_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2769_run0_eq : (box27686_29_gram2767_right.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b89675617582738073984387a184a1957197418621762161a581938273a6537653984391436352537143a7527387a175a182a1a471a371)) = box27686_29_gram2769_run0 := by decide +kernel

private def box27686_29_gram2769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2769_run0.bind (run row27686Orientation.signs 2 0x60826072))).map Grid.toRows)
private def box27686_29_gram2769_run32 : Option (Grid 12) := box27686_29_gram2769_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2769_run32_eq : (box27686_29_gram2769_run0.bind (run row27686Orientation.signs 2 0x60826072)) = box27686_29_gram2769_run32 := by decide +kernel

private theorem box27686_29_gram2769_run : box27686_29_gram2767_right.bind (run row27686Orientation.signs 34 0x6082607276816081826186b996b89675617582738073984387a184a1957197418621762161a581938273a6537653984391436352537143a7527387a175a182a1a471a371) = box27686_29_gram2769_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x6082607276816081826186b996b89675617582738073984387a184a1957197418621762161a581938273a6537653984391436352537143a7527387a175a182a1a471a371 box27686_29_gram2769_run0_eq (box27686_29_gram2769_run32_eq)

def box27686_29_gram2769 : Tree 12 := .close 34 0x6082607276816081826186b996b89675617582738073984387a184a1957197418621762161a581938273a6537653984391436352537143a7527387a175a182a1a471a371
private theorem box27686_29_gram2769_checked : box27686_29_gram2769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2767_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2769_run (by decide +kernel)

def box27686_29_gram2767 : Tree 12 := .split 26 0x637284717653637287a18193984384a098408493217380739143904340313270984084a743a787a380a3a073a371537132717031 1 10 (136203488554297) box27686_29_gram2768 box27686_29_gram2769
private theorem box27686_29_gram2767_checked : box27686_29_gram2767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2763_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2767_run box27686_29_gram2767_left_eq box27686_29_gram2767_right_eq box27686_29_gram2768_checked box27686_29_gram2769_checked

def box27686_29_gram2763 : Tree 12 := .split 7 0xa0519731507375a1a47163717031 3 7 (74241901894555) box27686_29_gram2764 box27686_29_gram2767
private theorem box27686_29_gram2763_checked : box27686_29_gram2763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2762_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2763_run box27686_29_gram2763_left_eq box27686_29_gram2763_right_eq box27686_29_gram2764_checked box27686_29_gram2767_checked

private def box27686_29_gram2770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2762_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram2770_run0 : Option (Grid 12) := box27686_29_gram2770_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2770_run0_eq : (box27686_29_gram2762_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031)) = box27686_29_gram2770_run0 := by decide +kernel

private theorem box27686_29_gram2770_run : box27686_29_gram2762_right.bind (run row27686Orientation.signs 9 0x76536372327043a7507375a1a471a3717031) = box27686_29_gram2770_run0 :=
  box27686_29_gram2770_run0_eq

private def box27686_29_gram2770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2770_run0 0 0 3 7 (74241901894555) false).map Grid.toRows)
private def box27686_29_gram2770_left : Option (Grid 12) := box27686_29_gram2770_leftRows.map Grid.ofRows
private theorem box27686_29_gram2770_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2770_run0 0 0 3 7 (74241901894555) false = box27686_29_gram2770_left := by decide +kernel

private def box27686_29_gram2770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2770_run0 0 0 3 7 (74241901894555) true).map Grid.toRows)
private def box27686_29_gram2770_right : Option (Grid 12) := box27686_29_gram2770_rightRows.map Grid.ofRows
private theorem box27686_29_gram2770_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2770_run0 0 0 3 7 (74241901894555) true = box27686_29_gram2770_right := by decide +kernel

private def box27686_29_gram2771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2770_left.bind (run row27686Orientation.signs 32 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a09840617581938073762184a0984061a587a1a62161a5a653765363529731a273827352732173807391439043a05150314031327084a743a787a36372a072a371537143717031))).map Grid.toRows)
private def box27686_29_gram2771_run0 : Option (Grid 12) := box27686_29_gram2771_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2771_run0_eq : (box27686_29_gram2770_left.bind (run row27686Orientation.signs 32 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a09840617581938073762184a0984061a587a1a62161a5a653765363529731a273827352732173807391439043a05150314031327084a743a787a36372a072a371537143717031)) = box27686_29_gram2771_run0 := by decide +kernel

private def box27686_29_gram2771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2771_run0.bind (run row27686Orientation.signs 32 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a0984061758193))).map Grid.toRows)
private def box27686_29_gram2771_run32 : Option (Grid 12) := box27686_29_gram2771_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2771_run32_eq : (box27686_29_gram2771_run0.bind (run row27686Orientation.signs 32 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a0984061758193)) = box27686_29_gram2771_run32 := by decide +kernel

private def box27686_29_gram2771_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2771_run32.bind (run row27686Orientation.signs 21 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6))).map Grid.toRows)
private def box27686_29_gram2771_run64 : Option (Grid 12) := box27686_29_gram2771_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2771_run64_eq : (box27686_29_gram2771_run32.bind (run row27686Orientation.signs 21 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6)) = box27686_29_gram2771_run64 := by decide +kernel

private theorem box27686_29_gram2771_run : box27686_29_gram2770_left.bind (run row27686Orientation.signs 85 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a09840617581938073762184a0984061a587a1a62161a5a653765363529731a273827352732173807391439043a05150314031327084a743a787a36372a072a371537143717031) = box27686_29_gram2771_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a09840617581938073762184a0984061a587a1a62161a5a653765363529731a273827352732173807391439043a05150314031327084a743a787a36372a072a371537143717031 box27686_29_gram2771_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a0984061758193 box27686_29_gram2771_run32_eq (box27686_29_gram2771_run64_eq))

private def box27686_29_gram2771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2771_run64 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2771_left : Option (Grid 12) := box27686_29_gram2771_leftRows.map Grid.ofRows
private theorem box27686_29_gram2771_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2771_run64 0 0 1 10 (136203488554297) false = box27686_29_gram2771_left := by decide +kernel

private def box27686_29_gram2771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2771_run64 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2771_right : Option (Grid 12) := box27686_29_gram2771_rightRows.map Grid.ofRows
private theorem box27686_29_gram2771_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2771_run64 0 0 1 10 (136203488554297) true = box27686_29_gram2771_right := by decide +kernel

private def box27686_29_gram2772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2771_left.bind (run row27686Orientation.signs 6 0x608280726072768182616031))).map Grid.toRows)
private def box27686_29_gram2772_run0 : Option (Grid 12) := box27686_29_gram2772_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2772_run0_eq : (box27686_29_gram2771_left.bind (run row27686Orientation.signs 6 0x608280726072768182616031)) = box27686_29_gram2772_run0 := by decide +kernel

private theorem box27686_29_gram2772_run : box27686_29_gram2771_left.bind (run row27686Orientation.signs 6 0x608280726072768182616031) = box27686_29_gram2772_run0 :=
  box27686_29_gram2772_run0_eq

def box27686_29_gram2772 : Tree 12 := .close 6 0x608280726072768182616031
private theorem box27686_29_gram2772_checked : box27686_29_gram2772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2771_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2772_run (by decide +kernel)

private def box27686_29_gram2773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2771_right.bind (run row27686Orientation.signs 6 0x608280726072768182616031))).map Grid.toRows)
private def box27686_29_gram2773_run0 : Option (Grid 12) := box27686_29_gram2773_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2773_run0_eq : (box27686_29_gram2771_right.bind (run row27686Orientation.signs 6 0x608280726072768182616031)) = box27686_29_gram2773_run0 := by decide +kernel

private theorem box27686_29_gram2773_run : box27686_29_gram2771_right.bind (run row27686Orientation.signs 6 0x608280726072768182616031) = box27686_29_gram2773_run0 :=
  box27686_29_gram2773_run0_eq

def box27686_29_gram2773 : Tree 12 := .close 6 0x608280726072768182616031
private theorem box27686_29_gram2773_checked : box27686_29_gram2773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2771_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2773_run (by decide +kernel)

def box27686_29_gram2771 : Tree 12 := .split 85 0x86b963b996b8b39898b6862186b996b898b696718261862186b996b898b6617582618621762186b998b6967182618621984086b998b661758193967182618621762184a0984086b961758193807387a19671762184a0984061758193807387a1762184a09840617581938073762184a0984061a587a1a62161a5a653765363529731a273827352732173807391439043a05150314031327084a743a787a36372a072a371537143717031 1 10 (136203488554297) box27686_29_gram2772 box27686_29_gram2773
private theorem box27686_29_gram2771_checked : box27686_29_gram2771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2770_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2771_run box27686_29_gram2771_left_eq box27686_29_gram2771_right_eq box27686_29_gram2772_checked box27686_29_gram2773_checked

private def box27686_29_gram2774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2770_right.bind (run row27686Orientation.signs 15 0x63525273217390436372403132a0327043a787a3a073a072a37153717031))).map Grid.toRows)
private def box27686_29_gram2774_run0 : Option (Grid 12) := box27686_29_gram2774_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2774_run0_eq : (box27686_29_gram2770_right.bind (run row27686Orientation.signs 15 0x63525273217390436372403132a0327043a787a3a073a072a37153717031)) = box27686_29_gram2774_run0 := by decide +kernel

private theorem box27686_29_gram2774_run : box27686_29_gram2770_right.bind (run row27686Orientation.signs 15 0x63525273217390436372403132a0327043a787a3a073a072a37153717031) = box27686_29_gram2774_run0 :=
  box27686_29_gram2774_run0_eq

private def box27686_29_gram2774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2774_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2774_left : Option (Grid 12) := box27686_29_gram2774_leftRows.map Grid.ofRows
private theorem box27686_29_gram2774_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2774_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2774_left := by decide +kernel

private def box27686_29_gram2774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2774_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2774_right : Option (Grid 12) := box27686_29_gram2774_rightRows.map Grid.ofRows
private theorem box27686_29_gram2774_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2774_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2774_right := by decide +kernel

private def box27686_29_gram2775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2774_left.bind (run row27686Orientation.signs 31 0x96b898b696718621762186b996756175827398439671957184719731762161a581939143a621984084a743a761a587a3a2738073a653765375a1a471a371))).map Grid.toRows)
private def box27686_29_gram2775_run0 : Option (Grid 12) := box27686_29_gram2775_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2775_run0_eq : (box27686_29_gram2774_left.bind (run row27686Orientation.signs 31 0x96b898b696718621762186b996756175827398439671957184719731762161a581939143a621984084a743a761a587a3a2738073a653765375a1a471a371)) = box27686_29_gram2775_run0 := by decide +kernel

private theorem box27686_29_gram2775_run : box27686_29_gram2774_left.bind (run row27686Orientation.signs 31 0x96b898b696718621762186b996756175827398439671957184719731762161a581939143a621984084a743a761a587a3a2738073a653765375a1a471a371) = box27686_29_gram2775_run0 :=
  box27686_29_gram2775_run0_eq

def box27686_29_gram2775 : Tree 12 := .close 31 0x96b898b696718621762186b996756175827398439671957184719731762161a581939143a621984084a743a761a587a3a2738073a653765375a1a471a371
private theorem box27686_29_gram2775_checked : box27686_29_gram2775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2774_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2775_run (by decide +kernel)

private def box27686_29_gram2776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2774_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762121a0984086b982a796756175807387a1967195718471a0519541973150317621984061a58193a27382738073a653765391439043635253714031984084a743a732a787a35273807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram2776_run0 : Option (Grid 12) := box27686_29_gram2776_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2776_run0_eq : (box27686_29_gram2774_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6617596718621762121a0984086b982a796756175807387a1967195718471a0519541973150317621984061a58193a27382738073a653765391439043635253714031984084a743a732a787a35273807387a175a154a1a471a371)) = box27686_29_gram2776_run0 := by decide +kernel

private def box27686_29_gram2776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2776_run0.bind (run row27686Orientation.signs 17 0x826186b996b898b6617596718621762121a0984086b982a796756175807387a19671))).map Grid.toRows)
private def box27686_29_gram2776_run32 : Option (Grid 12) := box27686_29_gram2776_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2776_run32_eq : (box27686_29_gram2776_run0.bind (run row27686Orientation.signs 17 0x826186b996b898b6617596718621762121a0984086b982a796756175807387a19671)) = box27686_29_gram2776_run32 := by decide +kernel

private theorem box27686_29_gram2776_run : box27686_29_gram2774_right.bind (run row27686Orientation.signs 49 0x826186b996b898b6617596718621762121a0984086b982a796756175807387a1967195718471a0519541973150317621984061a58193a27382738073a653765391439043635253714031984084a743a732a787a35273807387a175a154a1a471a371) = box27686_29_gram2776_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x826186b996b898b6617596718621762121a0984086b982a796756175807387a1967195718471a0519541973150317621984061a58193a27382738073a653765391439043635253714031984084a743a732a787a35273807387a175a154a1a471a371 box27686_29_gram2776_run0_eq (box27686_29_gram2776_run32_eq)

def box27686_29_gram2776 : Tree 12 := .close 49 0x826186b996b898b6617596718621762121a0984086b982a796756175807387a1967195718471a0519541973150317621984061a58193a27382738073a653765391439043635253714031984084a743a732a787a35273807387a175a154a1a471a371
private theorem box27686_29_gram2776_checked : box27686_29_gram2776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2774_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2776_run (by decide +kernel)

def box27686_29_gram2774 : Tree 12 := .split 15 0x63525273217390436372403132a0327043a787a3a073a072a37153717031 1 10 (136203488554297) box27686_29_gram2775 box27686_29_gram2776
private theorem box27686_29_gram2774_checked : box27686_29_gram2774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2770_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2774_run box27686_29_gram2774_left_eq box27686_29_gram2774_right_eq box27686_29_gram2775_checked box27686_29_gram2776_checked

def box27686_29_gram2770 : Tree 12 := .split 9 0x76536372327043a7507375a1a471a3717031 3 7 (74241901894555) box27686_29_gram2771 box27686_29_gram2774
private theorem box27686_29_gram2770_checked : box27686_29_gram2770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2762_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2770_run box27686_29_gram2770_left_eq box27686_29_gram2770_right_eq box27686_29_gram2771_checked box27686_29_gram2774_checked

def box27686_29_gram2762 : Tree 12 := .split 1 0x82a1 1 7 (-62419363790849) box27686_29_gram2763 box27686_29_gram2770
theorem box27686_29_gram2762_checked : box27686_29_gram2762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2746_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2762_run box27686_29_gram2762_left_eq box27686_29_gram2762_right_eq box27686_29_gram2763_checked box27686_29_gram2770_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

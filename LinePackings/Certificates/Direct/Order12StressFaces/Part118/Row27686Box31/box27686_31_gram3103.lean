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
private def box27686_31_gram3103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3102_left.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_31_gram3103_run0 : Option (Grid 12) := box27686_31_gram3103_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3103_run0_eq : (box27686_31_gram3102_left.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_31_gram3103_run0 := by decide +kernel

private theorem box27686_31_gram3103_run : box27686_31_gram3102_left.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_31_gram3103_run0 :=
  box27686_31_gram3103_run0_eq

private def box27686_31_gram3103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3103_run0 0 0 1 7 (-63048999460579) false).map Grid.toRows)
private def box27686_31_gram3103_left : Option (Grid 12) := box27686_31_gram3103_leftRows.map Grid.ofRows
private theorem box27686_31_gram3103_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3103_run0 0 0 1 7 (-63048999460579) false = box27686_31_gram3103_left := by decide +kernel

private def box27686_31_gram3103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3103_run0 0 0 1 7 (-63048999460579) true).map Grid.toRows)
private def box27686_31_gram3103_right : Option (Grid 12) := box27686_31_gram3103_rightRows.map Grid.ofRows
private theorem box27686_31_gram3103_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3103_run0 0 0 1 7 (-63048999460579) true = box27686_31_gram3103_right := by decide +kernel

private def box27686_31_gram3104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3103_left.bind (run row27686Orientation.signs 15 0x984084a08073a051403184a787a3a073507375a1a471a371637143717031))).map Grid.toRows)
private def box27686_31_gram3104_run0 : Option (Grid 12) := box27686_31_gram3104_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3104_run0_eq : (box27686_31_gram3103_left.bind (run row27686Orientation.signs 15 0x984084a08073a051403184a787a3a073507375a1a471a371637143717031)) = box27686_31_gram3104_run0 := by decide +kernel

private theorem box27686_31_gram3104_run : box27686_31_gram3103_left.bind (run row27686Orientation.signs 15 0x984084a08073a051403184a787a3a073507375a1a471a371637143717031) = box27686_31_gram3104_run0 :=
  box27686_31_gram3104_run0_eq

private def box27686_31_gram3104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3104_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3104_left : Option (Grid 12) := box27686_31_gram3104_leftRows.map Grid.ofRows
private theorem box27686_31_gram3104_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3104_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3104_left := by decide +kernel

private def box27686_31_gram3104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3104_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3104_right : Option (Grid 12) := box27686_31_gram3104_rightRows.map Grid.ofRows
private theorem box27686_31_gram3104_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3104_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3104_right := by decide +kernel

private def box27686_31_gram3105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3104_left.bind (run row27686Orientation.signs 17 0x637281932173765398438471327087a38493819391436372a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram3105_run0 : Option (Grid 12) := box27686_31_gram3105_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3105_run0_eq : (box27686_31_gram3104_left.bind (run row27686Orientation.signs 17 0x637281932173765398438471327087a38493819391436372a3715371437170313270)) = box27686_31_gram3105_run0 := by decide +kernel

private theorem box27686_31_gram3105_run : box27686_31_gram3104_left.bind (run row27686Orientation.signs 17 0x637281932173765398438471327087a38493819391436372a3715371437170313270) = box27686_31_gram3105_run0 :=
  box27686_31_gram3105_run0_eq

private def box27686_31_gram3105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3105_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3105_left : Option (Grid 12) := box27686_31_gram3105_leftRows.map Grid.ofRows
private theorem box27686_31_gram3105_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3105_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3105_left := by decide +kernel

private def box27686_31_gram3105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3105_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3105_right : Option (Grid 12) := box27686_31_gram3105_rightRows.map Grid.ofRows
private theorem box27686_31_gram3105_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3105_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3105_right := by decide +kernel

private def box27686_31_gram3106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3105_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b86175967186217621984061759174978382738073763287a184a1974061a581939173a65376539143904363525371403132a043a797835273a07387a175a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3106_run0 : Option (Grid 12) := box27686_31_gram3106_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3106_run0_eq : (box27686_31_gram3105_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b86175967186217621984061759174978382738073763287a184a1974061a581939173a65376539143904363525371403132a043a797835273a07387a175a1a471a371a051)) = box27686_31_gram3106_run0 := by decide +kernel

private def box27686_31_gram3106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3106_run0.bind (run row27686Orientation.signs 9 0x6082607276816081826186b996b861759671))).map Grid.toRows)
private def box27686_31_gram3106_run32 : Option (Grid 12) := box27686_31_gram3106_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3106_run32_eq : (box27686_31_gram3106_run0.bind (run row27686Orientation.signs 9 0x6082607276816081826186b996b861759671)) = box27686_31_gram3106_run32 := by decide +kernel

private theorem box27686_31_gram3106_run : box27686_31_gram3105_left.bind (run row27686Orientation.signs 41 0x6082607276816081826186b996b86175967186217621984061759174978382738073763287a184a1974061a581939173a65376539143904363525371403132a043a797835273a07387a175a1a471a371a051) = box27686_31_gram3106_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x6082607276816081826186b996b86175967186217621984061759174978382738073763287a184a1974061a581939173a65376539143904363525371403132a043a797835273a07387a175a1a471a371a051 box27686_31_gram3106_run0_eq (box27686_31_gram3106_run32_eq)

def box27686_31_gram3106 : Tree 12 := .close 41 0x6082607276816081826186b996b86175967186217621984061759174978382738073763287a184a1974061a581939173a65376539143904363525371403132a043a797835273a07387a175a1a471a371a051
private theorem box27686_31_gram3106_checked : box27686_31_gram3106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3105_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3106_run (by decide +kernel)

private def box27686_31_gram3107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3105_right.bind (run row27686Orientation.signs 32 0x8162826186b996b8967561759671957186217621984061a5978382738073765387a184a1a621974061a58193a6539143904363525371403143a79783a273527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3107_run0 : Option (Grid 12) := box27686_31_gram3107_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3107_run0_eq : (box27686_31_gram3105_right.bind (run row27686Orientation.signs 32 0x8162826186b996b8967561759671957186217621984061a5978382738073765387a184a1a621974061a58193a6539143904363525371403143a79783a273527375a182a1a471a371)) = box27686_31_gram3107_run0 := by decide +kernel

private def box27686_31_gram3107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3107_run0.bind (run row27686Orientation.signs 4 0x8162826186b996b8))).map Grid.toRows)
private def box27686_31_gram3107_run32 : Option (Grid 12) := box27686_31_gram3107_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3107_run32_eq : (box27686_31_gram3107_run0.bind (run row27686Orientation.signs 4 0x8162826186b996b8)) = box27686_31_gram3107_run32 := by decide +kernel

private theorem box27686_31_gram3107_run : box27686_31_gram3105_right.bind (run row27686Orientation.signs 36 0x8162826186b996b8967561759671957186217621984061a5978382738073765387a184a1a621974061a58193a6539143904363525371403143a79783a273527375a182a1a471a371) = box27686_31_gram3107_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x8162826186b996b8967561759671957186217621984061a5978382738073765387a184a1a621974061a58193a6539143904363525371403143a79783a273527375a182a1a471a371 box27686_31_gram3107_run0_eq (box27686_31_gram3107_run32_eq)

def box27686_31_gram3107 : Tree 12 := .close 36 0x8162826186b996b8967561759671957186217621984061a5978382738073765387a184a1a621974061a58193a6539143904363525371403143a79783a273527375a182a1a471a371
private theorem box27686_31_gram3107_checked : box27686_31_gram3107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3105_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3107_run (by decide +kernel)

def box27686_31_gram3105 : Tree 12 := .split 17 0x637281932173765398438471327087a38493819391436372a3715371437170313270 1 10 (125664754436259) box27686_31_gram3106 box27686_31_gram3107
private theorem box27686_31_gram3105_checked : box27686_31_gram3105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3104_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3105_run box27686_31_gram3105_left_eq box27686_31_gram3105_right_eq box27686_31_gram3106_checked box27686_31_gram3107_checked

private def box27686_31_gram3108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3104_right.bind (run row27686Orientation.signs 17 0x63727653847181932173914363723270984043a787a38493a3716371537132717031))).map Grid.toRows)
private def box27686_31_gram3108_run0 : Option (Grid 12) := box27686_31_gram3108_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3108_run0_eq : (box27686_31_gram3104_right.bind (run row27686Orientation.signs 17 0x63727653847181932173914363723270984043a787a38493a3716371537132717031)) = box27686_31_gram3108_run0 := by decide +kernel

private theorem box27686_31_gram3108_run : box27686_31_gram3104_right.bind (run row27686Orientation.signs 17 0x63727653847181932173914363723270984043a787a38493a3716371537132717031) = box27686_31_gram3108_run0 :=
  box27686_31_gram3108_run0_eq

private def box27686_31_gram3108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3108_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3108_left : Option (Grid 12) := box27686_31_gram3108_leftRows.map Grid.ofRows
private theorem box27686_31_gram3108_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3108_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3108_left := by decide +kernel

private def box27686_31_gram3108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3108_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3108_right : Option (Grid 12) := box27686_31_gram3108_rightRows.map Grid.ofRows
private theorem box27686_31_gram3108_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3108_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3108_right := by decide +kernel

private def box27686_31_gram3109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3108_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696756175819397838273917387a19671957187418621762121a0984096b86175917481939783827391738073763287a184a1a051503186219840974061a58493819397839173a65376539143904363525371403143a787a39783a27382735273807387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3109_run0 : Option (Grid 12) := box27686_31_gram3109_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3109_run0_eq : (box27686_31_gram3108_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696756175819397838273917387a19671957187418621762121a0984096b86175917481939783827391738073763287a184a1a051503186219840974061a58493819397839173a65376539143904363525371403143a787a39783a27382735273807387a175a184a182a1a471a371)) = box27686_31_gram3109_run0 := by decide +kernel

private def box27686_31_gram3109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3109_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b696756175819397838273917387a19671957187418621762121a0984096b861759174819397838273917380737632))).map Grid.toRows)
private def box27686_31_gram3109_run32 : Option (Grid 12) := box27686_31_gram3109_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3109_run32_eq : (box27686_31_gram3109_run0.bind (run row27686Orientation.signs 27 0x862186b996b898b696756175819397838273917387a19671957187418621762121a0984096b861759174819397838273917380737632)) = box27686_31_gram3109_run32 := by decide +kernel

private theorem box27686_31_gram3109_run : box27686_31_gram3108_left.bind (run row27686Orientation.signs 59 0x862186b996b898b696756175819397838273917387a19671957187418621762121a0984096b86175917481939783827391738073763287a184a1a051503186219840974061a58493819397839173a65376539143904363525371403143a787a39783a27382735273807387a175a184a182a1a471a371) = box27686_31_gram3109_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x862186b996b898b696756175819397838273917387a19671957187418621762121a0984096b86175917481939783827391738073763287a184a1a051503186219840974061a58493819397839173a65376539143904363525371403143a787a39783a27382735273807387a175a184a182a1a471a371 box27686_31_gram3109_run0_eq (box27686_31_gram3109_run32_eq)

def box27686_31_gram3109 : Tree 12 := .close 59 0x862186b996b898b696756175819397838273917387a19671957187418621762121a0984096b86175917481939783827391738073763287a184a1a051503186219840974061a58493819397839173a65376539143904363525371403143a787a39783a27382735273807387a175a184a182a1a471a371
private theorem box27686_31_gram3109_checked : box27686_31_gram3109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3108_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3109_run (by decide +kernel)

private def box27686_31_gram3110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3108_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759671957186217621984061a597838273807387a184a1a621974061a584938193a65376539143904363525371403143a79783a273527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3110_run0 : Option (Grid 12) := box27686_31_gram3110_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3110_run0_eq : (box27686_31_gram3108_right.bind (run row27686Orientation.signs 32 0x826186b996b8967561759671957186217621984061a597838273807387a184a1a621974061a584938193a65376539143904363525371403143a79783a273527375a182a1a471a371)) = box27686_31_gram3110_run0 := by decide +kernel

private def box27686_31_gram3110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3110_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675))).map Grid.toRows)
private def box27686_31_gram3110_run32 : Option (Grid 12) := box27686_31_gram3110_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3110_run32_eq : (box27686_31_gram3110_run0.bind (run row27686Orientation.signs 4 0x826186b996b89675)) = box27686_31_gram3110_run32 := by decide +kernel

private theorem box27686_31_gram3110_run : box27686_31_gram3108_right.bind (run row27686Orientation.signs 36 0x826186b996b8967561759671957186217621984061a597838273807387a184a1a621974061a584938193a65376539143904363525371403143a79783a273527375a182a1a471a371) = box27686_31_gram3110_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b8967561759671957186217621984061a597838273807387a184a1a621974061a584938193a65376539143904363525371403143a79783a273527375a182a1a471a371 box27686_31_gram3110_run0_eq (box27686_31_gram3110_run32_eq)

def box27686_31_gram3110 : Tree 12 := .close 36 0x826186b996b8967561759671957186217621984061a597838273807387a184a1a621974061a584938193a65376539143904363525371403143a79783a273527375a182a1a471a371
private theorem box27686_31_gram3110_checked : box27686_31_gram3110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3108_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3110_run (by decide +kernel)

def box27686_31_gram3108 : Tree 12 := .split 17 0x63727653847181932173914363723270984043a787a38493a3716371537132717031 1 10 (125664754436259) box27686_31_gram3109 box27686_31_gram3110
private theorem box27686_31_gram3108_checked : box27686_31_gram3108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3104_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3108_run box27686_31_gram3108_left_eq box27686_31_gram3108_right_eq box27686_31_gram3109_checked box27686_31_gram3110_checked

def box27686_31_gram3104 : Tree 12 := .split 15 0x984084a08073a051403184a787a3a073507375a1a471a371637143717031 3 7 (74960377582070) box27686_31_gram3105 box27686_31_gram3108
private theorem box27686_31_gram3104_checked : box27686_31_gram3104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3103_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3104_run box27686_31_gram3104_left_eq box27686_31_gram3104_right_eq box27686_31_gram3105_checked box27686_31_gram3108_checked

private def box27686_31_gram3111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3103_right.bind (run row27686Orientation.signs 11 0x403184a743a787a380a3a07375a1a471a37143717031))).map Grid.toRows)
private def box27686_31_gram3111_run0 : Option (Grid 12) := box27686_31_gram3111_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3111_run0_eq : (box27686_31_gram3103_right.bind (run row27686Orientation.signs 11 0x403184a743a787a380a3a07375a1a471a37143717031)) = box27686_31_gram3111_run0 := by decide +kernel

private theorem box27686_31_gram3111_run : box27686_31_gram3103_right.bind (run row27686Orientation.signs 11 0x403184a743a787a380a3a07375a1a471a37143717031) = box27686_31_gram3111_run0 :=
  box27686_31_gram3111_run0_eq

private def box27686_31_gram3111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3111_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3111_left : Option (Grid 12) := box27686_31_gram3111_leftRows.map Grid.ofRows
private theorem box27686_31_gram3111_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3111_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3111_left := by decide +kernel

private def box27686_31_gram3111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3111_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3111_right : Option (Grid 12) := box27686_31_gram3111_rightRows.map Grid.ofRows
private theorem box27686_31_gram3111_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3111_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3111_right := by decide +kernel

private def box27686_31_gram3112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3111_left.bind (run row27686Orientation.signs 19 0x819384a0984084a784932173807391439043637240313270984087a3a072a371537143717031))).map Grid.toRows)
private def box27686_31_gram3112_run0 : Option (Grid 12) := box27686_31_gram3112_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3112_run0_eq : (box27686_31_gram3111_left.bind (run row27686Orientation.signs 19 0x819384a0984084a784932173807391439043637240313270984087a3a072a371537143717031)) = box27686_31_gram3112_run0 := by decide +kernel

private theorem box27686_31_gram3112_run : box27686_31_gram3111_left.bind (run row27686Orientation.signs 19 0x819384a0984084a784932173807391439043637240313270984087a3a072a371537143717031) = box27686_31_gram3112_run0 :=
  box27686_31_gram3112_run0_eq

private def box27686_31_gram3112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3112_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3112_left : Option (Grid 12) := box27686_31_gram3112_leftRows.map Grid.ofRows
private theorem box27686_31_gram3112_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3112_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3112_left := by decide +kernel

private def box27686_31_gram3112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3112_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3112_right : Option (Grid 12) := box27686_31_gram3112_rightRows.map Grid.ofRows
private theorem box27686_31_gram3112_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3112_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3112_right := by decide +kernel

private def box27686_31_gram3113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3112_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a073a653765391439043635253714031984043a797838273527387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3113_run0 : Option (Grid 12) := box27686_31_gram3113_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3113_run0_eq : (box27686_31_gram3112_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a073a653765391439043635253714031984043a797838273527387a175a184a182a1a471a371)) = box27686_31_gram3113_run0 := by decide +kernel

private def box27686_31_gram3113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3113_run0.bind (run row27686Orientation.signs 9 0x98b6967186217621984086b996b8617598a3))).map Grid.toRows)
private def box27686_31_gram3113_run32 : Option (Grid 12) := box27686_31_gram3113_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3113_run32_eq : (box27686_31_gram3113_run0.bind (run row27686Orientation.signs 9 0x98b6967186217621984086b996b8617598a3)) = box27686_31_gram3113_run32 := by decide +kernel

private theorem box27686_31_gram3113_run : box27686_31_gram3112_left.bind (run row27686Orientation.signs 41 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a073a653765391439043635253714031984043a797838273527387a175a184a182a1a471a371) = box27686_31_gram3113_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a073a653765391439043635253714031984043a797838273527387a175a184a182a1a471a371 box27686_31_gram3113_run0_eq (box27686_31_gram3113_run32_eq)

def box27686_31_gram3113 : Tree 12 := .close 41 0x98b6967186217621984086b996b8617598a397838273807387a184a19671973186217621a94061a584938193a073a653765391439043635253714031984043a797838273527387a175a184a182a1a471a371
private theorem box27686_31_gram3113_checked : box27686_31_gram3113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3112_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3113_run (by decide +kernel)

private def box27686_31_gram3114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3112_right.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a787a3527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3114_run0 : Option (Grid 12) := box27686_31_gram3114_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3114_run0_eq : (box27686_31_gram3112_right.bind (run row27686Orientation.signs 32 0x409898b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a787a3527375a182a1a471a371)) = box27686_31_gram3114_run0 := by decide +kernel

private def box27686_31_gram3114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3114_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_31_gram3114_run32 : Option (Grid 12) := box27686_31_gram3114_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3114_run32_eq : (box27686_31_gram3114_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_31_gram3114_run32 := by decide +kernel

private theorem box27686_31_gram3114_run : box27686_31_gram3112_right.bind (run row27686Orientation.signs 34 0x409898b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a787a3527375a182a1a471a371) = box27686_31_gram3114_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a787a3527375a182a1a471a371 box27686_31_gram3114_run0_eq (box27686_31_gram3114_run32_eq)

def box27686_31_gram3114 : Tree 12 := .close 34 0x409898b696718621762186b996b8967561758273984387a184a19671957197318621762161a581938273a6537653914363525371984043a787a3527375a182a1a471a371
private theorem box27686_31_gram3114_checked : box27686_31_gram3114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3112_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3114_run (by decide +kernel)

def box27686_31_gram3112 : Tree 12 := .split 19 0x819384a0984084a784932173807391439043637240313270984087a3a072a371537143717031 1 10 (125664754436259) box27686_31_gram3113 box27686_31_gram3114
private theorem box27686_31_gram3112_checked : box27686_31_gram3112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3111_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3112_run box27686_31_gram3112_left_eq box27686_31_gram3112_right_eq box27686_31_gram3113_checked box27686_31_gram3114_checked

private def box27686_31_gram3115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3111_right.bind (run row27686Orientation.signs 22 0x637284a0819321738073765391433270984084a743a787a38493a07380736372a072a3715371703132709840))).map Grid.toRows)
private def box27686_31_gram3115_run0 : Option (Grid 12) := box27686_31_gram3115_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3115_run0_eq : (box27686_31_gram3111_right.bind (run row27686Orientation.signs 22 0x637284a0819321738073765391433270984084a743a787a38493a07380736372a072a3715371703132709840)) = box27686_31_gram3115_run0 := by decide +kernel

private theorem box27686_31_gram3115_run : box27686_31_gram3111_right.bind (run row27686Orientation.signs 22 0x637284a0819321738073765391433270984084a743a787a38493a07380736372a072a3715371703132709840) = box27686_31_gram3115_run0 :=
  box27686_31_gram3115_run0_eq

private def box27686_31_gram3115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3115_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3115_left : Option (Grid 12) := box27686_31_gram3115_leftRows.map Grid.ofRows
private theorem box27686_31_gram3115_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3115_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3115_left := by decide +kernel

private def box27686_31_gram3115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3115_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3115_right : Option (Grid 12) := box27686_31_gram3115_rightRows.map Grid.ofRows
private theorem box27686_31_gram3115_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3115_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3115_right := by decide +kernel

private def box27686_31_gram3116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3115_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a94061a5849381938273a65376539143904363525371403132a0984043a75273a07387a175a184a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3116_run0 : Option (Grid 12) := box27686_31_gram3116_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3116_run0_eq : (box27686_31_gram3115_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a94061a5849381938273a65376539143904363525371403132a0984043a75273a07387a175a184a182a1a471a371)) = box27686_31_gram3116_run0 := by decide +kernel

private def box27686_31_gram3116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3116_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b66375967186217621984096b86175))).map Grid.toRows)
private def box27686_31_gram3116_run32 : Option (Grid 12) := box27686_31_gram3116_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3116_run32_eq : (box27686_31_gram3116_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b66375967186217621984096b86175)) = box27686_31_gram3116_run32 := by decide +kernel

private theorem box27686_31_gram3116_run : box27686_31_gram3115_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a94061a5849381938273a65376539143904363525371403132a0984043a75273a07387a175a184a182a1a471a371) = box27686_31_gram3116_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a94061a5849381938273a65376539143904363525371403132a0984043a75273a07387a175a184a182a1a471a371 box27686_31_gram3116_run0_eq (box27686_31_gram3116_run32_eq)

def box27686_31_gram3116 : Tree 12 := .close 43 0x63b996b8b39898b66375967186217621984096b8617598a397838273807387a184a1973186217621a94061a5849381938273a65376539143904363525371403132a0984043a75273a07387a175a184a182a1a471a371
private theorem box27686_31_gram3116_checked : box27686_31_gram3116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3115_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3116_run (by decide +kernel)

private def box27686_31_gram3117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3115_right.bind (run row27686Orientation.signs 27 0x86b996b898b696718621762161758273984387a184a197317621984061a58193a653765391436352537143a7527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram3117_run0 : Option (Grid 12) := box27686_31_gram3117_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3117_run0_eq : (box27686_31_gram3115_right.bind (run row27686Orientation.signs 27 0x86b996b898b696718621762161758273984387a184a197317621984061a58193a653765391436352537143a7527375a182a1a471a371)) = box27686_31_gram3117_run0 := by decide +kernel

private theorem box27686_31_gram3117_run : box27686_31_gram3115_right.bind (run row27686Orientation.signs 27 0x86b996b898b696718621762161758273984387a184a197317621984061a58193a653765391436352537143a7527375a182a1a471a371) = box27686_31_gram3117_run0 :=
  box27686_31_gram3117_run0_eq

def box27686_31_gram3117 : Tree 12 := .close 27 0x86b996b898b696718621762161758273984387a184a197317621984061a58193a653765391436352537143a7527375a182a1a471a371
private theorem box27686_31_gram3117_checked : box27686_31_gram3117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3115_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3117_run (by decide +kernel)

def box27686_31_gram3115 : Tree 12 := .split 22 0x637284a0819321738073765391433270984084a743a787a38493a07380736372a072a3715371703132709840 1 10 (125664754436259) box27686_31_gram3116 box27686_31_gram3117
private theorem box27686_31_gram3115_checked : box27686_31_gram3115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3111_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3115_run box27686_31_gram3115_left_eq box27686_31_gram3115_right_eq box27686_31_gram3116_checked box27686_31_gram3117_checked

def box27686_31_gram3111 : Tree 12 := .split 11 0x403184a743a787a380a3a07375a1a471a37143717031 3 7 (74960377582070) box27686_31_gram3112 box27686_31_gram3115
private theorem box27686_31_gram3111_checked : box27686_31_gram3111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3103_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3111_run box27686_31_gram3111_left_eq box27686_31_gram3111_right_eq box27686_31_gram3112_checked box27686_31_gram3115_checked

def box27686_31_gram3103 : Tree 12 := .split 3 0x43a7a471a371 1 7 (-63048999460579) box27686_31_gram3104 box27686_31_gram3111
theorem box27686_31_gram3103_checked : box27686_31_gram3103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3102_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3103_run box27686_31_gram3103_left_eq box27686_31_gram3103_right_eq box27686_31_gram3104_checked box27686_31_gram3111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

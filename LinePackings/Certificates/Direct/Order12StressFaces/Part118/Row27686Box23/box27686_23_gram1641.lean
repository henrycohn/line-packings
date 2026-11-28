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
private def box27686_23_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1631_right.bind (run row27686Orientation.signs 20 0x2130321061a52173a6212130321061a52173a6212130321061a5a6212130321043a761a5a2732173))).map Grid.toRows)
private def box27686_23_gram1641_run0 : Option (Grid 12) := box27686_23_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1641_run0_eq : (box27686_23_gram1631_right.bind (run row27686Orientation.signs 20 0x2130321061a52173a6212130321061a52173a6212130321061a5a6212130321043a761a5a2732173)) = box27686_23_gram1641_run0 := by decide +kernel

private theorem box27686_23_gram1641_run : box27686_23_gram1631_right.bind (run row27686Orientation.signs 20 0x2130321061a52173a6212130321061a52173a6212130321061a5a6212130321043a761a5a2732173) = box27686_23_gram1641_run0 :=
  box27686_23_gram1641_run0_eq

private def box27686_23_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1641_run0 0 0 1 7 (-37428029159915) false).map Grid.toRows)
private def box27686_23_gram1641_left : Option (Grid 12) := box27686_23_gram1641_leftRows.map Grid.ofRows
private theorem box27686_23_gram1641_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1641_run0 0 0 1 7 (-37428029159915) false = box27686_23_gram1641_left := by decide +kernel

private def box27686_23_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1641_run0 0 0 1 7 (-37428029159915) true).map Grid.toRows)
private def box27686_23_gram1641_right : Option (Grid 12) := box27686_23_gram1641_rightRows.map Grid.ofRows
private theorem box27686_23_gram1641_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1641_run0 0 0 1 7 (-37428029159915) true = box27686_23_gram1641_right := by decide +kernel

private def box27686_23_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1641_left.bind (run row27686Orientation.signs 3 0x437170317621))).map Grid.toRows)
private def box27686_23_gram1642_run0 : Option (Grid 12) := box27686_23_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1642_run0_eq : (box27686_23_gram1641_left.bind (run row27686Orientation.signs 3 0x437170317621)) = box27686_23_gram1642_run0 := by decide +kernel

private theorem box27686_23_gram1642_run : box27686_23_gram1641_left.bind (run row27686Orientation.signs 3 0x437170317621) = box27686_23_gram1642_run0 :=
  box27686_23_gram1642_run0_eq

private def box27686_23_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1642_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1642_left : Option (Grid 12) := box27686_23_gram1642_leftRows.map Grid.ofRows
private theorem box27686_23_gram1642_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1642_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1642_left := by decide +kernel

private def box27686_23_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1642_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1642_right : Option (Grid 12) := box27686_23_gram1642_rightRows.map Grid.ofRows
private theorem box27686_23_gram1642_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1642_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1642_right := by decide +kernel

private def box27686_23_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1642_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6984096b884a798b687a18621984084a78173807387a1817387a196719731914061a582a38273817391434031a62143a787a3a27382a1a471a371))).map Grid.toRows)
private def box27686_23_gram1643_run0 : Option (Grid 12) := box27686_23_gram1643_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1643_run0_eq : (box27686_23_gram1642_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6984096b884a798b687a18621984084a78173807387a1817387a196719731914061a582a38273817391434031a62143a787a3a27382a1a471a371)) = box27686_23_gram1643_run0 := by decide +kernel

private def box27686_23_gram1643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1643_run0.bind (run row27686Orientation.signs 7 0x96b898b696b898b696b898b696b8))).map Grid.toRows)
private def box27686_23_gram1643_run32 : Option (Grid 12) := box27686_23_gram1643_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1643_run32_eq : (box27686_23_gram1643_run0.bind (run row27686Orientation.signs 7 0x96b898b696b898b696b898b696b8)) = box27686_23_gram1643_run32 := by decide +kernel

private theorem box27686_23_gram1643_run : box27686_23_gram1642_left.bind (run row27686Orientation.signs 39 0x96b898b696b898b696b898b696b898b696b898b6984096b884a798b687a18621984084a78173807387a1817387a196719731914061a582a38273817391434031a62143a787a3a27382a1a471a371) = box27686_23_gram1643_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b696b898b696b898b696b898b696b898b6984096b884a798b687a18621984084a78173807387a1817387a196719731914061a582a38273817391434031a62143a787a3a27382a1a471a371 box27686_23_gram1643_run0_eq (box27686_23_gram1643_run32_eq)

private def box27686_23_gram1643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1643_run32 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1643_left : Option (Grid 12) := box27686_23_gram1643_leftRows.map Grid.ofRows
private theorem box27686_23_gram1643_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1643_run32 0 0 3 7 (36596557064230) false = box27686_23_gram1643_left := by decide +kernel

private def box27686_23_gram1643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1643_run32 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1643_right : Option (Grid 12) := box27686_23_gram1643_rightRows.map Grid.ofRows
private theorem box27686_23_gram1643_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1643_run32 0 0 3 7 (36596557064230) true = box27686_23_gram1643_right := by decide +kernel

private def box27686_23_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1643_left.bind (run row27686Orientation.signs 28 0x826186b996b898b68173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439671a371437197317031))).map Grid.toRows)
private def box27686_23_gram1644_run0 : Option (Grid 12) := box27686_23_gram1644_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1644_run0_eq : (box27686_23_gram1643_left.bind (run row27686Orientation.signs 28 0x826186b996b898b68173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439671a371437197317031)) = box27686_23_gram1644_run0 := by decide +kernel

private theorem box27686_23_gram1644_run : box27686_23_gram1643_left.bind (run row27686Orientation.signs 28 0x826186b996b898b68173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439671a371437197317031) = box27686_23_gram1644_run0 :=
  box27686_23_gram1644_run0_eq

def box27686_23_gram1644 : Tree 12 := .close 28 0x826186b996b898b68173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439671a371437197317031
private theorem box27686_23_gram1644_checked : box27686_23_gram1644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1643_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1644_run (by decide +kernel)

private def box27686_23_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1643_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031))).map Grid.toRows)
private def box27686_23_gram1645_run0 : Option (Grid 12) := box27686_23_gram1645_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1645_run0_eq : (box27686_23_gram1643_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031)) = box27686_23_gram1645_run0 := by decide +kernel

private theorem box27686_23_gram1645_run : box27686_23_gram1643_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031) = box27686_23_gram1645_run0 :=
  box27686_23_gram1645_run0_eq

def box27686_23_gram1645 : Tree 12 := .close 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031
private theorem box27686_23_gram1645_checked : box27686_23_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1643_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1645_run (by decide +kernel)

def box27686_23_gram1643 : Tree 12 := .split 39 0x96b898b696b898b696b898b696b898b696b898b6984096b884a798b687a18621984084a78173807387a1817387a196719731914061a582a38273817391434031a62143a787a3a27382a1a471a371 3 7 (36596557064230) box27686_23_gram1644 box27686_23_gram1645
private theorem box27686_23_gram1643_checked : box27686_23_gram1643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1642_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1643_run box27686_23_gram1643_left_eq box27686_23_gram1643_right_eq box27686_23_gram1644_checked box27686_23_gram1645_checked

private def box27686_23_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1642_right.bind (run row27686Orientation.signs 4 0x537175a154a1a471))).map Grid.toRows)
private def box27686_23_gram1646_run0 : Option (Grid 12) := box27686_23_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1646_run0_eq : (box27686_23_gram1642_right.bind (run row27686Orientation.signs 4 0x537175a154a1a471)) = box27686_23_gram1646_run0 := by decide +kernel

private theorem box27686_23_gram1646_run : box27686_23_gram1642_right.bind (run row27686Orientation.signs 4 0x537175a154a1a471) = box27686_23_gram1646_run0 :=
  box27686_23_gram1646_run0_eq

private def box27686_23_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1646_run0 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1646_left : Option (Grid 12) := box27686_23_gram1646_leftRows.map Grid.ofRows
private theorem box27686_23_gram1646_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1646_run0 0 0 3 7 (36596557064230) false = box27686_23_gram1646_left := by decide +kernel

private def box27686_23_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1646_run0 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1646_right : Option (Grid 12) := box27686_23_gram1646_rightRows.map Grid.ofRows
private theorem box27686_23_gram1646_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1646_run0 0 0 3 7 (36596557064230) true = box27686_23_gram1646_right := by decide +kernel

private def box27686_23_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1646_left.bind (run row27686Orientation.signs 32 0x2130321061a58573217387a1a62186212130321061a575a3a27382738173217387a182a1914091434031a6212130321043a7957487a3a2732173a37153714371))).map Grid.toRows)
private def box27686_23_gram1647_run0 : Option (Grid 12) := box27686_23_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1647_run0_eq : (box27686_23_gram1646_left.bind (run row27686Orientation.signs 32 0x2130321061a58573217387a1a62186212130321061a575a3a27382738173217387a182a1914091434031a6212130321043a7957487a3a2732173a37153714371)) = box27686_23_gram1647_run0 := by decide +kernel

private theorem box27686_23_gram1647_run : box27686_23_gram1646_left.bind (run row27686Orientation.signs 32 0x2130321061a58573217387a1a62186212130321061a575a3a27382738173217387a182a1914091434031a6212130321043a7957487a3a2732173a37153714371) = box27686_23_gram1647_run0 :=
  box27686_23_gram1647_run0_eq

private def box27686_23_gram1647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1647_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1647_left : Option (Grid 12) := box27686_23_gram1647_leftRows.map Grid.ofRows
private theorem box27686_23_gram1647_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1647_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1647_left := by decide +kernel

private def box27686_23_gram1647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1647_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1647_right : Option (Grid 12) := box27686_23_gram1647_rightRows.map Grid.ofRows
private theorem box27686_23_gram1647_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1647_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1647_right := by decide +kernel

private def box27686_23_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1647_left.bind (run row27686Orientation.signs 32 0xa29898b682a3a2738273967186719731762192a0a9409140321086b998b6617587a375a3a27381732173a073985395439143904396719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_23_gram1648_run0 : Option (Grid 12) := box27686_23_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1648_run0_eq : (box27686_23_gram1647_left.bind (run row27686Orientation.signs 32 0xa29898b682a3a2738273967186719731762192a0a9409140321086b998b6617587a375a3a27381732173a073985395439143904396719571a4715471a37153714371973170317621)) = box27686_23_gram1648_run0 := by decide +kernel

private def box27686_23_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1648_run0.bind (run row27686Orientation.signs 4 0xa29898b682a3a273))).map Grid.toRows)
private def box27686_23_gram1648_run32 : Option (Grid 12) := box27686_23_gram1648_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1648_run32_eq : (box27686_23_gram1648_run0.bind (run row27686Orientation.signs 4 0xa29898b682a3a273)) = box27686_23_gram1648_run32 := by decide +kernel

private theorem box27686_23_gram1648_run : box27686_23_gram1647_left.bind (run row27686Orientation.signs 36 0xa29898b682a3a2738273967186719731762192a0a9409140321086b998b6617587a375a3a27381732173a073985395439143904396719571a4715471a37153714371973170317621) = box27686_23_gram1648_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa29898b682a3a2738273967186719731762192a0a9409140321086b998b6617587a375a3a27381732173a073985395439143904396719571a4715471a37153714371973170317621 box27686_23_gram1648_run0_eq (box27686_23_gram1648_run32_eq)

def box27686_23_gram1648 : Tree 12 := .close 36 0xa29898b682a3a2738273967186719731762192a0a9409140321086b998b6617587a375a3a27381732173a073985395439143904396719571a4715471a37153714371973170317621
private theorem box27686_23_gram1648_checked : box27686_23_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1647_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1648_run (by decide +kernel)

private def box27686_23_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1647_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637575a398539543967186715471537197317621213032106175957487a375a321739143a3715371437197317621))).map Grid.toRows)
private def box27686_23_gram1649_run0 : Option (Grid 12) := box27686_23_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1649_run0_eq : (box27686_23_gram1647_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637575a398539543967186715471537197317621213032106175957487a375a321739143a3715371437197317621)) = box27686_23_gram1649_run0 := by decide +kernel

private theorem box27686_23_gram1649_run : box27686_23_gram1647_right.bind (run row27686Orientation.signs 27 0x63b996b8b39898b6637575a398539543967186715471537197317621213032106175957487a375a321739143a3715371437197317621) = box27686_23_gram1649_run0 :=
  box27686_23_gram1649_run0_eq

def box27686_23_gram1649 : Tree 12 := .close 27 0x63b996b8b39898b6637575a398539543967186715471537197317621213032106175957487a375a321739143a3715371437197317621
private theorem box27686_23_gram1649_checked : box27686_23_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1647_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1649_run (by decide +kernel)

def box27686_23_gram1647 : Tree 12 := .split 32 0x2130321061a58573217387a1a62186212130321061a575a3a27382738173217387a182a1914091434031a6212130321043a7957487a3a2732173a37153714371 1 7 (-43121131988642) box27686_23_gram1648 box27686_23_gram1649
private theorem box27686_23_gram1647_checked : box27686_23_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1646_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1647_run box27686_23_gram1647_left_eq box27686_23_gram1647_right_eq box27686_23_gram1648_checked box27686_23_gram1649_checked

private def box27686_23_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1646_right.bind (run row27686Orientation.signs 24 0x217387a182a13210857382738173217387a19140321061a52173914390434031a621321043a7957487a3a2732173a371))).map Grid.toRows)
private def box27686_23_gram1650_run0 : Option (Grid 12) := box27686_23_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1650_run0_eq : (box27686_23_gram1646_right.bind (run row27686Orientation.signs 24 0x217387a182a13210857382738173217387a19140321061a52173914390434031a621321043a7957487a3a2732173a371)) = box27686_23_gram1650_run0 := by decide +kernel

private theorem box27686_23_gram1650_run : box27686_23_gram1646_right.bind (run row27686Orientation.signs 24 0x217387a182a13210857382738173217387a19140321061a52173914390434031a621321043a7957487a3a2732173a371) = box27686_23_gram1650_run0 :=
  box27686_23_gram1650_run0_eq

private def box27686_23_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1650_run0 0 0 1 7 (-43121131988642) false).map Grid.toRows)
private def box27686_23_gram1650_left : Option (Grid 12) := box27686_23_gram1650_leftRows.map Grid.ofRows
private theorem box27686_23_gram1650_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1650_run0 0 0 1 7 (-43121131988642) false = box27686_23_gram1650_left := by decide +kernel

private def box27686_23_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1650_run0 0 0 1 7 (-43121131988642) true).map Grid.toRows)
private def box27686_23_gram1650_right : Option (Grid 12) := box27686_23_gram1650_rightRows.map Grid.ofRows
private theorem box27686_23_gram1650_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1650_run0 0 0 1 7 (-43121131988642) true = box27686_23_gram1650_right := by decide +kernel

private def box27686_23_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1650_left.bind (run row27686Orientation.signs 32 0x409898b698738073967186718471973140317621984086b984a798b6617587a380a381732173a073985395439143904375a196719571a4715471a3715371437197317031862176213210))).map Grid.toRows)
private def box27686_23_gram1651_run0 : Option (Grid 12) := box27686_23_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1651_run0_eq : (box27686_23_gram1650_left.bind (run row27686Orientation.signs 32 0x409898b698738073967186718471973140317621984086b984a798b6617587a380a381732173a073985395439143904375a196719571a4715471a3715371437197317031862176213210)) = box27686_23_gram1651_run0 := by decide +kernel

private def box27686_23_gram1651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1651_run0.bind (run row27686Orientation.signs 5 0x409898b6987380739671))).map Grid.toRows)
private def box27686_23_gram1651_run32 : Option (Grid 12) := box27686_23_gram1651_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1651_run32_eq : (box27686_23_gram1651_run0.bind (run row27686Orientation.signs 5 0x409898b6987380739671)) = box27686_23_gram1651_run32 := by decide +kernel

private theorem box27686_23_gram1651_run : box27686_23_gram1650_left.bind (run row27686Orientation.signs 37 0x409898b698738073967186718471973140317621984086b984a798b6617587a380a381732173a073985395439143904375a196719571a4715471a3715371437197317031862176213210) = box27686_23_gram1651_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x409898b698738073967186718471973140317621984086b984a798b6617587a380a381732173a073985395439143904375a196719571a4715471a3715371437197317031862176213210 box27686_23_gram1651_run0_eq (box27686_23_gram1651_run32_eq)

def box27686_23_gram1651 : Tree 12 := .close 37 0x409898b698738073967186718471973140317621984086b984a798b6617587a380a381732173a073985395439143904375a196719571a4715471a3715371437197317031862176213210
private theorem box27686_23_gram1651_checked : box27686_23_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1650_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1651_run (by decide +kernel)

private def box27686_23_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1650_right.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6987196718671637197317621617587a375a3817321739143a37153714371))).map Grid.toRows)
private def box27686_23_gram1652_run0 : Option (Grid 12) := box27686_23_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1652_run0_eq : (box27686_23_gram1650_right.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6987196718671637197317621617587a375a3817321739143a37153714371)) = box27686_23_gram1652_run0 := by decide +kernel

private theorem box27686_23_gram1652_run : box27686_23_gram1650_right.bind (run row27686Orientation.signs 19 0x63b996b8b39898b6987196718671637197317621617587a375a3817321739143a37153714371) = box27686_23_gram1652_run0 :=
  box27686_23_gram1652_run0_eq

def box27686_23_gram1652 : Tree 12 := .close 19 0x63b996b8b39898b6987196718671637197317621617587a375a3817321739143a37153714371
private theorem box27686_23_gram1652_checked : box27686_23_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1650_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1652_run (by decide +kernel)

def box27686_23_gram1650 : Tree 12 := .split 24 0x217387a182a13210857382738173217387a19140321061a52173914390434031a621321043a7957487a3a2732173a371 1 7 (-43121131988642) box27686_23_gram1651 box27686_23_gram1652
private theorem box27686_23_gram1650_checked : box27686_23_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1646_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1650_run box27686_23_gram1650_left_eq box27686_23_gram1650_right_eq box27686_23_gram1651_checked box27686_23_gram1652_checked

def box27686_23_gram1646 : Tree 12 := .split 4 0x537175a154a1a471 3 7 (36596557064230) box27686_23_gram1647 box27686_23_gram1650
private theorem box27686_23_gram1646_checked : box27686_23_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1642_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1646_run box27686_23_gram1646_left_eq box27686_23_gram1646_right_eq box27686_23_gram1647_checked box27686_23_gram1650_checked

def box27686_23_gram1642 : Tree 12 := .split 3 0x437170317621 1 10 (128228193209665) box27686_23_gram1643 box27686_23_gram1646
private theorem box27686_23_gram1642_checked : box27686_23_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1641_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1642_run box27686_23_gram1642_left_eq box27686_23_gram1642_right_eq box27686_23_gram1643_checked box27686_23_gram1646_checked

private def box27686_23_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1641_right.bind (run row27686Orientation.signs 29 0x70322130321021732130321021737621a94091402130321064a52173a07370324031a6212130321043a7a9742173a072a4715471a37143717031))).map Grid.toRows)
private def box27686_23_gram1653_run0 : Option (Grid 12) := box27686_23_gram1653_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1653_run0_eq : (box27686_23_gram1641_right.bind (run row27686Orientation.signs 29 0x70322130321021732130321021737621a94091402130321064a52173a07370324031a6212130321043a7a9742173a072a4715471a37143717031)) = box27686_23_gram1653_run0 := by decide +kernel

private theorem box27686_23_gram1653_run : box27686_23_gram1641_right.bind (run row27686Orientation.signs 29 0x70322130321021732130321021737621a94091402130321064a52173a07370324031a6212130321043a7a9742173a072a4715471a37143717031) = box27686_23_gram1653_run0 :=
  box27686_23_gram1653_run0_eq

private def box27686_23_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1653_run0 0 0 1 10 (128228193209665) false).map Grid.toRows)
private def box27686_23_gram1653_left : Option (Grid 12) := box27686_23_gram1653_leftRows.map Grid.ofRows
private theorem box27686_23_gram1653_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1653_run0 0 0 1 10 (128228193209665) false = box27686_23_gram1653_left := by decide +kernel

private def box27686_23_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1653_run0 0 0 1 10 (128228193209665) true).map Grid.toRows)
private def box27686_23_gram1653_right : Option (Grid 12) := box27686_23_gram1653_rightRows.map Grid.ofRows
private theorem box27686_23_gram1653_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1653_run0 0 0 1 10 (128228193209665) true = box27686_23_gram1653_right := by decide +kernel

private def box27686_23_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1653_left.bind (run row27686Orientation.signs 20 0x87a1964064a58173607264715371a6217621a0216021617587a3a27387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_23_gram1654_run0 : Option (Grid 12) := box27686_23_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1654_run0_eq : (box27686_23_gram1653_left.bind (run row27686Orientation.signs 20 0x87a1964064a58173607264715371a6217621a0216021617587a3a27387a175a154a182a1a471a371)) = box27686_23_gram1654_run0 := by decide +kernel

private theorem box27686_23_gram1654_run : box27686_23_gram1653_left.bind (run row27686Orientation.signs 20 0x87a1964064a58173607264715371a6217621a0216021617587a3a27387a175a154a182a1a471a371) = box27686_23_gram1654_run0 :=
  box27686_23_gram1654_run0_eq

private def box27686_23_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1654_run0 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1654_left : Option (Grid 12) := box27686_23_gram1654_leftRows.map Grid.ofRows
private theorem box27686_23_gram1654_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1654_run0 0 0 3 7 (36596557064230) false = box27686_23_gram1654_left := by decide +kernel

private def box27686_23_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1654_run0 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1654_right : Option (Grid 12) := box27686_23_gram1654_rightRows.map Grid.ofRows
private theorem box27686_23_gram1654_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1654_run0 0 0 3 7 (36596557064230) true = box27686_23_gram1654_right := by decide +kernel

private def box27686_23_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1654_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b783b781b381762163219840964021303210b17664a561a5b175b7838173807384a2b16284324231a6218621b79487a382a3a273827381732173a3719731))).map Grid.toRows)
private def box27686_23_gram1655_run0 : Option (Grid 12) := box27686_23_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1655_run0_eq : (box27686_23_gram1654_left.bind (run row27686Orientation.signs 32 0x63b996b898b6b376b783b781b381762163219840964021303210b17664a561a5b175b7838173807384a2b16284324231a6218621b79487a382a3a273827381732173a3719731)) = box27686_23_gram1655_run0 := by decide +kernel

private def box27686_23_gram1655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1655_run0.bind (run row27686Orientation.signs 3 0x63b996b898b6))).map Grid.toRows)
private def box27686_23_gram1655_run32 : Option (Grid 12) := box27686_23_gram1655_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1655_run32_eq : (box27686_23_gram1655_run0.bind (run row27686Orientation.signs 3 0x63b996b898b6)) = box27686_23_gram1655_run32 := by decide +kernel

private theorem box27686_23_gram1655_run : box27686_23_gram1654_left.bind (run row27686Orientation.signs 35 0x63b996b898b6b376b783b781b381762163219840964021303210b17664a561a5b175b7838173807384a2b16284324231a6218621b79487a382a3a273827381732173a3719731) = box27686_23_gram1655_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b898b6b376b783b781b381762163219840964021303210b17664a561a5b175b7838173807384a2b16284324231a6218621b79487a382a3a273827381732173a3719731 box27686_23_gram1655_run0_eq (box27686_23_gram1655_run32_eq)

def box27686_23_gram1655 : Tree 12 := .close 35 0x63b996b898b6b376b783b781b381762163219840964021303210b17664a561a5b175b7838173807384a2b16284324231a6218621b79487a382a3a273827381732173a3719731
private theorem box27686_23_gram1655_checked : box27686_23_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1654_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1655_run (by decide +kernel)

private def box27686_23_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1654_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86a6536371a62186212130321063b996b8b39898b661a582a3a273817398a282a1a621862192a0a9402130321087a392a382a3a273827381732173a073a371))).map Grid.toRows)
private def box27686_23_gram1656_run0 : Option (Grid 12) := box27686_23_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1656_run0_eq : (box27686_23_gram1654_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86a6536371a62186212130321063b996b8b39898b661a582a3a273817398a282a1a621862192a0a9402130321087a392a382a3a273827381732173a073a371)) = box27686_23_gram1656_run0 := by decide +kernel

private def box27686_23_gram1656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1656_run0.bind (run row27686Orientation.signs 4 0x63b996b898b6b3a6))).map Grid.toRows)
private def box27686_23_gram1656_run32 : Option (Grid 12) := box27686_23_gram1656_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1656_run32_eq : (box27686_23_gram1656_run0.bind (run row27686Orientation.signs 4 0x63b996b898b6b3a6)) = box27686_23_gram1656_run32 := by decide +kernel

private theorem box27686_23_gram1656_run : box27686_23_gram1654_right.bind (run row27686Orientation.signs 36 0x63b996b898b6b3a6ba86a6536371a62186212130321063b996b8b39898b661a582a3a273817398a282a1a621862192a0a9402130321087a392a382a3a273827381732173a073a371) = box27686_23_gram1656_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b898b6b3a6ba86a6536371a62186212130321063b996b8b39898b661a582a3a273817398a282a1a621862192a0a9402130321087a392a382a3a273827381732173a073a371 box27686_23_gram1656_run0_eq (box27686_23_gram1656_run32_eq)

def box27686_23_gram1656 : Tree 12 := .close 36 0x63b996b898b6b3a6ba86a6536371a62186212130321063b996b8b39898b661a582a3a273817398a282a1a621862192a0a9402130321087a392a382a3a273827381732173a073a371
private theorem box27686_23_gram1656_checked : box27686_23_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1654_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1656_run (by decide +kernel)

def box27686_23_gram1654 : Tree 12 := .split 20 0x87a1964064a58173607264715371a6217621a0216021617587a3a27387a175a154a182a1a471a371 3 7 (36596557064230) box27686_23_gram1655 box27686_23_gram1656
private theorem box27686_23_gram1654_checked : box27686_23_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1653_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1654_run box27686_23_gram1654_left_eq box27686_23_gram1654_right_eq box27686_23_gram1655_checked box27686_23_gram1656_checked

private def box27686_23_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1653_right.bind (run row27686Orientation.signs 32 0x61a56471a6217621632161a5a62161a5a9749731a621914061a590a3a9749753954353719731a621914061a5957475a39731b16253714031a621a02143a7617587a3a27375a164a154a1a471a371a621))).map Grid.toRows)
private def box27686_23_gram1657_run0 : Option (Grid 12) := box27686_23_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1657_run0_eq : (box27686_23_gram1653_right.bind (run row27686Orientation.signs 32 0x61a56471a6217621632161a5a62161a5a9749731a621914061a590a3a9749753954353719731a621914061a5957475a39731b16253714031a621a02143a7617587a3a27375a164a154a1a471a371a621)) = box27686_23_gram1657_run0 := by decide +kernel

private def box27686_23_gram1657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1657_run0.bind (run row27686Orientation.signs 8 0x61a56471a6217621632161a5a62161a5))).map Grid.toRows)
private def box27686_23_gram1657_run32 : Option (Grid 12) := box27686_23_gram1657_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1657_run32_eq : (box27686_23_gram1657_run0.bind (run row27686Orientation.signs 8 0x61a56471a6217621632161a5a62161a5)) = box27686_23_gram1657_run32 := by decide +kernel

private theorem box27686_23_gram1657_run : box27686_23_gram1653_right.bind (run row27686Orientation.signs 40 0x61a56471a6217621632161a5a62161a5a9749731a621914061a590a3a9749753954353719731a621914061a5957475a39731b16253714031a621a02143a7617587a3a27375a164a154a1a471a371a621) = box27686_23_gram1657_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a56471a6217621632161a5a62161a5a9749731a621914061a590a3a9749753954353719731a621914061a5957475a39731b16253714031a621a02143a7617587a3a27375a164a154a1a471a371a621 box27686_23_gram1657_run0_eq (box27686_23_gram1657_run32_eq)

private def box27686_23_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1657_run32 0 0 3 7 (36596557064230) false).map Grid.toRows)
private def box27686_23_gram1657_left : Option (Grid 12) := box27686_23_gram1657_leftRows.map Grid.ofRows
private theorem box27686_23_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1657_run32 0 0 3 7 (36596557064230) false = box27686_23_gram1657_left := by decide +kernel

private def box27686_23_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1657_run32 0 0 3 7 (36596557064230) true).map Grid.toRows)
private def box27686_23_gram1657_right : Option (Grid 12) := box27686_23_gram1657_rightRows.map Grid.ofRows
private theorem box27686_23_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1657_run32 0 0 3 7 (36596557064230) true = box27686_23_gram1657_right := by decide +kernel

private def box27686_23_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1657_left.bind (run row27686Orientation.signs 32 0x103232612130321063b9b37661a5b375617575a3b7832173b381b5715371a62176216321964021303210b17664756175b79487a375a390a3b7832173a073a072607276327032a37163715371973170316021))).map Grid.toRows)
private def box27686_23_gram1658_run0 : Option (Grid 12) := box27686_23_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1658_run0_eq : (box27686_23_gram1657_left.bind (run row27686Orientation.signs 32 0x103232612130321063b9b37661a5b375617575a3b7832173b381b5715371a62176216321964021303210b17664756175b79487a375a390a3b7832173a073a072607276327032a37163715371973170316021)) = box27686_23_gram1658_run0 := by decide +kernel

private def box27686_23_gram1658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1658_run0.bind (run row27686Orientation.signs 9 0x103232612130321063b9b37661a5b3756175))).map Grid.toRows)
private def box27686_23_gram1658_run32 : Option (Grid 12) := box27686_23_gram1658_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1658_run32_eq : (box27686_23_gram1658_run0.bind (run row27686Orientation.signs 9 0x103232612130321063b9b37661a5b3756175)) = box27686_23_gram1658_run32 := by decide +kernel

private theorem box27686_23_gram1658_run : box27686_23_gram1657_left.bind (run row27686Orientation.signs 41 0x103232612130321063b9b37661a5b375617575a3b7832173b381b5715371a62176216321964021303210b17664756175b79487a375a390a3b7832173a073a072607276327032a37163715371973170316021) = box27686_23_gram1658_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x103232612130321063b9b37661a5b375617575a3b7832173b381b5715371a62176216321964021303210b17664756175b79487a375a390a3b7832173a073a072607276327032a37163715371973170316021 box27686_23_gram1658_run0_eq (box27686_23_gram1658_run32_eq)

def box27686_23_gram1658 : Tree 12 := .close 41 0x103232612130321063b9b37661a5b375617575a3b7832173b381b5715371a62176216321964021303210b17664756175b79487a375a390a3b7832173a073a072607276327032a37163715371973170316021
private theorem box27686_23_gram1658_checked : box27686_23_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1657_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1658_run (by decide +kernel)

private def box27686_23_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1657_right.bind (run row27686Orientation.signs 29 0x21b6b265b593b193b2838273b371b375b193b783b781b381b571b1766175b794957475a3b193b78352738173914387a1973143a79143a3714371))).map Grid.toRows)
private def box27686_23_gram1659_run0 : Option (Grid 12) := box27686_23_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1659_run0_eq : (box27686_23_gram1657_right.bind (run row27686Orientation.signs 29 0x21b6b265b593b193b2838273b371b375b193b783b781b381b571b1766175b794957475a3b193b78352738173914387a1973143a79143a3714371)) = box27686_23_gram1659_run0 := by decide +kernel

private theorem box27686_23_gram1659_run : box27686_23_gram1657_right.bind (run row27686Orientation.signs 29 0x21b6b265b593b193b2838273b371b375b193b783b781b381b571b1766175b794957475a3b193b78352738173914387a1973143a79143a3714371) = box27686_23_gram1659_run0 :=
  box27686_23_gram1659_run0_eq

def box27686_23_gram1659 : Tree 12 := .close 29 0x21b6b265b593b193b2838273b371b375b193b783b781b381b571b1766175b794957475a3b193b78352738173914387a1973143a79143a3714371
private theorem box27686_23_gram1659_checked : box27686_23_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1657_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1659_run (by decide +kernel)

def box27686_23_gram1657 : Tree 12 := .split 40 0x61a56471a6217621632161a5a62161a5a9749731a621914061a590a3a9749753954353719731a621914061a5957475a39731b16253714031a621a02143a7617587a3a27375a164a154a1a471a371a621 3 7 (36596557064230) box27686_23_gram1658 box27686_23_gram1659
private theorem box27686_23_gram1657_checked : box27686_23_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1653_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1657_run box27686_23_gram1657_left_eq box27686_23_gram1657_right_eq box27686_23_gram1658_checked box27686_23_gram1659_checked

def box27686_23_gram1653 : Tree 12 := .split 29 0x70322130321021732130321021737621a94091402130321064a52173a07370324031a6212130321043a7a9742173a072a4715471a37143717031 1 10 (128228193209665) box27686_23_gram1654 box27686_23_gram1657
private theorem box27686_23_gram1653_checked : box27686_23_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1641_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1653_run box27686_23_gram1653_left_eq box27686_23_gram1653_right_eq box27686_23_gram1654_checked box27686_23_gram1657_checked

def box27686_23_gram1641 : Tree 12 := .split 20 0x2130321061a52173a6212130321061a52173a6212130321061a5a6212130321043a761a5a2732173 1 7 (-37428029159915) box27686_23_gram1642 box27686_23_gram1653
theorem box27686_23_gram1641_checked : box27686_23_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1631_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1641_run box27686_23_gram1641_left_eq box27686_23_gram1641_right_eq box27686_23_gram1642_checked box27686_23_gram1653_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

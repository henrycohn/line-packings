module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1783_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a273213032102173a65363522130321052732173213032102173537140312130632032102173607275a1a37163714371703121303210))).map Grid.toRows)
private def box27686_25_gram1793_run0 : Option (Grid 12) := box27686_25_gram1793_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1793_run0_eq : (box27686_25_gram1783_right.bind (run row27686Orientation.signs 32 0x61a5a2732173a621321061a5a273213032102173a65363522130321052732173213032102173537140312130632032102173607275a1a37163714371703121303210)) = box27686_25_gram1793_run0 := by decide +kernel

private def box27686_25_gram1793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1793_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_25_gram1793_run32 : Option (Grid 12) := box27686_25_gram1793_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1793_run32_eq : (box27686_25_gram1793_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_25_gram1793_run32 := by decide +kernel

private theorem box27686_25_gram1793_run : box27686_25_gram1783_right.bind (run row27686Orientation.signs 33 0x61a5a2732173a621321061a5a273213032102173a65363522130321052732173213032102173537140312130632032102173607275a1a37163714371703121303210) = box27686_25_gram1793_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a2732173a621321061a5a273213032102173a65363522130321052732173213032102173537140312130632032102173607275a1a37163714371703121303210 box27686_25_gram1793_run0_eq (box27686_25_gram1793_run32_eq)

private def box27686_25_gram1793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1793_run32 0 0 1 10 (128847213238437) false).map Grid.toRows)
private def box27686_25_gram1793_left : Option (Grid 12) := box27686_25_gram1793_leftRows.map Grid.ofRows
private theorem box27686_25_gram1793_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1793_run32 0 0 1 10 (128847213238437) false = box27686_25_gram1793_left := by decide +kernel

private def box27686_25_gram1793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1793_run32 0 0 1 10 (128847213238437) true).map Grid.toRows)
private def box27686_25_gram1793_right : Option (Grid 12) := box27686_25_gram1793_rightRows.map Grid.ofRows
private theorem box27686_25_gram1793_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1793_run32 0 0 1 10 (128847213238437) true = box27686_25_gram1793_right := by decide +kernel

private def box27686_25_gram1794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1793_left.bind (run row27686Orientation.signs 30 0x984084a787a1a9408173807387a164a561a590a3817387a1a62161a5817321735471a621a940321061a587a3a273a07376a2a471a371a62121303210))).map Grid.toRows)
private def box27686_25_gram1794_run0 : Option (Grid 12) := box27686_25_gram1794_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1794_run0_eq : (box27686_25_gram1793_left.bind (run row27686Orientation.signs 30 0x984084a787a1a9408173807387a164a561a590a3817387a1a62161a5817321735471a621a940321061a587a3a273a07376a2a471a371a62121303210)) = box27686_25_gram1794_run0 := by decide +kernel

private theorem box27686_25_gram1794_run : box27686_25_gram1793_left.bind (run row27686Orientation.signs 30 0x984084a787a1a9408173807387a164a561a590a3817387a1a62161a5817321735471a621a940321061a587a3a273a07376a2a471a371a62121303210) = box27686_25_gram1794_run0 :=
  box27686_25_gram1794_run0_eq

private def box27686_25_gram1794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1794_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1794_left : Option (Grid 12) := box27686_25_gram1794_leftRows.map Grid.ofRows
private theorem box27686_25_gram1794_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1794_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1794_left := by decide +kernel

private def box27686_25_gram1794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1794_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1794_right : Option (Grid 12) := box27686_25_gram1794_rightRows.map Grid.ofRows
private theorem box27686_25_gram1794_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1794_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1794_right := by decide +kernel

private def box27686_25_gram1795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1794_left.bind (run row27686Orientation.signs 32 0x609490a36493a0736492a3826372607276816481428184718261a940321086b996b898b661a592a390a3a27382738173217387a1967197314031a62186217621a940984091402130321084a787a382a390a38493a273827381732173a07380739143a37143717031))).map Grid.toRows)
private def box27686_25_gram1795_run0 : Option (Grid 12) := box27686_25_gram1795_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1795_run0_eq : (box27686_25_gram1794_left.bind (run row27686Orientation.signs 32 0x609490a36493a0736492a3826372607276816481428184718261a940321086b996b898b661a592a390a3a27382738173217387a1967197314031a62186217621a940984091402130321084a787a382a390a38493a273827381732173a07380739143a37143717031)) = box27686_25_gram1795_run0 := by decide +kernel

private def box27686_25_gram1795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1795_run0.bind (run row27686Orientation.signs 20 0x609490a36493a0736492a3826372607276816481428184718261a940321086b996b898b661a592a3))).map Grid.toRows)
private def box27686_25_gram1795_run32 : Option (Grid 12) := box27686_25_gram1795_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1795_run32_eq : (box27686_25_gram1795_run0.bind (run row27686Orientation.signs 20 0x609490a36493a0736492a3826372607276816481428184718261a940321086b996b898b661a592a3)) = box27686_25_gram1795_run32 := by decide +kernel

private theorem box27686_25_gram1795_run : box27686_25_gram1794_left.bind (run row27686Orientation.signs 52 0x609490a36493a0736492a3826372607276816481428184718261a940321086b996b898b661a592a390a3a27382738173217387a1967197314031a62186217621a940984091402130321084a787a382a390a38493a273827381732173a07380739143a37143717031) = box27686_25_gram1795_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x609490a36493a0736492a3826372607276816481428184718261a940321086b996b898b661a592a390a3a27382738173217387a1967197314031a62186217621a940984091402130321084a787a382a390a38493a273827381732173a07380739143a37143717031 box27686_25_gram1795_run0_eq (box27686_25_gram1795_run32_eq)

def box27686_25_gram1795 : Tree 12 := .close 52 0x609490a36493a0736492a3826372607276816481428184718261a940321086b996b898b661a592a390a3a27382738173217387a1967197314031a62186217621a940984091402130321084a787a382a390a38493a273827381732173a07380739143a37143717031
private theorem box27686_25_gram1795_checked : box27686_25_gram1795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1794_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1795_run (by decide +kernel)

private def box27686_25_gram1796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1794_right.bind (run row27686Orientation.signs 29 0x8162826186b996b898b661a582738173217396719731a6218621762198409140321084a787a382a390a3849382738173217380739143a3714371))).map Grid.toRows)
private def box27686_25_gram1796_run0 : Option (Grid 12) := box27686_25_gram1796_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1796_run0_eq : (box27686_25_gram1794_right.bind (run row27686Orientation.signs 29 0x8162826186b996b898b661a582738173217396719731a6218621762198409140321084a787a382a390a3849382738173217380739143a3714371)) = box27686_25_gram1796_run0 := by decide +kernel

private theorem box27686_25_gram1796_run : box27686_25_gram1794_right.bind (run row27686Orientation.signs 29 0x8162826186b996b898b661a582738173217396719731a6218621762198409140321084a787a382a390a3849382738173217380739143a3714371) = box27686_25_gram1796_run0 :=
  box27686_25_gram1796_run0_eq

def box27686_25_gram1796 : Tree 12 := .close 29 0x8162826186b996b898b661a582738173217396719731a6218621762198409140321084a787a382a390a3849382738173217380739143a3714371
private theorem box27686_25_gram1796_checked : box27686_25_gram1796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1794_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1796_run (by decide +kernel)

def box27686_25_gram1794 : Tree 12 := .split 30 0x984084a787a1a9408173807387a164a561a590a3817387a1a62161a5817321735471a621a940321061a587a3a273a07376a2a471a371a62121303210 3 7 (25587726577939) box27686_25_gram1795 box27686_25_gram1796
private theorem box27686_25_gram1794_checked : box27686_25_gram1794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1793_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1794_run box27686_25_gram1794_left_eq box27686_25_gram1794_right_eq box27686_25_gram1795_checked box27686_25_gram1796_checked

private def box27686_25_gram1797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1793_right.bind (run row27686Orientation.signs 5 0x9574765375a154a1a471))).map Grid.toRows)
private def box27686_25_gram1797_run0 : Option (Grid 12) := box27686_25_gram1797_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1797_run0_eq : (box27686_25_gram1793_right.bind (run row27686Orientation.signs 5 0x9574765375a154a1a471)) = box27686_25_gram1797_run0 := by decide +kernel

private theorem box27686_25_gram1797_run : box27686_25_gram1793_right.bind (run row27686Orientation.signs 5 0x9574765375a154a1a471) = box27686_25_gram1797_run0 :=
  box27686_25_gram1797_run0_eq

private def box27686_25_gram1797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1797_run0 0 0 3 7 (25587726577939) false).map Grid.toRows)
private def box27686_25_gram1797_left : Option (Grid 12) := box27686_25_gram1797_leftRows.map Grid.ofRows
private theorem box27686_25_gram1797_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1797_run0 0 0 3 7 (25587726577939) false = box27686_25_gram1797_left := by decide +kernel

private def box27686_25_gram1797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1797_run0 0 0 3 7 (25587726577939) true).map Grid.toRows)
private def box27686_25_gram1797_right : Option (Grid 12) := box27686_25_gram1797_rightRows.map Grid.ofRows
private theorem box27686_25_gram1797_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1797_run0 0 0 3 7 (25587726577939) true = box27686_25_gram1797_right := by decide +kernel

private def box27686_25_gram1798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1797_left.bind (run row27686Orientation.signs 32 0x86b998b661a5a273827321739671a62186217621321061a5a27382732173763282a1a6216321321061a5a2732173a621321061a5a27321739840321084a787a1857381732173807387a19731a621a9409140321061a590a3217391434031a940321043a787a32173a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram1798_run0 : Option (Grid 12) := box27686_25_gram1798_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1798_run0_eq : (box27686_25_gram1797_left.bind (run row27686Orientation.signs 32 0x86b998b661a5a273827321739671a62186217621321061a5a27382732173763282a1a6216321321061a5a2732173a621321061a5a27321739840321084a787a1857381732173807387a19731a621a9409140321061a590a3217391434031a940321043a787a32173a073a371537143717031)) = box27686_25_gram1798_run0 := by decide +kernel

private def box27686_25_gram1798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1798_run0.bind (run row27686Orientation.signs 25 0x86b998b661a5a273827321739671a62186217621321061a5a27382732173763282a1a6216321321061a5a2732173a6213210))).map Grid.toRows)
private def box27686_25_gram1798_run32 : Option (Grid 12) := box27686_25_gram1798_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1798_run32_eq : (box27686_25_gram1798_run0.bind (run row27686Orientation.signs 25 0x86b998b661a5a273827321739671a62186217621321061a5a27382732173763282a1a6216321321061a5a2732173a6213210)) = box27686_25_gram1798_run32 := by decide +kernel

private theorem box27686_25_gram1798_run : box27686_25_gram1797_left.bind (run row27686Orientation.signs 57 0x86b998b661a5a273827321739671a62186217621321061a5a27382732173763282a1a6216321321061a5a2732173a621321061a5a27321739840321084a787a1857381732173807387a19731a621a9409140321061a590a3217391434031a940321043a787a32173a073a371537143717031) = box27686_25_gram1798_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x86b998b661a5a273827321739671a62186217621321061a5a27382732173763282a1a6216321321061a5a2732173a621321061a5a27321739840321084a787a1857381732173807387a19731a621a9409140321061a590a3217391434031a940321043a787a32173a073a371537143717031 box27686_25_gram1798_run0_eq (box27686_25_gram1798_run32_eq)

private def box27686_25_gram1798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1798_run32 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram1798_left : Option (Grid 12) := box27686_25_gram1798_leftRows.map Grid.ofRows
private theorem box27686_25_gram1798_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1798_run32 0 0 1 7 (-55487416472573) false = box27686_25_gram1798_left := by decide +kernel

private def box27686_25_gram1798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1798_run32 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram1798_right : Option (Grid 12) := box27686_25_gram1798_rightRows.map Grid.ofRows
private theorem box27686_25_gram1798_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1798_run32 0 0 1 7 (-55487416472573) true = box27686_25_gram1798_right := by decide +kernel

private def box27686_25_gram1799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1798_left.bind (run row27686Orientation.signs 32 0x32b8b39898b6b29686a582a398738573a273827387a19671537182619731a621762192a0a94098409140321086b984a798b661a587a375a390a3a27381732173a07398539543914375a19671a4715471a37153714371974197317031a621862176213210))).map Grid.toRows)
private def box27686_25_gram1799_run0 : Option (Grid 12) := box27686_25_gram1799_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1799_run0_eq : (box27686_25_gram1798_left.bind (run row27686Orientation.signs 32 0x32b8b39898b6b29686a582a398738573a273827387a19671537182619731a621762192a0a94098409140321086b984a798b661a587a375a390a3a27381732173a07398539543914375a19671a4715471a37153714371974197317031a621862176213210)) = box27686_25_gram1799_run0 := by decide +kernel

private def box27686_25_gram1799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1799_run0.bind (run row27686Orientation.signs 18 0x32b8b39898b6b29686a582a398738573a273827387a19671537182619731a621762192a0))).map Grid.toRows)
private def box27686_25_gram1799_run32 : Option (Grid 12) := box27686_25_gram1799_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1799_run32_eq : (box27686_25_gram1799_run0.bind (run row27686Orientation.signs 18 0x32b8b39898b6b29686a582a398738573a273827387a19671537182619731a621762192a0)) = box27686_25_gram1799_run32 := by decide +kernel

private theorem box27686_25_gram1799_run : box27686_25_gram1798_left.bind (run row27686Orientation.signs 50 0x32b8b39898b6b29686a582a398738573a273827387a19671537182619731a621762192a0a94098409140321086b984a798b661a587a375a390a3a27381732173a07398539543914375a19671a4715471a37153714371974197317031a621862176213210) = box27686_25_gram1799_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x32b8b39898b6b29686a582a398738573a273827387a19671537182619731a621762192a0a94098409140321086b984a798b661a587a375a390a3a27381732173a07398539543914375a19671a4715471a37153714371974197317031a621862176213210 box27686_25_gram1799_run0_eq (box27686_25_gram1799_run32_eq)

def box27686_25_gram1799 : Tree 12 := .close 50 0x32b8b39898b6b29686a582a398738573a273827387a19671537182619731a621762192a0a94098409140321086b984a798b661a587a375a390a3a27381732173a07398539543914375a19671a4715471a37153714371974197317031a621862176213210
private theorem box27686_25_gram1799_checked : box27686_25_gram1799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1798_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1799_run (by decide +kernel)

private def box27686_25_gram1800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1798_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b660726052967164719731503186217621984086b984a798b687a390a38273527381732173a0738073507398539543914387a175a19671a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_25_gram1800_run0 : Option (Grid 12) := box27686_25_gram1800_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1800_run0_eq : (box27686_25_gram1798_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b660726052967164719731503186217621984086b984a798b687a390a38273527381732173a0738073507398539543914387a175a19671a4715471a37153714371973170317621)) = box27686_25_gram1800_run0 := by decide +kernel

private def box27686_25_gram1800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1800_run0.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39898b6607260529671))).map Grid.toRows)
private def box27686_25_gram1800_run32 : Option (Grid 12) := box27686_25_gram1800_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1800_run32_eq : (box27686_25_gram1800_run0.bind (run row27686Orientation.signs 9 0x6431649063b996b8b39898b6607260529671)) = box27686_25_gram1800_run32 := by decide +kernel

private theorem box27686_25_gram1800_run : box27686_25_gram1798_right.bind (run row27686Orientation.signs 41 0x6431649063b996b8b39898b660726052967164719731503186217621984086b984a798b687a390a38273527381732173a0738073507398539543914387a175a19671a4715471a37153714371973170317621) = box27686_25_gram1800_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x6431649063b996b8b39898b660726052967164719731503186217621984086b984a798b687a390a38273527381732173a0738073507398539543914387a175a19671a4715471a37153714371973170317621 box27686_25_gram1800_run0_eq (box27686_25_gram1800_run32_eq)

def box27686_25_gram1800 : Tree 12 := .close 41 0x6431649063b996b8b39898b660726052967164719731503186217621984086b984a798b687a390a38273527381732173a0738073507398539543914387a175a19671a4715471a37153714371973170317621
private theorem box27686_25_gram1800_checked : box27686_25_gram1800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1798_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1800_run (by decide +kernel)

def box27686_25_gram1798 : Tree 12 := .split 57 0x86b998b661a5a273827321739671a62186217621321061a5a27382732173763282a1a6216321321061a5a2732173a621321061a5a27321739840321084a787a1857381732173807387a19731a621a9409140321061a590a3217391434031a940321043a787a32173a073a371537143717031 1 7 (-55487416472573) box27686_25_gram1799 box27686_25_gram1800
private theorem box27686_25_gram1798_checked : box27686_25_gram1798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1797_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1798_run box27686_25_gram1798_left_eq box27686_25_gram1798_right_eq box27686_25_gram1799_checked box27686_25_gram1800_checked

private def box27686_25_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1797_right.bind (run row27686Orientation.signs 32 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a62198409140321084a761a590a38573a2738173807387a19731a6218173217387a1a9409140321061a590a3217391434031a940321043a787a32173a073a3717031))).map Grid.toRows)
private def box27686_25_gram1801_run0 : Option (Grid 12) := box27686_25_gram1801_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1801_run0_eq : (box27686_25_gram1797_right.bind (run row27686Orientation.signs 32 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a62198409140321084a761a590a38573a2738173807387a19731a6218173217387a1a9409140321061a590a3217391434031a940321043a787a32173a073a3717031)) = box27686_25_gram1801_run0 := by decide +kernel

private def box27686_25_gram1801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1801_run0.bind (run row27686Orientation.signs 32 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a621))).map Grid.toRows)
private def box27686_25_gram1801_run32 : Option (Grid 12) := box27686_25_gram1801_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1801_run32_eq : (box27686_25_gram1801_run0.bind (run row27686Orientation.signs 32 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a621)) = box27686_25_gram1801_run32 := by decide +kernel

private def box27686_25_gram1801_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1801_run32.bind (run row27686Orientation.signs 5 0x86b998b661a582732173))).map Grid.toRows)
private def box27686_25_gram1801_run64 : Option (Grid 12) := box27686_25_gram1801_run64Rows.map Grid.ofRows
private theorem box27686_25_gram1801_run64_eq : (box27686_25_gram1801_run32.bind (run row27686Orientation.signs 5 0x86b998b661a582732173)) = box27686_25_gram1801_run64 := by decide +kernel

private theorem box27686_25_gram1801_run : box27686_25_gram1797_right.bind (run row27686Orientation.signs 69 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a62198409140321084a761a590a38573a2738173807387a19731a6218173217387a1a9409140321061a590a3217391434031a940321043a787a32173a073a3717031) = box27686_25_gram1801_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a62198409140321084a761a590a38573a2738173807387a19731a6218173217387a1a9409140321061a590a3217391434031a940321043a787a32173a073a3717031 box27686_25_gram1801_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a621 box27686_25_gram1801_run32_eq (box27686_25_gram1801_run64_eq))

private def box27686_25_gram1801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1801_run64 0 0 1 7 (-55487416472573) false).map Grid.toRows)
private def box27686_25_gram1801_left : Option (Grid 12) := box27686_25_gram1801_leftRows.map Grid.ofRows
private theorem box27686_25_gram1801_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1801_run64 0 0 1 7 (-55487416472573) false = box27686_25_gram1801_left := by decide +kernel

private def box27686_25_gram1801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1801_run64 0 0 1 7 (-55487416472573) true).map Grid.toRows)
private def box27686_25_gram1801_right : Option (Grid 12) := box27686_25_gram1801_rightRows.map Grid.ofRows
private theorem box27686_25_gram1801_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1801_run64 0 0 1 7 (-55487416472573) true = box27686_25_gram1801_right := by decide +kernel

private def box27686_25_gram1802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1801_left.bind (run row27686Orientation.signs 26 0x98b686a59873857396719731a6217621984086b984a798b687a3a27321739853954391439671a4715471a3715371437197419731))).map Grid.toRows)
private def box27686_25_gram1802_run0 : Option (Grid 12) := box27686_25_gram1802_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1802_run0_eq : (box27686_25_gram1801_left.bind (run row27686Orientation.signs 26 0x98b686a59873857396719731a6217621984086b984a798b687a3a27321739853954391439671a4715471a3715371437197419731)) = box27686_25_gram1802_run0 := by decide +kernel

private theorem box27686_25_gram1802_run : box27686_25_gram1801_left.bind (run row27686Orientation.signs 26 0x98b686a59873857396719731a6217621984086b984a798b687a3a27321739853954391439671a4715471a3715371437197419731) = box27686_25_gram1802_run0 :=
  box27686_25_gram1802_run0_eq

def box27686_25_gram1802 : Tree 12 := .close 26 0x98b686a59873857396719731a6217621984086b984a798b687a3a27321739853954391439671a4715471a3715371437197419731
private theorem box27686_25_gram1802_checked : box27686_25_gram1802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1801_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1802_run (by decide +kernel)

private def box27686_25_gram1803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1801_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6987363529671867153719731762198409140321086b984a798b6617587a375a390a380a3527381732173a07398539543914387a175a196715471a3715371437197317031862176213210))).map Grid.toRows)
private def box27686_25_gram1803_run0 : Option (Grid 12) := box27686_25_gram1803_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1803_run0_eq : (box27686_25_gram1801_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6987363529671867153719731762198409140321086b984a798b6617587a375a390a380a3527381732173a07398539543914387a175a196715471a3715371437197317031862176213210)) = box27686_25_gram1803_run0 := by decide +kernel

private def box27686_25_gram1803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1803_run0.bind (run row27686Orientation.signs 8 0x63b8b39898b698736352967186715371))).map Grid.toRows)
private def box27686_25_gram1803_run32 : Option (Grid 12) := box27686_25_gram1803_run32Rows.map Grid.ofRows
private theorem box27686_25_gram1803_run32_eq : (box27686_25_gram1803_run0.bind (run row27686Orientation.signs 8 0x63b8b39898b698736352967186715371)) = box27686_25_gram1803_run32 := by decide +kernel

private theorem box27686_25_gram1803_run : box27686_25_gram1801_right.bind (run row27686Orientation.signs 40 0x63b8b39898b6987363529671867153719731762198409140321086b984a798b6617587a375a390a380a3527381732173a07398539543914387a175a196715471a3715371437197317031862176213210) = box27686_25_gram1803_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x63b8b39898b6987363529671867153719731762198409140321086b984a798b6617587a375a390a380a3527381732173a07398539543914387a175a196715471a3715371437197317031862176213210 box27686_25_gram1803_run0_eq (box27686_25_gram1803_run32_eq)

def box27686_25_gram1803 : Tree 12 := .close 40 0x63b8b39898b6987363529671867153719731762198409140321086b984a798b6617587a375a390a380a3527381732173a07398539543914387a175a196715471a3715371437197317031862176213210
private theorem box27686_25_gram1803_checked : box27686_25_gram1803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1801_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1803_run (by decide +kernel)

def box27686_25_gram1801 : Tree 12 := .split 69 0x86b998b661a58273217382a19671a62186217621321086b998b661a521739671a62186217621321086b998b661a5a273827321739671a62186217621321061a5a2738273217382a1a62198409140321084a761a590a38573a2738173807387a19731a6218173217387a1a9409140321061a590a3217391434031a940321043a787a32173a073a3717031 1 7 (-55487416472573) box27686_25_gram1802 box27686_25_gram1803
private theorem box27686_25_gram1801_checked : box27686_25_gram1801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1797_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1801_run box27686_25_gram1801_left_eq box27686_25_gram1801_right_eq box27686_25_gram1802_checked box27686_25_gram1803_checked

def box27686_25_gram1797 : Tree 12 := .split 5 0x9574765375a154a1a471 3 7 (25587726577939) box27686_25_gram1798 box27686_25_gram1801
private theorem box27686_25_gram1797_checked : box27686_25_gram1797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1793_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1797_run box27686_25_gram1797_left_eq box27686_25_gram1797_right_eq box27686_25_gram1798_checked box27686_25_gram1801_checked

def box27686_25_gram1793 : Tree 12 := .split 33 0x61a5a2732173a621321061a5a273213032102173a65363522130321052732173213032102173537140312130632032102173607275a1a37163714371703121303210 1 10 (128847213238437) box27686_25_gram1794 box27686_25_gram1797
theorem box27686_25_gram1793_checked : box27686_25_gram1793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1783_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1793_run box27686_25_gram1793_left_eq box27686_25_gram1793_right_eq box27686_25_gram1794_checked box27686_25_gram1797_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

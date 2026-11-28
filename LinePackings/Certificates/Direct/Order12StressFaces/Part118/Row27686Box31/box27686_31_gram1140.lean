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
private def box27686_31_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1130_right.bind (run row27686Orientation.signs 19 0x7653213032102173213032102173321064734031213063203210217360725371437170312130))).map Grid.toRows)
private def box27686_31_gram1140_run0 : Option (Grid 12) := box27686_31_gram1140_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1140_run0_eq : (box27686_31_gram1130_right.bind (run row27686Orientation.signs 19 0x7653213032102173213032102173321064734031213063203210217360725371437170312130)) = box27686_31_gram1140_run0 := by decide +kernel

private theorem box27686_31_gram1140_run : box27686_31_gram1130_right.bind (run row27686Orientation.signs 19 0x7653213032102173213032102173321064734031213063203210217360725371437170312130) = box27686_31_gram1140_run0 :=
  box27686_31_gram1140_run0_eq

private def box27686_31_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1140_run0 0 0 1 10 (126917385517162) false).map Grid.toRows)
private def box27686_31_gram1140_left : Option (Grid 12) := box27686_31_gram1140_leftRows.map Grid.ofRows
private theorem box27686_31_gram1140_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1140_run0 0 0 1 10 (126917385517162) false = box27686_31_gram1140_left := by decide +kernel

private def box27686_31_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1140_run0 0 0 1 10 (126917385517162) true).map Grid.toRows)
private def box27686_31_gram1140_right : Option (Grid 12) := box27686_31_gram1140_rightRows.map Grid.ofRows
private theorem box27686_31_gram1140_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1140_run0 0 0 1 10 (126917385517162) true = box27686_31_gram1140_right := by decide +kernel

private def box27686_31_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1140_left.bind (run row27686Orientation.signs 23 0xa940984084a7635287a150313210527381738073547153712130321087a32173a07387a175a1a471a37121303210))).map Grid.toRows)
private def box27686_31_gram1141_run0 : Option (Grid 12) := box27686_31_gram1141_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1141_run0_eq : (box27686_31_gram1140_left.bind (run row27686Orientation.signs 23 0xa940984084a7635287a150313210527381738073547153712130321087a32173a07387a175a1a471a37121303210)) = box27686_31_gram1141_run0 := by decide +kernel

private theorem box27686_31_gram1141_run : box27686_31_gram1140_left.bind (run row27686Orientation.signs 23 0xa940984084a7635287a150313210527381738073547153712130321087a32173a07387a175a1a471a37121303210) = box27686_31_gram1141_run0 :=
  box27686_31_gram1141_run0_eq

private def box27686_31_gram1141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1141_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram1141_left : Option (Grid 12) := box27686_31_gram1141_leftRows.map Grid.ofRows
private theorem box27686_31_gram1141_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1141_run0 0 0 3 7 (16378429726693) false = box27686_31_gram1141_left := by decide +kernel

private def box27686_31_gram1141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1141_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram1141_right : Option (Grid 12) := box27686_31_gram1141_rightRows.map Grid.ofRows
private theorem box27686_31_gram1141_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1141_run0 0 0 3 7 (16378429726693) true = box27686_31_gram1141_right := by decide +kernel

private def box27686_31_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1141_left.bind (run row27686Orientation.signs 32 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a2738273527381732173807350736352763287a164a1847153714031a621a94098402130321084a761a587a375a390a380a38493a273527381732173a0738073a65391436352a371537143717031))).map Grid.toRows)
private def box27686_31_gram1142_run0 : Option (Grid 12) := box27686_31_gram1142_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1142_run0_eq : (box27686_31_gram1141_left.bind (run row27686Orientation.signs 32 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a2738273527381732173807350736352763287a164a1847153714031a621a94098402130321084a761a587a375a390a380a38493a273527381732173a0738073a65391436352a371537143717031)) = box27686_31_gram1142_run0 := by decide +kernel

private def box27686_31_gram1142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1142_run0.bind (run row27686Orientation.signs 32 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a273827352738173217380735073))).map Grid.toRows)
private def box27686_31_gram1142_run32 : Option (Grid 12) := box27686_31_gram1142_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1142_run32_eq : (box27686_31_gram1142_run0.bind (run row27686Orientation.signs 32 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a273827352738173217380735073)) = box27686_31_gram1142_run32 := by decide +kernel

private def box27686_31_gram1142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1142_run32.bind (run row27686Orientation.signs 6 0x6490645060a996b898b6a675))).map Grid.toRows)
private def box27686_31_gram1142_run64 : Option (Grid 12) := box27686_31_gram1142_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1142_run64_eq : (box27686_31_gram1142_run32.bind (run row27686Orientation.signs 6 0x6490645060a996b898b6a675)) = box27686_31_gram1142_run64 := by decide +kernel

private theorem box27686_31_gram1142_run : box27686_31_gram1141_left.bind (run row27686Orientation.signs 70 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a2738273527381732173807350736352763287a164a1847153714031a621a94098402130321084a761a587a375a390a380a38493a273527381732173a0738073a65391436352a371537143717031) = box27686_31_gram1142_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a2738273527381732173807350736352763287a164a1847153714031a621a94098402130321084a761a587a375a390a380a38493a273527381732173a0738073a65391436352a371537143717031 box27686_31_gram1142_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a273827352738173217380735073 box27686_31_gram1142_run32_eq (box27686_31_gram1142_run64_eq))

def box27686_31_gram1142 : Tree 12 := .close 70 0x6490645060a996b898b6a67560527632967150318621a9409840321086b996b861a5967184719731a62186217621984091402130321061a582a390a38493a2738273527381732173807350736352763287a164a1847153714031a621a94098402130321084a761a587a375a390a380a38493a273527381732173a0738073a65391436352a371537143717031
private theorem box27686_31_gram1142_checked : box27686_31_gram1142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1141_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1142_run (by decide +kernel)

private def box27686_31_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1141_right.bind (run row27686Orientation.signs 32 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273827381732173807391436352763287a184714031a621a9409840321084a743a761a587a390a380a38493a273527381732173a07380735073a653a37143717031))).map Grid.toRows)
private def box27686_31_gram1143_run0 : Option (Grid 12) := box27686_31_gram1143_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1143_run0_eq : (box27686_31_gram1141_right.bind (run row27686Orientation.signs 32 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273827381732173807391436352763287a184714031a621a9409840321084a743a761a587a390a380a38493a273527381732173a07380735073a653a37143717031)) = box27686_31_gram1143_run0 := by decide +kernel

private def box27686_31_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1143_run0.bind (run row27686Orientation.signs 32 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273))).map Grid.toRows)
private def box27686_31_gram1143_run32 : Option (Grid 12) := box27686_31_gram1143_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1143_run32_eq : (box27686_31_gram1143_run0.bind (run row27686Orientation.signs 32 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273)) = box27686_31_gram1143_run32 := by decide +kernel

private def box27686_31_gram1143_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1143_run32.bind (run row27686Orientation.signs 2 0x32656394))).map Grid.toRows)
private def box27686_31_gram1143_run64 : Option (Grid 12) := box27686_31_gram1143_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1143_run64_eq : (box27686_31_gram1143_run32.bind (run row27686Orientation.signs 2 0x32656394)) = box27686_31_gram1143_run64 := by decide +kernel

private theorem box27686_31_gram1143_run : box27686_31_gram1141_right.bind (run row27686Orientation.signs 66 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273827381732173807391436352763287a184714031a621a9409840321084a743a761a587a390a380a38493a273527381732173a07380735073a653a37143717031) = box27686_31_gram1143_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273827381732173807391436352763287a184714031a621a9409840321084a743a761a587a390a380a38493a273527381732173a07380735073a653a37143717031 box27686_31_gram1143_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273 box27686_31_gram1143_run32_eq (box27686_31_gram1143_run64_eq))

def box27686_31_gram1143 : Tree 12 := .close 66 0x3265639464939683635264a16481847163716450321086b996b898b661a552738173217360726052763287a196719731a6218621762198409140321061a590a38493a273827381732173807391436352763287a184714031a621a9409840321084a743a761a587a390a380a38493a273527381732173a07380735073a653a37143717031
private theorem box27686_31_gram1143_checked : box27686_31_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1141_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1143_run (by decide +kernel)

def box27686_31_gram1141 : Tree 12 := .split 23 0xa940984084a7635287a150313210527381738073547153712130321087a32173a07387a175a1a471a37121303210 3 7 (16378429726693) box27686_31_gram1142 box27686_31_gram1143
private theorem box27686_31_gram1141_checked : box27686_31_gram1141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1140_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1141_run box27686_31_gram1141_left_eq box27686_31_gram1141_right_eq box27686_31_gram1142_checked box27686_31_gram1143_checked

private def box27686_31_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1140_right.bind (run row27686Orientation.signs 5 0xa6536352527375a1a471))).map Grid.toRows)
private def box27686_31_gram1144_run0 : Option (Grid 12) := box27686_31_gram1144_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1144_run0_eq : (box27686_31_gram1140_right.bind (run row27686Orientation.signs 5 0xa6536352527375a1a471)) = box27686_31_gram1144_run0 := by decide +kernel

private theorem box27686_31_gram1144_run : box27686_31_gram1140_right.bind (run row27686Orientation.signs 5 0xa6536352527375a1a471) = box27686_31_gram1144_run0 :=
  box27686_31_gram1144_run0_eq

private def box27686_31_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1144_run0 0 0 3 7 (16378429726693) false).map Grid.toRows)
private def box27686_31_gram1144_left : Option (Grid 12) := box27686_31_gram1144_leftRows.map Grid.ofRows
private theorem box27686_31_gram1144_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1144_run0 0 0 3 7 (16378429726693) false = box27686_31_gram1144_left := by decide +kernel

private def box27686_31_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1144_run0 0 0 3 7 (16378429726693) true).map Grid.toRows)
private def box27686_31_gram1144_right : Option (Grid 12) := box27686_31_gram1144_rightRows.map Grid.ofRows
private theorem box27686_31_gram1144_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1144_run0 0 0 3 7 (16378429726693) true = box27686_31_gram1144_right := by decide +kernel

private def box27686_31_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1144_left.bind (run row27686Orientation.signs 23 0x635287a184a761a5a27352738173217387a14031a94091402130321043a787a375a32173a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram1145_run0 : Option (Grid 12) := box27686_31_gram1145_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1145_run0_eq : (box27686_31_gram1144_left.bind (run row27686Orientation.signs 23 0x635287a184a761a5a27352738173217387a14031a94091402130321043a787a375a32173a073a371537143717031)) = box27686_31_gram1145_run0 := by decide +kernel

private theorem box27686_31_gram1145_run : box27686_31_gram1144_left.bind (run row27686Orientation.signs 23 0x635287a184a761a5a27352738173217387a14031a94091402130321043a787a375a32173a073a371537143717031) = box27686_31_gram1145_run0 :=
  box27686_31_gram1145_run0_eq

private def box27686_31_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1145_run0 0 0 1 7 (-58437471865718) false).map Grid.toRows)
private def box27686_31_gram1145_left : Option (Grid 12) := box27686_31_gram1145_leftRows.map Grid.ofRows
private theorem box27686_31_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1145_run0 0 0 1 7 (-58437471865718) false = box27686_31_gram1145_left := by decide +kernel

private def box27686_31_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1145_run0 0 0 1 7 (-58437471865718) true).map Grid.toRows)
private def box27686_31_gram1145_right : Option (Grid 12) := box27686_31_gram1145_rightRows.map Grid.ofRows
private theorem box27686_31_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1145_run0 0 0 1 7 (-58437471865718) true = box27686_31_gram1145_right := by decide +kernel

private def box27686_31_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1145_left.bind (run row27686Orientation.signs 32 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a5957487a390a380a3a27352732173a07395439143763275a1a4715471a3715371437197417031a6213210))).map Grid.toRows)
private def box27686_31_gram1146_run0 : Option (Grid 12) := box27686_31_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1146_run0_eq : (box27686_31_gram1145_left.bind (run row27686Orientation.signs 32 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a5957487a390a380a3a27352732173a07395439143763275a1a4715471a3715371437197417031a6213210)) = box27686_31_gram1146_run0 := by decide +kernel

private def box27686_31_gram1146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1146_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69873867396526352))).map Grid.toRows)
private def box27686_31_gram1146_run32 : Option (Grid 12) := box27686_31_gram1146_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1146_run32_eq : (box27686_31_gram1146_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69873867396526352)) = box27686_31_gram1146_run32 := by decide +kernel

private theorem box27686_31_gram1146_run : box27686_31_gram1145_left.bind (run row27686Orientation.signs 39 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a5957487a390a380a3a27352732173a07395439143763275a1a4715471a3715371437197417031a6213210) = box27686_31_gram1146_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a5957487a390a380a3a27352732173a07395439143763275a1a4715471a3715371437197417031a6213210 box27686_31_gram1146_run0_eq (box27686_31_gram1146_run32_eq)

def box27686_31_gram1146 : Tree 12 := .close 39 0x86b996b898b698738673965263529671637153719731762192a0a9409840321084a761a5957487a390a380a3a27352732173a07395439143763275a1a4715471a3715371437197417031a6213210
private theorem box27686_31_gram1146_checked : box27686_31_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1145_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1146_run (by decide +kernel)

private def box27686_31_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1145_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739652635286219840321086b998b661a592a3a273827352738173217380739543965296718471547197314031a621862192a0a94098402130321061a587a375a390a3a2738273527381732173a07380739543914387a175a1a47184715471a371537143717031a6213210))).map Grid.toRows)
private def box27686_31_gram1147_run0 : Option (Grid 12) := box27686_31_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1147_run0_eq : (box27686_31_gram1145_right.bind (run row27686Orientation.signs 32 0x63b8b39898b698739652635286219840321086b998b661a592a3a273827352738173217380739543965296718471547197314031a621862192a0a94098402130321061a587a375a390a3a2738273527381732173a07380739543914387a175a1a47184715471a371537143717031a6213210)) = box27686_31_gram1147_run0 := by decide +kernel

private def box27686_31_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1147_run0.bind (run row27686Orientation.signs 25 0x63b8b39898b698739652635286219840321086b998b661a592a3a27382735273817321738073954396529671847154719731))).map Grid.toRows)
private def box27686_31_gram1147_run32 : Option (Grid 12) := box27686_31_gram1147_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1147_run32_eq : (box27686_31_gram1147_run0.bind (run row27686Orientation.signs 25 0x63b8b39898b698739652635286219840321086b998b661a592a3a27382735273817321738073954396529671847154719731)) = box27686_31_gram1147_run32 := by decide +kernel

private theorem box27686_31_gram1147_run : box27686_31_gram1145_right.bind (run row27686Orientation.signs 57 0x63b8b39898b698739652635286219840321086b998b661a592a3a273827352738173217380739543965296718471547197314031a621862192a0a94098402130321061a587a375a390a3a2738273527381732173a07380739543914387a175a1a47184715471a371537143717031a6213210) = box27686_31_gram1147_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x63b8b39898b698739652635286219840321086b998b661a592a3a273827352738173217380739543965296718471547197314031a621862192a0a94098402130321061a587a375a390a3a2738273527381732173a07380739543914387a175a1a47184715471a371537143717031a6213210 box27686_31_gram1147_run0_eq (box27686_31_gram1147_run32_eq)

def box27686_31_gram1147 : Tree 12 := .close 57 0x63b8b39898b698739652635286219840321086b998b661a592a3a273827352738173217380739543965296718471547197314031a621862192a0a94098402130321061a587a375a390a3a2738273527381732173a07380739543914387a175a1a47184715471a371537143717031a6213210
private theorem box27686_31_gram1147_checked : box27686_31_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1145_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1147_run (by decide +kernel)

def box27686_31_gram1145 : Tree 12 := .split 23 0x635287a184a761a5a27352738173217387a14031a94091402130321043a787a375a32173a073a371537143717031 1 7 (-58437471865718) box27686_31_gram1146 box27686_31_gram1147
private theorem box27686_31_gram1145_checked : box27686_31_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1144_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1145_run box27686_31_gram1145_left_eq box27686_31_gram1145_right_eq box27686_31_gram1146_checked box27686_31_gram1147_checked

private def box27686_31_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1144_right.bind (run row27686Orientation.signs 23 0x61a5a27321736352a940321075a390a35273217332102173a9403210217353714031321043a72173a073a3717031))).map Grid.toRows)
private def box27686_31_gram1148_run0 : Option (Grid 12) := box27686_31_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1148_run0_eq : (box27686_31_gram1144_right.bind (run row27686Orientation.signs 23 0x61a5a27321736352a940321075a390a35273217332102173a9403210217353714031321043a72173a073a3717031)) = box27686_31_gram1148_run0 := by decide +kernel

private theorem box27686_31_gram1148_run : box27686_31_gram1144_right.bind (run row27686Orientation.signs 23 0x61a5a27321736352a940321075a390a35273217332102173a9403210217353714031321043a72173a073a3717031) = box27686_31_gram1148_run0 :=
  box27686_31_gram1148_run0_eq

private def box27686_31_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1148_run0 0 0 1 7 (-58437471865718) false).map Grid.toRows)
private def box27686_31_gram1148_left : Option (Grid 12) := box27686_31_gram1148_leftRows.map Grid.ofRows
private theorem box27686_31_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1148_run0 0 0 1 7 (-58437471865718) false = box27686_31_gram1148_left := by decide +kernel

private def box27686_31_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1148_run0 0 0 1 7 (-58437471865718) true).map Grid.toRows)
private def box27686_31_gram1148_right : Option (Grid 12) := box27686_31_gram1148_rightRows.map Grid.ofRows
private theorem box27686_31_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1148_run0 0 0 1 7 (-58437471865718) true = box27686_31_gram1148_right := by decide +kernel

private def box27686_31_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1148_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873867396526352763296719571637153719731762192a0a9409810321061a587a390a380a352732173a073914375a1a471a371537143717031a621))).map Grid.toRows)
private def box27686_31_gram1149_run0 : Option (Grid 12) := box27686_31_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1149_run0_eq : (box27686_31_gram1148_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873867396526352763296719571637153719731762192a0a9409810321061a587a390a380a352732173a073914375a1a471a371537143717031a621)) = box27686_31_gram1149_run0 := by decide +kernel

private def box27686_31_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1149_run0.bind (run row27686Orientation.signs 2 0x63a996b8))).map Grid.toRows)
private def box27686_31_gram1149_run32 : Option (Grid 12) := box27686_31_gram1149_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1149_run32_eq : (box27686_31_gram1149_run0.bind (run row27686Orientation.signs 2 0x63a996b8)) = box27686_31_gram1149_run32 := by decide +kernel

private theorem box27686_31_gram1149_run : box27686_31_gram1148_left.bind (run row27686Orientation.signs 34 0x63a996b898b6a6759873867396526352763296719571637153719731762192a0a9409810321061a587a390a380a352732173a073914375a1a471a371537143717031a621) = box27686_31_gram1149_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63a996b898b6a6759873867396526352763296719571637153719731762192a0a9409810321061a587a390a380a352732173a073914375a1a471a371537143717031a621 box27686_31_gram1149_run0_eq (box27686_31_gram1149_run32_eq)

def box27686_31_gram1149 : Tree 12 := .close 34 0x63a996b898b6a6759873867396526352763296719571637153719731762192a0a9409810321061a587a390a380a352732173a073914375a1a471a371537143717031a621
private theorem box27686_31_gram1149_checked : box27686_31_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1148_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1149_run (by decide +kernel)

private def box27686_31_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1148_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b690a398738673807360729652635260529671847163715371973150314031762192a06450a9409840321084a761a587a390a380a3a27352732173a0735073954391436052763287a175a1a4715471a371537143717031a6213210))).map Grid.toRows)
private def box27686_31_gram1150_run0 : Option (Grid 12) := box27686_31_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1150_run0_eq : (box27686_31_gram1148_right.bind (run row27686Orientation.signs 32 0x6490648086b996b898b690a398738673807360729652635260529671847163715371973150314031762192a06450a9409840321084a761a587a390a380a3a27352732173a0735073954391436052763287a175a1a4715471a371537143717031a6213210)) = box27686_31_gram1150_run0 := by decide +kernel

private def box27686_31_gram1150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1150_run0.bind (run row27686Orientation.signs 18 0x6490648086b996b898b690a3987386738073607296526352605296718471637153719731))).map Grid.toRows)
private def box27686_31_gram1150_run32 : Option (Grid 12) := box27686_31_gram1150_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1150_run32_eq : (box27686_31_gram1150_run0.bind (run row27686Orientation.signs 18 0x6490648086b996b898b690a3987386738073607296526352605296718471637153719731)) = box27686_31_gram1150_run32 := by decide +kernel

private theorem box27686_31_gram1150_run : box27686_31_gram1148_right.bind (run row27686Orientation.signs 50 0x6490648086b996b898b690a398738673807360729652635260529671847163715371973150314031762192a06450a9409840321084a761a587a390a380a3a27352732173a0735073954391436052763287a175a1a4715471a371537143717031a6213210) = box27686_31_gram1150_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x6490648086b996b898b690a398738673807360729652635260529671847163715371973150314031762192a06450a9409840321084a761a587a390a380a3a27352732173a0735073954391436052763287a175a1a4715471a371537143717031a6213210 box27686_31_gram1150_run0_eq (box27686_31_gram1150_run32_eq)

def box27686_31_gram1150 : Tree 12 := .close 50 0x6490648086b996b898b690a398738673807360729652635260529671847163715371973150314031762192a06450a9409840321084a761a587a390a380a3a27352732173a0735073954391436052763287a175a1a4715471a371537143717031a6213210
private theorem box27686_31_gram1150_checked : box27686_31_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1148_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1150_run (by decide +kernel)

def box27686_31_gram1148 : Tree 12 := .split 23 0x61a5a27321736352a940321075a390a35273217332102173a9403210217353714031321043a72173a073a3717031 1 7 (-58437471865718) box27686_31_gram1149 box27686_31_gram1150
private theorem box27686_31_gram1148_checked : box27686_31_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1144_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1148_run box27686_31_gram1148_left_eq box27686_31_gram1148_right_eq box27686_31_gram1149_checked box27686_31_gram1150_checked

def box27686_31_gram1144 : Tree 12 := .split 5 0xa6536352527375a1a471 3 7 (16378429726693) box27686_31_gram1145 box27686_31_gram1148
private theorem box27686_31_gram1144_checked : box27686_31_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1140_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1144_run box27686_31_gram1144_left_eq box27686_31_gram1144_right_eq box27686_31_gram1145_checked box27686_31_gram1148_checked

def box27686_31_gram1140 : Tree 12 := .split 19 0x7653213032102173213032102173321064734031213063203210217360725371437170312130 1 10 (126917385517162) box27686_31_gram1141 box27686_31_gram1144
theorem box27686_31_gram1140_checked : box27686_31_gram1140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1130_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1140_run box27686_31_gram1140_left_eq box27686_31_gram1140_right_eq box27686_31_gram1141_checked box27686_31_gram1144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

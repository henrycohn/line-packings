module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram817_right.bind (run row27686Orientation.signs 7 0x2130321021302173327054717031))).map Grid.toRows)
private def box27686_5_gram843_run0 : Option (Grid 12) := box27686_5_gram843_run0Rows.map Grid.ofRows
private theorem box27686_5_gram843_run0_eq : (box27686_5_gram817_right.bind (run row27686Orientation.signs 7 0x2130321021302173327054717031)) = box27686_5_gram843_run0 := by decide +kernel

private theorem box27686_5_gram843_run : box27686_5_gram817_right.bind (run row27686Orientation.signs 7 0x2130321021302173327054717031) = box27686_5_gram843_run0 :=
  box27686_5_gram843_run0_eq

private def box27686_5_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram843_run0 0 0 1 10 (134169114948800) false).map Grid.toRows)
private def box27686_5_gram843_left : Option (Grid 12) := box27686_5_gram843_leftRows.map Grid.ofRows
private theorem box27686_5_gram843_left_eq : splitChild? row27686Orientation.signs box27686_5_gram843_run0 0 0 1 10 (134169114948800) false = box27686_5_gram843_left := by decide +kernel

private def box27686_5_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram843_run0 0 0 1 10 (134169114948800) true).map Grid.toRows)
private def box27686_5_gram843_right : Option (Grid 12) := box27686_5_gram843_rightRows.map Grid.ofRows
private theorem box27686_5_gram843_right_eq : splitChild? row27686Orientation.signs box27686_5_gram843_run0 0 0 1 10 (134169114948800) true = box27686_5_gram843_right := by decide +kernel

private def box27686_5_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram843_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_5_gram844_run0 : Option (Grid 12) := box27686_5_gram844_run0Rows.map Grid.ofRows
private theorem box27686_5_gram844_run0_eq : (box27686_5_gram843_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_5_gram844_run0 := by decide +kernel

private theorem box27686_5_gram844_run : box27686_5_gram843_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_5_gram844_run0 :=
  box27686_5_gram844_run0_eq

private def box27686_5_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram844_run0 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram844_left : Option (Grid 12) := box27686_5_gram844_leftRows.map Grid.ofRows
private theorem box27686_5_gram844_left_eq : splitChild? row27686Orientation.signs box27686_5_gram844_run0 0 0 3 7 (71905870424373) false = box27686_5_gram844_left := by decide +kernel

private def box27686_5_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram844_run0 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram844_right : Option (Grid 12) := box27686_5_gram844_rightRows.map Grid.ofRows
private theorem box27686_5_gram844_right_eq : splitChild? row27686Orientation.signs box27686_5_gram844_run0 0 0 3 7 (71905870424373) true = box27686_5_gram844_right := by decide +kernel

private def box27686_5_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram844_left.bind (run row27686Orientation.signs 26 0x61a5a67161a5a671762161a5a62161a5a27376536352a62121303210a2735273615221306320321043a7527321736072a3715371))).map Grid.toRows)
private def box27686_5_gram845_run0 : Option (Grid 12) := box27686_5_gram845_run0Rows.map Grid.ofRows
private theorem box27686_5_gram845_run0_eq : (box27686_5_gram844_left.bind (run row27686Orientation.signs 26 0x61a5a67161a5a671762161a5a62161a5a27376536352a62121303210a2735273615221306320321043a7527321736072a3715371)) = box27686_5_gram845_run0 := by decide +kernel

private theorem box27686_5_gram845_run : box27686_5_gram844_left.bind (run row27686Orientation.signs 26 0x61a5a67161a5a671762161a5a62161a5a27376536352a62121303210a2735273615221306320321043a7527321736072a3715371) = box27686_5_gram845_run0 :=
  box27686_5_gram845_run0_eq

private def box27686_5_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram845_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram845_left : Option (Grid 12) := box27686_5_gram845_leftRows.map Grid.ofRows
private theorem box27686_5_gram845_left_eq : splitChild? row27686Orientation.signs box27686_5_gram845_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram845_left := by decide +kernel

private def box27686_5_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram845_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram845_right : Option (Grid 12) := box27686_5_gram845_rightRows.map Grid.ofRows
private theorem box27686_5_gram845_right_eq : splitChild? row27686Orientation.signs box27686_5_gram845_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram845_right := by decide +kernel

private def box27686_5_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram845_left.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621))).map Grid.toRows)
private def box27686_5_gram846_run0 : Option (Grid 12) := box27686_5_gram846_run0Rows.map Grid.ofRows
private theorem box27686_5_gram846_run0_eq : (box27686_5_gram845_left.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621)) = box27686_5_gram846_run0 := by decide +kernel

private theorem box27686_5_gram846_run : box27686_5_gram845_left.bind (run row27686Orientation.signs 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621) = box27686_5_gram846_run0 :=
  box27686_5_gram846_run0_eq

def box27686_5_gram846 : Tree 12 := .close 16 0x63b996b8b39898b698719671867163719731617587a3914375a1a37143717621
private theorem box27686_5_gram846_checked : box27686_5_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram845_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram846_run (by decide +kernel)

private def box27686_5_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram845_right.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a683a653a382a37286716371826176212130321063a861a58573a27382738173a372a671867153718761762121303210617587a3a273217375a1a3717621))).map Grid.toRows)
private def box27686_5_gram847_run0 : Option (Grid 12) := box27686_5_gram847_run0Rows.map Grid.ofRows
private theorem box27686_5_gram847_run0_eq : (box27686_5_gram845_right.bind (run row27686Orientation.signs 32 0x83b6b3a6ba8686a5637585a375a3a683a653a382a37286716371826176212130321063a861a58573a27382738173a372a671867153718761762121303210617587a3a273217375a1a3717621)) = box27686_5_gram847_run0 := by decide +kernel

private def box27686_5_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram847_run0.bind (run row27686Orientation.signs 6 0x83b6b3a6ba8686a5637585a3))).map Grid.toRows)
private def box27686_5_gram847_run32 : Option (Grid 12) := box27686_5_gram847_run32Rows.map Grid.ofRows
private theorem box27686_5_gram847_run32_eq : (box27686_5_gram847_run0.bind (run row27686Orientation.signs 6 0x83b6b3a6ba8686a5637585a3)) = box27686_5_gram847_run32 := by decide +kernel

private theorem box27686_5_gram847_run : box27686_5_gram845_right.bind (run row27686Orientation.signs 38 0x83b6b3a6ba8686a5637585a375a3a683a653a382a37286716371826176212130321063a861a58573a27382738173a372a671867153718761762121303210617587a3a273217375a1a3717621) = box27686_5_gram847_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x83b6b3a6ba8686a5637585a375a3a683a653a382a37286716371826176212130321063a861a58573a27382738173a372a671867153718761762121303210617587a3a273217375a1a3717621 box27686_5_gram847_run0_eq (box27686_5_gram847_run32_eq)

def box27686_5_gram847 : Tree 12 := .close 38 0x83b6b3a6ba8686a5637585a375a3a683a653a382a37286716371826176212130321063a861a58573a27382738173a372a671867153718761762121303210617587a3a273217375a1a3717621
private theorem box27686_5_gram847_checked : box27686_5_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram845_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram847_run (by decide +kernel)

def box27686_5_gram845 : Tree 12 := .split 26 0x61a5a67161a5a671762161a5a62161a5a27376536352a62121303210a2735273615221306320321043a7527321736072a3715371 1 7 (-28078501083034) box27686_5_gram846 box27686_5_gram847
private theorem box27686_5_gram845_checked : box27686_5_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram844_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram845_run box27686_5_gram845_left_eq box27686_5_gram845_right_eq box27686_5_gram846_checked box27686_5_gram847_checked

private def box27686_5_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram844_right.bind (run row27686Orientation.signs 4 0x2130321043a7a371))).map Grid.toRows)
private def box27686_5_gram848_run0 : Option (Grid 12) := box27686_5_gram848_run0Rows.map Grid.ofRows
private theorem box27686_5_gram848_run0_eq : (box27686_5_gram844_right.bind (run row27686Orientation.signs 4 0x2130321043a7a371)) = box27686_5_gram848_run0 := by decide +kernel

private theorem box27686_5_gram848_run : box27686_5_gram844_right.bind (run row27686Orientation.signs 4 0x2130321043a7a371) = box27686_5_gram848_run0 :=
  box27686_5_gram848_run0_eq

private def box27686_5_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram848_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram848_left : Option (Grid 12) := box27686_5_gram848_leftRows.map Grid.ofRows
private theorem box27686_5_gram848_left_eq : splitChild? row27686Orientation.signs box27686_5_gram848_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram848_left := by decide +kernel

private def box27686_5_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram848_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram848_right : Option (Grid 12) := box27686_5_gram848_rightRows.map Grid.ofRows
private theorem box27686_5_gram848_right_eq : splitChild? row27686Orientation.signs box27686_5_gram848_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram848_right := by decide +kernel

private def box27686_5_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram848_left.bind (run row27686Orientation.signs 12 0x32a0a273537140313270a0739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_5_gram849_run0 : Option (Grid 12) := box27686_5_gram849_run0Rows.map Grid.ofRows
private theorem box27686_5_gram849_run0_eq : (box27686_5_gram848_left.bind (run row27686Orientation.signs 12 0x32a0a273537140313270a0739143a07275a1a37143717031)) = box27686_5_gram849_run0 := by decide +kernel

private theorem box27686_5_gram849_run : box27686_5_gram848_left.bind (run row27686Orientation.signs 12 0x32a0a273537140313270a0739143a07275a1a37143717031) = box27686_5_gram849_run0 :=
  box27686_5_gram849_run0_eq

private def box27686_5_gram849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram849_run0 0 0 1 10 (122381268963715) false).map Grid.toRows)
private def box27686_5_gram849_left : Option (Grid 12) := box27686_5_gram849_leftRows.map Grid.ofRows
private theorem box27686_5_gram849_left_eq : splitChild? row27686Orientation.signs box27686_5_gram849_run0 0 0 1 10 (122381268963715) false = box27686_5_gram849_left := by decide +kernel

private def box27686_5_gram849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram849_run0 0 0 1 10 (122381268963715) true).map Grid.toRows)
private def box27686_5_gram849_right : Option (Grid 12) := box27686_5_gram849_rightRows.map Grid.ofRows
private theorem box27686_5_gram849_right_eq : splitChild? row27686Orientation.signs box27686_5_gram849_run0 0 0 1 10 (122381268963715) true = box27686_5_gram849_right := by decide +kernel

private def box27686_5_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram849_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671867195717621984061a584938193978321739753a653765395439143635287a184a154715371954184a032a09840632084a743a7a27352738173a0738073607287a175a1a471a371))).map Grid.toRows)
private def box27686_5_gram850_run0 : Option (Grid 12) := box27686_5_gram850_run0Rows.map Grid.ofRows
private theorem box27686_5_gram850_run0_eq : (box27686_5_gram849_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671867195717621984061a584938193978321739753a653765395439143635287a184a154715371954184a032a09840632084a743a7a27352738173a0738073607287a175a1a471a371)) = box27686_5_gram850_run0 := by decide +kernel

private def box27686_5_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram850_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b69675637596718671957176219840))).map Grid.toRows)
private def box27686_5_gram850_run32 : Option (Grid 12) := box27686_5_gram850_run32Rows.map Grid.ofRows
private theorem box27686_5_gram850_run32_eq : (box27686_5_gram850_run0.bind (run row27686Orientation.signs 11 0x63b996b8b39898b69675637596718671957176219840)) = box27686_5_gram850_run32 := by decide +kernel

private theorem box27686_5_gram850_run : box27686_5_gram849_left.bind (run row27686Orientation.signs 43 0x63b996b8b39898b6967563759671867195717621984061a584938193978321739753a653765395439143635287a184a154715371954184a032a09840632084a743a7a27352738173a0738073607287a175a1a471a371) = box27686_5_gram850_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x63b996b8b39898b6967563759671867195717621984061a584938193978321739753a653765395439143635287a184a154715371954184a032a09840632084a743a7a27352738173a0738073607287a175a1a471a371 box27686_5_gram850_run0_eq (box27686_5_gram850_run32_eq)

def box27686_5_gram850 : Tree 12 := .close 43 0x63b996b8b39898b6967563759671867195717621984061a584938193978321739753a653765395439143635287a184a154715371954184a032a09840632084a743a7a27352738173a0738073607287a175a1a471a371
private theorem box27686_5_gram850_checked : box27686_5_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram849_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram850_run (by decide +kernel)

private def box27686_5_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram849_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967186719571762198a061a52173a07380739753a65376539543635253717051954132a0a940632087a3a2735273a0735073607287a175a154a1a471a371))).map Grid.toRows)
private def box27686_5_gram851_run0 : Option (Grid 12) := box27686_5_gram851_run0Rows.map Grid.ofRows
private theorem box27686_5_gram851_run0_eq : (box27686_5_gram849_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967186719571762198a061a52173a07380739753a65376539543635253717051954132a0a940632087a3a2735273a0735073607287a175a154a1a471a371)) = box27686_5_gram851_run0 := by decide +kernel

private def box27686_5_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram851_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375))).map Grid.toRows)
private def box27686_5_gram851_run32 : Option (Grid 12) := box27686_5_gram851_run32Rows.map Grid.ofRows
private theorem box27686_5_gram851_run32_eq : (box27686_5_gram851_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696756375)) = box27686_5_gram851_run32 := by decide +kernel

private theorem box27686_5_gram851_run : box27686_5_gram849_right.bind (run row27686Orientation.signs 38 0x63b996b8b39898b6967563759783967186719571762198a061a52173a07380739753a65376539543635253717051954132a0a940632087a3a2735273a0735073607287a175a154a1a471a371) = box27686_5_gram851_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b6967563759783967186719571762198a061a52173a07380739753a65376539543635253717051954132a0a940632087a3a2735273a0735073607287a175a154a1a471a371 box27686_5_gram851_run0_eq (box27686_5_gram851_run32_eq)

def box27686_5_gram851 : Tree 12 := .close 38 0x63b996b8b39898b6967563759783967186719571762198a061a52173a07380739753a65376539543635253717051954132a0a940632087a3a2735273a0735073607287a175a154a1a471a371
private theorem box27686_5_gram851_checked : box27686_5_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram849_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram851_run (by decide +kernel)

def box27686_5_gram849 : Tree 12 := .split 12 0x32a0a273537140313270a0739143a07275a1a37143717031 1 10 (122381268963715) box27686_5_gram850 box27686_5_gram851
private theorem box27686_5_gram849_checked : box27686_5_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram848_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram849_run box27686_5_gram849_left_eq box27686_5_gram849_right_eq box27686_5_gram850_checked box27686_5_gram851_checked

private def box27686_5_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram848_right.bind (run row27686Orientation.signs 32 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a19541973176212130321061a5a974a273827381739753a6537653914363525371403121306320321043a787a352732173607287a175a15471a371537143717031))).map Grid.toRows)
private def box27686_5_gram852_run0 : Option (Grid 12) := box27686_5_gram852_run0Rows.map Grid.ofRows
private theorem box27686_5_gram852_run0_eq : (box27686_5_gram848_right.bind (run row27686Orientation.signs 32 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a19541973176212130321061a5a974a273827381739753a6537653914363525371403121306320321043a787a352732173607287a175a15471a371537143717031)) = box27686_5_gram852_run0 := by decide +kernel

private def box27686_5_gram852_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram852_run0.bind (run row27686Orientation.signs 32 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a1))).map Grid.toRows)
private def box27686_5_gram852_run32 : Option (Grid 12) := box27686_5_gram852_run32Rows.map Grid.ofRows
private theorem box27686_5_gram852_run32_eq : (box27686_5_gram852_run0.bind (run row27686Orientation.signs 32 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a1)) = box27686_5_gram852_run32 := by decide +kernel

private def box27686_5_gram852_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram852_run32.bind (run row27686Orientation.signs 16 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b398))).map Grid.toRows)
private def box27686_5_gram852_run64 : Option (Grid 12) := box27686_5_gram852_run64Rows.map Grid.ofRows
private theorem box27686_5_gram852_run64_eq : (box27686_5_gram852_run32.bind (run row27686Orientation.signs 16 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b398)) = box27686_5_gram852_run64 := by decide +kernel

private theorem box27686_5_gram852_run : box27686_5_gram848_right.bind (run row27686Orientation.signs 80 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a19541973176212130321061a5a974a273827381739753a6537653914363525371403121306320321043a787a352732173607287a175a15471a371537143717031) = box27686_5_gram852_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a19541973176212130321061a5a974a273827381739753a6537653914363525371403121306320321043a787a352732173607287a175a15471a371537143717031 box27686_5_gram852_run0_eq (run_from_eq row27686Orientation.signs 32 16 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a1 box27686_5_gram852_run32_eq (box27686_5_gram852_run64_eq))

def box27686_5_gram852 : Tree 12 := .close 80 0xa693a6839683a653a382a37286716371826132a0a940984086b963b996b8b39884a798b661a5967587a3a2738173a0738073a382a3728732a6719671867182618621762198a0a94021303210617587a3a2738173a07380739753a372a07287a19541973176212130321061a5a974a273827381739753a6537653914363525371403121306320321043a787a352732173607287a175a15471a371537143717031
private theorem box27686_5_gram852_checked : box27686_5_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram848_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram852_run (by decide +kernel)

def box27686_5_gram848 : Tree 12 := .split 4 0x2130321043a7a371 1 7 (-28078501083034) box27686_5_gram849 box27686_5_gram852
private theorem box27686_5_gram848_checked : box27686_5_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram844_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram848_run box27686_5_gram848_left_eq box27686_5_gram848_right_eq box27686_5_gram849_checked box27686_5_gram852_checked

def box27686_5_gram844 : Tree 12 := .split 3 0x75a154a1a471 3 7 (71905870424373) box27686_5_gram845 box27686_5_gram848
private theorem box27686_5_gram844_checked : box27686_5_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram843_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram844_run box27686_5_gram844_left_eq box27686_5_gram844_right_eq box27686_5_gram845_checked box27686_5_gram848_checked

private def box27686_5_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram843_right.bind (run row27686Orientation.signs 32 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321087a175a154a1a471a371))).map Grid.toRows)
private def box27686_5_gram853_run0 : Option (Grid 12) := box27686_5_gram853_run0Rows.map Grid.ofRows
private theorem box27686_5_gram853_run0_eq : (box27686_5_gram843_right.bind (run row27686Orientation.signs 32 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321087a175a154a1a471a371)) = box27686_5_gram853_run0 := by decide +kernel

private def box27686_5_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram853_run0.bind (run row27686Orientation.signs 5 0x21a7a273a37221303210))).map Grid.toRows)
private def box27686_5_gram853_run32 : Option (Grid 12) := box27686_5_gram853_run32Rows.map Grid.ofRows
private theorem box27686_5_gram853_run32_eq : (box27686_5_gram853_run0.bind (run row27686Orientation.signs 5 0x21a7a273a37221303210)) = box27686_5_gram853_run32 := by decide +kernel

private theorem box27686_5_gram853_run : box27686_5_gram843_right.bind (run row27686Orientation.signs 37 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321087a175a154a1a471a371) = box27686_5_gram853_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321087a175a154a1a471a371 box27686_5_gram853_run0_eq (box27686_5_gram853_run32_eq)

private def box27686_5_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram853_run32 0 0 3 7 (71905870424373) false).map Grid.toRows)
private def box27686_5_gram853_left : Option (Grid 12) := box27686_5_gram853_leftRows.map Grid.ofRows
private theorem box27686_5_gram853_left_eq : splitChild? row27686Orientation.signs box27686_5_gram853_run32 0 0 3 7 (71905870424373) false = box27686_5_gram853_left := by decide +kernel

private def box27686_5_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram853_run32 0 0 3 7 (71905870424373) true).map Grid.toRows)
private def box27686_5_gram853_right : Option (Grid 12) := box27686_5_gram853_rightRows.map Grid.ofRows
private theorem box27686_5_gram853_right_eq : splitChild? row27686Orientation.signs box27686_5_gram853_run32 0 0 3 7 (71905870424373) true = box27686_5_gram853_right := by decide +kernel

private def box27686_5_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram853_left.bind (run row27686Orientation.signs 32 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a62195402130321043a721a761a5957487a375a3a27382735073a653a3726352537197402130321021a787a375a3a2735273a3726372a072a3715371703121303210))).map Grid.toRows)
private def box27686_5_gram854_run0 : Option (Grid 12) := box27686_5_gram854_run0Rows.map Grid.ofRows
private theorem box27686_5_gram854_run0_eq : (box27686_5_gram853_left.bind (run row27686Orientation.signs 32 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a62195402130321043a721a761a5957487a375a3a27382735073a653a3726352537197402130321021a787a375a3a2735273a3726372a072a3715371703121303210)) = box27686_5_gram854_run0 := by decide +kernel

private def box27686_5_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram854_run0.bind (run row27686Orientation.signs 32 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a621))).map Grid.toRows)
private def box27686_5_gram854_run32 : Option (Grid 12) := box27686_5_gram854_run32Rows.map Grid.ofRows
private theorem box27686_5_gram854_run32_eq : (box27686_5_gram854_run0.bind (run row27686Orientation.signs 32 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a621)) = box27686_5_gram854_run32 := by decide +kernel

private def box27686_5_gram854_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram854_run32.bind (run row27686Orientation.signs 3 0x649096b898b6))).map Grid.toRows)
private def box27686_5_gram854_run64 : Option (Grid 12) := box27686_5_gram854_run64Rows.map Grid.ofRows
private theorem box27686_5_gram854_run64_eq : (box27686_5_gram854_run32.bind (run row27686Orientation.signs 3 0x649096b898b6)) = box27686_5_gram854_run64 := by decide +kernel

private theorem box27686_5_gram854_run : box27686_5_gram853_left.bind (run row27686Orientation.signs 67 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a62195402130321043a721a761a5957487a375a3a27382735073a653a3726352537197402130321021a787a375a3a2735273a3726372a072a3715371703121303210) = box27686_5_gram854_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a62195402130321043a721a761a5957487a375a3a27382735073a653a3726352537197402130321021a787a375a3a2735273a3726372a072a3715371703121303210 box27686_5_gram854_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a621 box27686_5_gram854_run32_eq (box27686_5_gram854_run64_eq))

def box27686_5_gram854 : Tree 12 := .close 67 0x649096b898b6647575a3a382a37296718671826164518621762160219840974091402130321084a721a761a587a380a3a27381738073975395439143a3725371a0314031a62195402130321043a721a761a5957487a375a3a27382735073a653a3726352537197402130321021a787a375a3a2735273a3726372a072a3715371703121303210
private theorem box27686_5_gram854_checked : box27686_5_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram853_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram854_run (by decide +kernel)

private def box27686_5_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram853_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a3212130321032a721a7a273a372a371))).map Grid.toRows)
private def box27686_5_gram855_run0 : Option (Grid 12) := box27686_5_gram855_run0Rows.map Grid.ofRows
private theorem box27686_5_gram855_run0_eq : (box27686_5_gram853_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a3212130321032a721a7a273a372a371)) = box27686_5_gram855_run0 := by decide +kernel

private theorem box27686_5_gram855_run : box27686_5_gram853_right.bind (run row27686Orientation.signs 12 0x312032a721a7a273a3212130321032a721a7a273a372a371) = box27686_5_gram855_run0 :=
  box27686_5_gram855_run0_eq

def box27686_5_gram855 : Tree 12 := .close 12 0x312032a721a7a273a3212130321032a721a7a273a372a371
private theorem box27686_5_gram855_checked : box27686_5_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram853_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram855_run (by decide +kernel)

def box27686_5_gram853 : Tree 12 := .split 37 0x21a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a273a3722130321021a7a2732130321021a7a273321087a175a154a1a471a371 3 7 (71905870424373) box27686_5_gram854 box27686_5_gram855
private theorem box27686_5_gram853_checked : box27686_5_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram843_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram853_run box27686_5_gram853_left_eq box27686_5_gram853_right_eq box27686_5_gram854_checked box27686_5_gram855_checked

def box27686_5_gram843 : Tree 12 := .split 7 0x2130321021302173327054717031 1 10 (134169114948800) box27686_5_gram844 box27686_5_gram853
theorem box27686_5_gram843_checked : box27686_5_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram817_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram843_run box27686_5_gram843_left_eq box27686_5_gram843_right_eq box27686_5_gram844_checked box27686_5_gram853_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

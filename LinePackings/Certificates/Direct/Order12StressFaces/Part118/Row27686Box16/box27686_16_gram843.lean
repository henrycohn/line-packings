module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram843_run : box27686_16_gram827_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram827_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram827_right

private def box27686_16_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram827_right 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram843_left : Option (Grid 12) := box27686_16_gram843_leftRows.map Grid.ofRows
private theorem box27686_16_gram843_left_eq : splitChild? row27686Orientation.signs box27686_16_gram827_right 0 0 3 7 (75615993679327) false = box27686_16_gram843_left := by decide +kernel

private def box27686_16_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram827_right 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram843_right : Option (Grid 12) := box27686_16_gram843_rightRows.map Grid.ofRows
private theorem box27686_16_gram843_right_eq : splitChild? row27686Orientation.signs box27686_16_gram827_right 0 0 3 7 (75615993679327) true = box27686_16_gram843_right := by decide +kernel

private def box27686_16_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram843_left.bind (run row27686Orientation.signs 8 0x321021732130321087a32173a3713270))).map Grid.toRows)
private def box27686_16_gram844_run0 : Option (Grid 12) := box27686_16_gram844_run0Rows.map Grid.ofRows
private theorem box27686_16_gram844_run0_eq : (box27686_16_gram843_left.bind (run row27686Orientation.signs 8 0x321021732130321087a32173a3713270)) = box27686_16_gram844_run0 := by decide +kernel

private theorem box27686_16_gram844_run : box27686_16_gram843_left.bind (run row27686Orientation.signs 8 0x321021732130321087a32173a3713270) = box27686_16_gram844_run0 :=
  box27686_16_gram844_run0_eq

private def box27686_16_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram844_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram844_left : Option (Grid 12) := box27686_16_gram844_leftRows.map Grid.ofRows
private theorem box27686_16_gram844_left_eq : splitChild? row27686Orientation.signs box27686_16_gram844_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram844_left := by decide +kernel

private def box27686_16_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram844_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram844_right : Option (Grid 12) := box27686_16_gram844_rightRows.map Grid.ofRows
private theorem box27686_16_gram844_right_eq : splitChild? row27686Orientation.signs box27686_16_gram844_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram844_right := by decide +kernel

private def box27686_16_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram844_left.bind (run row27686Orientation.signs 30 0x84a084938173807387a140319840632084738173217387a14371403184903270984084a743a78173a0738073a072607287a1a4718471a37143717031))).map Grid.toRows)
private def box27686_16_gram845_run0 : Option (Grid 12) := box27686_16_gram845_run0Rows.map Grid.ofRows
private theorem box27686_16_gram845_run0_eq : (box27686_16_gram844_left.bind (run row27686Orientation.signs 30 0x84a084938173807387a140319840632084738173217387a14371403184903270984084a743a78173a0738073a072607287a1a4718471a37143717031)) = box27686_16_gram845_run0 := by decide +kernel

private theorem box27686_16_gram845_run : box27686_16_gram844_left.bind (run row27686Orientation.signs 30 0x84a084938173807387a140319840632084738173217387a14371403184903270984084a743a78173a0738073a072607287a1a4718471a37143717031) = box27686_16_gram845_run0 :=
  box27686_16_gram845_run0_eq

private def box27686_16_gram845_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram845_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram845_left : Option (Grid 12) := box27686_16_gram845_leftRows.map Grid.ofRows
private theorem box27686_16_gram845_left_eq : splitChild? row27686Orientation.signs box27686_16_gram845_run0 0 0 1 10 (103035995500932) false = box27686_16_gram845_left := by decide +kernel

private def box27686_16_gram845_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram845_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram845_right : Option (Grid 12) := box27686_16_gram845_rightRows.map Grid.ofRows
private theorem box27686_16_gram845_right_eq : splitChild? row27686Orientation.signs box27686_16_gram845_run0 0 0 1 10 (103035995500932) true = box27686_16_gram845_right := by decide +kernel

private def box27686_16_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram845_left.bind (run row27686Orientation.signs 32 0x76919671976196b8619786756175917497839173763287a1967185719731984063b996b8b3989174819397839173807387a19671847197318621984061a5917481939783827391738073a6537653635287a184719174819397835273917387a153715341984091749783817387a175a184a154a1a471a3719840))).map Grid.toRows)
private def box27686_16_gram846_run0 : Option (Grid 12) := box27686_16_gram846_run0Rows.map Grid.ofRows
private theorem box27686_16_gram846_run0_eq : (box27686_16_gram845_left.bind (run row27686Orientation.signs 32 0x76919671976196b8619786756175917497839173763287a1967185719731984063b996b8b3989174819397839173807387a19671847197318621984061a5917481939783827391738073a6537653635287a184719174819397835273917387a153715341984091749783817387a175a184a154a1a471a3719840)) = box27686_16_gram846_run0 := by decide +kernel

private def box27686_16_gram846_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram846_run0.bind (run row27686Orientation.signs 29 0x76919671976196b8619786756175917497839173763287a1967185719731984063b996b8b3989174819397839173807387a19671847197318621))).map Grid.toRows)
private def box27686_16_gram846_run32 : Option (Grid 12) := box27686_16_gram846_run32Rows.map Grid.ofRows
private theorem box27686_16_gram846_run32_eq : (box27686_16_gram846_run0.bind (run row27686Orientation.signs 29 0x76919671976196b8619786756175917497839173763287a1967185719731984063b996b8b3989174819397839173807387a19671847197318621)) = box27686_16_gram846_run32 := by decide +kernel

private theorem box27686_16_gram846_run : box27686_16_gram845_left.bind (run row27686Orientation.signs 61 0x76919671976196b8619786756175917497839173763287a1967185719731984063b996b8b3989174819397839173807387a19671847197318621984061a5917481939783827391738073a6537653635287a184719174819397835273917387a153715341984091749783817387a175a184a154a1a471a3719840) = box27686_16_gram846_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x76919671976196b8619786756175917497839173763287a1967185719731984063b996b8b3989174819397839173807387a19671847197318621984061a5917481939783827391738073a6537653635287a184719174819397835273917387a153715341984091749783817387a175a184a154a1a471a3719840 box27686_16_gram846_run0_eq (box27686_16_gram846_run32_eq)

def box27686_16_gram846 : Tree 12 := .close 61 0x76919671976196b8619786756175917497839173763287a1967185719731984063b996b8b3989174819397839173807387a19671847197318621984061a5917481939783827391738073a6537653635287a184719174819397835273917387a153715341984091749783817387a175a184a154a1a471a3719840
private theorem box27686_16_gram846_checked : box27686_16_gram846.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram845_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram846_run (by decide +kernel)

private def box27686_16_gram847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram845_right.bind (run row27686Orientation.signs 32 0x108380728162706276816081826186b996b8617587a1967186717621984061a597838471a621984061a582738173807387a18471a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a184935273914384a153715341a273817387a175a154a1a471a3719840))).map Grid.toRows)
private def box27686_16_gram847_run0 : Option (Grid 12) := box27686_16_gram847_run0Rows.map Grid.ofRows
private theorem box27686_16_gram847_run0_eq : (box27686_16_gram845_right.bind (run row27686Orientation.signs 32 0x108380728162706276816081826186b996b8617587a1967186717621984061a597838471a621984061a582738173807387a18471a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a184935273914384a153715341a273817387a175a154a1a471a3719840)) = box27686_16_gram847_run0 := by decide +kernel

private def box27686_16_gram847_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram847_run0.bind (run row27686Orientation.signs 23 0x108380728162706276816081826186b996b8617587a1967186717621984061a597838471a621984061a582738173))).map Grid.toRows)
private def box27686_16_gram847_run32 : Option (Grid 12) := box27686_16_gram847_run32Rows.map Grid.ofRows
private theorem box27686_16_gram847_run32_eq : (box27686_16_gram847_run0.bind (run row27686Orientation.signs 23 0x108380728162706276816081826186b996b8617587a1967186717621984061a597838471a621984061a582738173)) = box27686_16_gram847_run32 := by decide +kernel

private theorem box27686_16_gram847_run : box27686_16_gram845_right.bind (run row27686Orientation.signs 55 0x108380728162706276816081826186b996b8617587a1967186717621984061a597838471a621984061a582738173807387a18471a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a184935273914384a153715341a273817387a175a154a1a471a3719840) = box27686_16_gram847_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x108380728162706276816081826186b996b8617587a1967186717621984061a597838471a621984061a582738173807387a18471a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a184935273914384a153715341a273817387a175a154a1a471a3719840 box27686_16_gram847_run0_eq (box27686_16_gram847_run32_eq)

def box27686_16_gram847 : Tree 12 := .close 55 0x108380728162706276816081826186b996b8617587a1967186717621984061a597838471a621984061a582738173807387a18471a62161a5817387a1a62161a5817387a1a62161a58173a6537653635287a184935273914384a153715341a273817387a175a154a1a471a3719840
private theorem box27686_16_gram847_checked : box27686_16_gram847.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram845_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram847_run (by decide +kernel)

def box27686_16_gram845 : Tree 12 := .split 30 0x84a084938173807387a140319840632084738173217387a14371403184903270984084a743a78173a0738073a072607287a1a4718471a37143717031 1 10 (103035995500932) box27686_16_gram846 box27686_16_gram847
private theorem box27686_16_gram845_checked : box27686_16_gram845.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram844_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram845_run box27686_16_gram845_left_eq box27686_16_gram845_right_eq box27686_16_gram846_checked box27686_16_gram847_checked

private def box27686_16_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram844_right.bind (run row27686Orientation.signs 32 0x61758173807387a176212130321084a76175817387a176216175817387a176212130321061a581737653635287a1a6212130321061a5a2735273817387a1a6212130321061a5a2738173a653635287a197312130321052738173914387a15371403121306320321043a781732173607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_16_gram848_run0 : Option (Grid 12) := box27686_16_gram848_run0Rows.map Grid.ofRows
private theorem box27686_16_gram848_run0_eq : (box27686_16_gram844_right.bind (run row27686Orientation.signs 32 0x61758173807387a176212130321084a76175817387a176216175817387a176212130321061a581737653635287a1a6212130321061a5a2735273817387a1a6212130321061a5a2738173a653635287a197312130321052738173914387a15371403121306320321043a781732173607287a175a1a471a37143717031)) = box27686_16_gram848_run0 := by decide +kernel

private def box27686_16_gram848_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram848_run0.bind (run row27686Orientation.signs 30 0x61758173807387a176212130321084a76175817387a176216175817387a176212130321061a581737653635287a1a6212130321061a5a27352738173))).map Grid.toRows)
private def box27686_16_gram848_run32 : Option (Grid 12) := box27686_16_gram848_run32Rows.map Grid.ofRows
private theorem box27686_16_gram848_run32_eq : (box27686_16_gram848_run0.bind (run row27686Orientation.signs 30 0x61758173807387a176212130321084a76175817387a176216175817387a176212130321061a581737653635287a1a6212130321061a5a27352738173)) = box27686_16_gram848_run32 := by decide +kernel

private theorem box27686_16_gram848_run : box27686_16_gram844_right.bind (run row27686Orientation.signs 62 0x61758173807387a176212130321084a76175817387a176216175817387a176212130321061a581737653635287a1a6212130321061a5a2735273817387a1a6212130321061a5a2738173a653635287a197312130321052738173914387a15371403121306320321043a781732173607287a175a1a471a37143717031) = box27686_16_gram848_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x61758173807387a176212130321084a76175817387a176216175817387a176212130321061a581737653635287a1a6212130321061a5a2735273817387a1a6212130321061a5a2738173a653635287a197312130321052738173914387a15371403121306320321043a781732173607287a175a1a471a37143717031 box27686_16_gram848_run0_eq (box27686_16_gram848_run32_eq)

private def box27686_16_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram848_run32 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram848_left : Option (Grid 12) := box27686_16_gram848_leftRows.map Grid.ofRows
private theorem box27686_16_gram848_left_eq : splitChild? row27686Orientation.signs box27686_16_gram848_run32 0 0 1 10 (103035995500932) false = box27686_16_gram848_left := by decide +kernel

private def box27686_16_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram848_run32 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram848_right : Option (Grid 12) := box27686_16_gram848_rightRows.map Grid.ofRows
private theorem box27686_16_gram848_right_eq : splitChild? row27686Orientation.signs box27686_16_gram848_run32 0 0 1 10 (103035995500932) true = box27686_16_gram848_right := by decide +kernel

private def box27686_16_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram848_left.bind (run row27686Orientation.signs 27 0x6321321063b8b3a6ba86218661a5617582738173763287a1a68186716371826163a8a685617585738273817387a175a1a6718671a371))).map Grid.toRows)
private def box27686_16_gram849_run0 : Option (Grid 12) := box27686_16_gram849_run0Rows.map Grid.ofRows
private theorem box27686_16_gram849_run0_eq : (box27686_16_gram848_left.bind (run row27686Orientation.signs 27 0x6321321063b8b3a6ba86218661a5617582738173763287a1a68186716371826163a8a685617585738273817387a175a1a6718671a371)) = box27686_16_gram849_run0 := by decide +kernel

private theorem box27686_16_gram849_run : box27686_16_gram848_left.bind (run row27686Orientation.signs 27 0x6321321063b8b3a6ba86218661a5617582738173763287a1a68186716371826163a8a685617585738273817387a175a1a6718671a371) = box27686_16_gram849_run0 :=
  box27686_16_gram849_run0_eq

def box27686_16_gram849 : Tree 12 := .close 27 0x6321321063b8b3a6ba86218661a5617582738173763287a1a68186716371826163a8a685617585738273817387a175a1a6718671a371
private theorem box27686_16_gram849_checked : box27686_16_gram849.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram848_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram849_run (by decide +kernel)

private def box27686_16_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram848_right.bind (run row27686Orientation.signs 32 0x98b6867176219840964096b898b664a561a581738073607287a184a1a68176816081a6719671867164714031984096b884a743a761758173807387a175a154a18671a471a3719840))).map Grid.toRows)
private def box27686_16_gram850_run0 : Option (Grid 12) := box27686_16_gram850_run0Rows.map Grid.ofRows
private theorem box27686_16_gram850_run0_eq : (box27686_16_gram848_right.bind (run row27686Orientation.signs 32 0x98b6867176219840964096b898b664a561a581738073607287a184a1a68176816081a6719671867164714031984096b884a743a761758173807387a175a154a18671a471a3719840)) = box27686_16_gram850_run0 := by decide +kernel

private def box27686_16_gram850_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram850_run0.bind (run row27686Orientation.signs 4 0x98b6867176219840))).map Grid.toRows)
private def box27686_16_gram850_run32 : Option (Grid 12) := box27686_16_gram850_run32Rows.map Grid.ofRows
private theorem box27686_16_gram850_run32_eq : (box27686_16_gram850_run0.bind (run row27686Orientation.signs 4 0x98b6867176219840)) = box27686_16_gram850_run32 := by decide +kernel

private theorem box27686_16_gram850_run : box27686_16_gram848_right.bind (run row27686Orientation.signs 36 0x98b6867176219840964096b898b664a561a581738073607287a184a1a68176816081a6719671867164714031984096b884a743a761758173807387a175a154a18671a471a3719840) = box27686_16_gram850_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b6867176219840964096b898b664a561a581738073607287a184a1a68176816081a6719671867164714031984096b884a743a761758173807387a175a154a18671a471a3719840 box27686_16_gram850_run0_eq (box27686_16_gram850_run32_eq)

def box27686_16_gram850 : Tree 12 := .close 36 0x98b6867176219840964096b898b664a561a581738073607287a184a1a68176816081a6719671867164714031984096b884a743a761758173807387a175a154a18671a471a3719840
private theorem box27686_16_gram850_checked : box27686_16_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram848_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram850_run (by decide +kernel)

def box27686_16_gram848 : Tree 12 := .split 62 0x61758173807387a176212130321084a76175817387a176216175817387a176212130321061a581737653635287a1a6212130321061a5a2735273817387a1a6212130321061a5a2738173a653635287a197312130321052738173914387a15371403121306320321043a781732173607287a175a1a471a37143717031 1 10 (103035995500932) box27686_16_gram849 box27686_16_gram850
private theorem box27686_16_gram848_checked : box27686_16_gram848.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram844_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram848_run box27686_16_gram848_left_eq box27686_16_gram848_right_eq box27686_16_gram849_checked box27686_16_gram850_checked

def box27686_16_gram844 : Tree 12 := .split 8 0x321021732130321087a32173a3713270 1 7 (-33774600269927) box27686_16_gram845 box27686_16_gram848
private theorem box27686_16_gram844_checked : box27686_16_gram844.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram843_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram844_run box27686_16_gram844_left_eq box27686_16_gram844_right_eq box27686_16_gram845_checked box27686_16_gram848_checked

private def box27686_16_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram843_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270))).map Grid.toRows)
private def box27686_16_gram851_run0 : Option (Grid 12) := box27686_16_gram851_run0Rows.map Grid.ofRows
private theorem box27686_16_gram851_run0_eq : (box27686_16_gram843_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270)) = box27686_16_gram851_run0 := by decide +kernel

private theorem box27686_16_gram851_run : box27686_16_gram843_right.bind (run row27686Orientation.signs 4 0x923087a3a3713270) = box27686_16_gram851_run0 :=
  box27686_16_gram851_run0_eq

private def box27686_16_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram851_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram851_left : Option (Grid 12) := box27686_16_gram851_leftRows.map Grid.ofRows
private theorem box27686_16_gram851_left_eq : splitChild? row27686Orientation.signs box27686_16_gram851_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram851_left := by decide +kernel

private def box27686_16_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram851_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram851_right : Option (Grid 12) := box27686_16_gram851_rightRows.map Grid.ofRows
private theorem box27686_16_gram851_right_eq : splitChild? row27686Orientation.signs box27686_16_gram851_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram851_right := by decide +kernel

private def box27686_16_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram851_left.bind (run row27686Orientation.signs 23 0x81939840403184a06320849391434371403198a03270a94043a7a974a0738073a072607287a1a471a37197317031))).map Grid.toRows)
private def box27686_16_gram852_run0 : Option (Grid 12) := box27686_16_gram852_run0Rows.map Grid.ofRows
private theorem box27686_16_gram852_run0_eq : (box27686_16_gram851_left.bind (run row27686Orientation.signs 23 0x81939840403184a06320849391434371403198a03270a94043a7a974a0738073a072607287a1a471a37197317031)) = box27686_16_gram852_run0 := by decide +kernel

private theorem box27686_16_gram852_run : box27686_16_gram851_left.bind (run row27686Orientation.signs 23 0x81939840403184a06320849391434371403198a03270a94043a7a974a0738073a072607287a1a471a37197317031) = box27686_16_gram852_run0 :=
  box27686_16_gram852_run0_eq

private def box27686_16_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram852_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram852_left : Option (Grid 12) := box27686_16_gram852_leftRows.map Grid.ofRows
private theorem box27686_16_gram852_left_eq : splitChild? row27686Orientation.signs box27686_16_gram852_run0 0 0 1 10 (103035995500932) false = box27686_16_gram852_left := by decide +kernel

private def box27686_16_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram852_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram852_right : Option (Grid 12) := box27686_16_gram852_rightRows.map Grid.ofRows
private theorem box27686_16_gram852_right_eq : splitChild? row27686Orientation.signs box27686_16_gram852_run0 0 0 1 10 (103035995500932) true = box27686_16_gram852_right := by decide +kernel

private def box27686_16_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram852_left.bind (run row27686Orientation.signs 32 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b18391738471973190318490b398b1849174b79397835273807387a153419840b3988193917354715371849098409174a9839783a273a073807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_16_gram853_run0 : Option (Grid 12) := box27686_16_gram853_run0Rows.map Grid.ofRows
private theorem box27686_16_gram853_run0_eq : (box27686_16_gram852_left.bind (run row27686Orientation.signs 32 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b18391738471973190318490b398b1849174b79397835273807387a153419840b3988193917354715371849098409174a9839783a273a073807387a175a184a1a471a371)) = box27686_16_gram853_run0 := by decide +kernel

private def box27686_16_gram853_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram853_run0.bind (run row27686Orientation.signs 32 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b1839173))).map Grid.toRows)
private def box27686_16_gram853_run32 : Option (Grid 12) := box27686_16_gram853_run32Rows.map Grid.ofRows
private theorem box27686_16_gram853_run32_eq : (box27686_16_gram853_run0.bind (run row27686Orientation.signs 32 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b1839173)) = box27686_16_gram853_run32 := by decide +kernel

private def box27686_16_gram853_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram853_run32.bind (run row27686Orientation.signs 32 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840))).map Grid.toRows)
private def box27686_16_gram853_run64 : Option (Grid 12) := box27686_16_gram853_run64Rows.map Grid.ofRows
private theorem box27686_16_gram853_run64_eq : (box27686_16_gram853_run32.bind (run row27686Orientation.signs 32 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840)) = box27686_16_gram853_run64 := by decide +kernel

private def box27686_16_gram853_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram853_run64.bind (run row27686Orientation.signs 23 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a97481938273))).map Grid.toRows)
private def box27686_16_gram853_run96 : Option (Grid 12) := box27686_16_gram853_run96Rows.map Grid.ofRows
private theorem box27686_16_gram853_run96_eq : (box27686_16_gram853_run64.bind (run row27686Orientation.signs 23 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a97481938273)) = box27686_16_gram853_run96 := by decide +kernel

private theorem box27686_16_gram853_run : box27686_16_gram852_left.bind (run row27686Orientation.signs 119 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b18391738471973190318490b398b1849174b79397835273807387a153419840b3988193917354715371849098409174a9839783a273a073807387a175a184a1a471a371) = box27686_16_gram853_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b18391738471973190318490b398b1849174b79397835273807387a153419840b3988193917354715371849098409174a9839783a273a073807387a175a184a1a471a371 box27686_16_gram853_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b1839173 box27686_16_gram853_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840 box27686_16_gram853_run64_eq (box27686_16_gram853_run96_eq)))

def box27686_16_gram853 : Tree 12 := .close 119 0x986396726372763276817620861086b963b960a996b892b8b398b29782b696a586a561a5a685b265a974819382739173a6538653635287a1b7819571857195418541973192a084909840b198b597b29752b6917497838173807387a1b781a081957184719541903192a084909840b198b597b297b18481939173b7819571847195419731903192a084909840b198b197b184a97491749783807387a1b781a08184719031849098408193b18391738471973190318490b398b1849174b79397835273807387a153419840b3988193917354715371849098409174a9839783a273a073807387a175a184a1a471a371
private theorem box27686_16_gram853_checked : box27686_16_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram852_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram853_run (by decide +kernel)

private def box27686_16_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram852_right.bind (run row27686Orientation.signs 4 0x75a184a154a1a471))).map Grid.toRows)
private def box27686_16_gram854_run0 : Option (Grid 12) := box27686_16_gram854_run0Rows.map Grid.ofRows
private theorem box27686_16_gram854_run0_eq : (box27686_16_gram852_right.bind (run row27686Orientation.signs 4 0x75a184a154a1a471)) = box27686_16_gram854_run0 := by decide +kernel

private theorem box27686_16_gram854_run : box27686_16_gram852_right.bind (run row27686Orientation.signs 4 0x75a184a154a1a471) = box27686_16_gram854_run0 :=
  box27686_16_gram854_run0_eq

private def box27686_16_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram854_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram854_left : Option (Grid 12) := box27686_16_gram854_leftRows.map Grid.ofRows
private theorem box27686_16_gram854_left_eq : splitChild? row27686Orientation.signs box27686_16_gram854_run0 0 0 3 7 (81584725255150) false = box27686_16_gram854_left := by decide +kernel

private def box27686_16_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram854_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram854_right : Option (Grid 12) := box27686_16_gram854_rightRows.map Grid.ofRows
private theorem box27686_16_gram854_right_eq : splitChild? row27686Orientation.signs box27686_16_gram854_run0 0 0 3 7 (81584725255150) true = box27686_16_gram854_right := by decide +kernel

private def box27686_16_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram854_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978396719571954185417621984096b886a561a59783857321738073a65376539143635287a13270984043a78493819352739143a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram855_run0 : Option (Grid 12) := box27686_16_gram855_run0Rows.map Grid.ofRows
private theorem box27686_16_gram855_run0_eq : (box27686_16_gram854_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967586756375978396719571954185417621984096b886a561a59783857321738073a65376539143635287a13270984043a78493819352739143a3715371437170313270)) = box27686_16_gram855_run0 := by decide +kernel

private def box27686_16_gram855_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram855_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696758675))).map Grid.toRows)
private def box27686_16_gram855_run32 : Option (Grid 12) := box27686_16_gram855_run32Rows.map Grid.ofRows
private theorem box27686_16_gram855_run32_eq : (box27686_16_gram855_run0.bind (run row27686Orientation.signs 6 0x63b996b8b39898b696758675)) = box27686_16_gram855_run32 := by decide +kernel

private theorem box27686_16_gram855_run : box27686_16_gram854_left.bind (run row27686Orientation.signs 38 0x63b996b8b39898b6967586756375978396719571954185417621984096b886a561a59783857321738073a65376539143635287a13270984043a78493819352739143a3715371437170313270) = box27686_16_gram855_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x63b996b8b39898b6967586756375978396719571954185417621984096b886a561a59783857321738073a65376539143635287a13270984043a78493819352739143a3715371437170313270 box27686_16_gram855_run0_eq (box27686_16_gram855_run32_eq)

def box27686_16_gram855 : Tree 12 := .close 38 0x63b996b8b39898b6967586756375978396719571954185417621984096b886a561a59783857321738073a65376539143635287a13270984043a78493819352739143a3715371437170313270
private theorem box27686_16_gram855_checked : box27686_16_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram854_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram855_run (by decide +kernel)

private def box27686_16_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram854_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a19671867195717621984061a5849381939783217380739753a65376539143635287a19541327043a7819352739143a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram856_run0 : Option (Grid 12) := box27686_16_gram856_run0Rows.map Grid.ofRows
private theorem box27686_16_gram856_run0_eq : (box27686_16_gram854_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586759783857387a19671867195717621984061a5849381939783217380739753a65376539143635287a19541327043a7819352739143a3715371437170313270)) = box27686_16_gram856_run0 := by decide +kernel

private def box27686_16_gram856_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram856_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_16_gram856_run32 : Option (Grid 12) := box27686_16_gram856_run32Rows.map Grid.ofRows
private theorem box27686_16_gram856_run32_eq : (box27686_16_gram856_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_16_gram856_run32 := by decide +kernel

private theorem box27686_16_gram856_run : box27686_16_gram854_right.bind (run row27686Orientation.signs 36 0x86b996b898b6967586759783857387a19671867195717621984061a5849381939783217380739753a65376539143635287a19541327043a7819352739143a3715371437170313270) = box27686_16_gram856_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b6967586759783857387a19671867195717621984061a5849381939783217380739753a65376539143635287a19541327043a7819352739143a3715371437170313270 box27686_16_gram856_run0_eq (box27686_16_gram856_run32_eq)

def box27686_16_gram856 : Tree 12 := .close 36 0x86b996b898b6967586759783857387a19671867195717621984061a5849381939783217380739753a65376539143635287a19541327043a7819352739143a3715371437170313270
private theorem box27686_16_gram856_checked : box27686_16_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram854_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram856_run (by decide +kernel)

def box27686_16_gram854 : Tree 12 := .split 4 0x75a184a154a1a471 3 7 (81584725255150) box27686_16_gram855 box27686_16_gram856
private theorem box27686_16_gram854_checked : box27686_16_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram852_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram854_run box27686_16_gram854_left_eq box27686_16_gram854_right_eq box27686_16_gram855_checked box27686_16_gram856_checked

def box27686_16_gram852 : Tree 12 := .split 23 0x81939840403184a06320849391434371403198a03270a94043a7a974a0738073a072607287a1a471a37197317031 1 10 (103035995500932) box27686_16_gram853 box27686_16_gram854
private theorem box27686_16_gram852_checked : box27686_16_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram851_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram852_run box27686_16_gram852_left_eq box27686_16_gram852_right_eq box27686_16_gram853_checked box27686_16_gram854_checked

private def box27686_16_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram851_right.bind (run row27686Orientation.signs 3 0x327076517031))).map Grid.toRows)
private def box27686_16_gram857_run0 : Option (Grid 12) := box27686_16_gram857_run0Rows.map Grid.ofRows
private theorem box27686_16_gram857_run0_eq : (box27686_16_gram851_right.bind (run row27686Orientation.signs 3 0x327076517031)) = box27686_16_gram857_run0 := by decide +kernel

private theorem box27686_16_gram857_run : box27686_16_gram851_right.bind (run row27686Orientation.signs 3 0x327076517031) = box27686_16_gram857_run0 :=
  box27686_16_gram857_run0_eq

private def box27686_16_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram857_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram857_left : Option (Grid 12) := box27686_16_gram857_leftRows.map Grid.ofRows
private theorem box27686_16_gram857_left_eq : splitChild? row27686Orientation.signs box27686_16_gram857_run0 0 0 1 10 (103035995500932) false = box27686_16_gram857_left := by decide +kernel

private def box27686_16_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram857_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram857_right : Option (Grid 12) := box27686_16_gram857_rightRows.map Grid.ofRows
private theorem box27686_16_gram857_right_eq : splitChild? row27686Orientation.signs box27686_16_gram857_run0 0 0 1 10 (103035995500932) true = box27686_16_gram857_right := by decide +kernel

private def box27686_16_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram857_left.bind (run row27686Orientation.signs 15 0x84a184a7817387a15273817387a1537163208173607287a175a154a1a471))).map Grid.toRows)
private def box27686_16_gram858_run0 : Option (Grid 12) := box27686_16_gram858_run0Rows.map Grid.ofRows
private theorem box27686_16_gram858_run0_eq : (box27686_16_gram857_left.bind (run row27686Orientation.signs 15 0x84a184a7817387a15273817387a1537163208173607287a175a154a1a471)) = box27686_16_gram858_run0 := by decide +kernel

private theorem box27686_16_gram858_run : box27686_16_gram857_left.bind (run row27686Orientation.signs 15 0x84a184a7817387a15273817387a1537163208173607287a175a154a1a471) = box27686_16_gram858_run0 :=
  box27686_16_gram858_run0_eq

private def box27686_16_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram858_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram858_left : Option (Grid 12) := box27686_16_gram858_leftRows.map Grid.ofRows
private theorem box27686_16_gram858_left_eq : splitChild? row27686Orientation.signs box27686_16_gram858_run0 0 0 3 7 (81584725255150) false = box27686_16_gram858_left := by decide +kernel

private def box27686_16_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram858_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram858_right : Option (Grid 12) := box27686_16_gram858_rightRows.map Grid.ofRows
private theorem box27686_16_gram858_right_eq : splitChild? row27686Orientation.signs box27686_16_gram858_run0 0 0 3 7 (81584725255150) true = box27686_16_gram858_right := by decide +kernel

private def box27686_16_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram858_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839671867195417621984096b88675617597838573817321738073914387a184a18671405176213270984043a761a58173217380735073a65376536352a371537170313270))).map Grid.toRows)
private def box27686_16_gram859_run0 : Option (Grid 12) := box27686_16_gram859_run0Rows.map Grid.ofRows
private theorem box27686_16_gram859_run0_eq : (box27686_16_gram858_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597839671867195417621984096b88675617597838573817321738073914387a184a18671405176213270984043a761a58173217380735073a65376536352a371537170313270)) = box27686_16_gram859_run0 := by decide +kernel

private def box27686_16_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram859_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978396718671))).map Grid.toRows)
private def box27686_16_gram859_run32 : Option (Grid 12) := box27686_16_gram859_run32Rows.map Grid.ofRows
private theorem box27686_16_gram859_run32_eq : (box27686_16_gram859_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696756375978396718671)) = box27686_16_gram859_run32 := by decide +kernel

private theorem box27686_16_gram859_run : box27686_16_gram858_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b69675637597839671867195417621984096b88675617597838573817321738073914387a184a18671405176213270984043a761a58173217380735073a65376536352a371537170313270) = box27686_16_gram859_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b69675637597839671867195417621984096b88675617597838573817321738073914387a184a18671405176213270984043a761a58173217380735073a65376536352a371537170313270 box27686_16_gram859_run0_eq (box27686_16_gram859_run32_eq)

def box27686_16_gram859 : Tree 12 := .close 41 0x63b996b8b39898b69675637597839671867195417621984096b88675617597838573817321738073914387a184a18671405176213270984043a761a58173217380735073a65376536352a371537170313270
private theorem box27686_16_gram859_checked : box27686_16_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram859_run (by decide +kernel)

private def box27686_16_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram858_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967186717621984096b88675617597838573217384a186714051954176213270984061a58173217380735073a653765391436352a371437170313270))).map Grid.toRows)
private def box27686_16_gram860_run0 : Option (Grid 12) := box27686_16_gram860_run0Rows.map Grid.ofRows
private theorem box27686_16_gram860_run0_eq : (box27686_16_gram858_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759783967186717621984096b88675617597838573217384a186714051954176213270984061a58173217380735073a653765391436352a371437170313270)) = box27686_16_gram860_run0 := by decide +kernel

private def box27686_16_gram860_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram860_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675))).map Grid.toRows)
private def box27686_16_gram860_run32 : Option (Grid 12) := box27686_16_gram860_run32Rows.map Grid.ofRows
private theorem box27686_16_gram860_run32_eq : (box27686_16_gram860_run0.bind (run row27686Orientation.signs 5 0x63b996b8b39898b69675)) = box27686_16_gram860_run32 := by decide +kernel

private theorem box27686_16_gram860_run : box27686_16_gram858_right.bind (run row27686Orientation.signs 37 0x63b996b8b39898b6967563759783967186717621984096b88675617597838573217384a186714051954176213270984061a58173217380735073a653765391436352a371437170313270) = box27686_16_gram860_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b8b39898b6967563759783967186717621984096b88675617597838573217384a186714051954176213270984061a58173217380735073a653765391436352a371437170313270 box27686_16_gram860_run0_eq (box27686_16_gram860_run32_eq)

def box27686_16_gram860 : Tree 12 := .close 37 0x63b996b8b39898b6967563759783967186717621984096b88675617597838573217384a186714051954176213270984061a58173217380735073a653765391436352a371437170313270
private theorem box27686_16_gram860_checked : box27686_16_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram858_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram860_run (by decide +kernel)

def box27686_16_gram858 : Tree 12 := .split 15 0x84a184a7817387a15273817387a1537163208173607287a175a154a1a471 3 7 (81584725255150) box27686_16_gram859 box27686_16_gram860
private theorem box27686_16_gram858_checked : box27686_16_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram857_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram858_run box27686_16_gram858_left_eq box27686_16_gram858_right_eq box27686_16_gram859_checked box27686_16_gram860_checked

private def box27686_16_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram857_right.bind (run row27686Orientation.signs 13 0x817384a787a15273817387a1537163208173607287a175a1a471))).map Grid.toRows)
private def box27686_16_gram861_run0 : Option (Grid 12) := box27686_16_gram861_run0Rows.map Grid.ofRows
private theorem box27686_16_gram861_run0_eq : (box27686_16_gram857_right.bind (run row27686Orientation.signs 13 0x817384a787a15273817387a1537163208173607287a175a1a471)) = box27686_16_gram861_run0 := by decide +kernel

private theorem box27686_16_gram861_run : box27686_16_gram857_right.bind (run row27686Orientation.signs 13 0x817384a787a15273817387a1537163208173607287a175a1a471) = box27686_16_gram861_run0 :=
  box27686_16_gram861_run0_eq

private def box27686_16_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram861_run0 0 0 3 7 (81584725255150) false).map Grid.toRows)
private def box27686_16_gram861_left : Option (Grid 12) := box27686_16_gram861_leftRows.map Grid.ofRows
private theorem box27686_16_gram861_left_eq : splitChild? row27686Orientation.signs box27686_16_gram861_run0 0 0 3 7 (81584725255150) false = box27686_16_gram861_left := by decide +kernel

private def box27686_16_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram861_run0 0 0 3 7 (81584725255150) true).map Grid.toRows)
private def box27686_16_gram861_right : Option (Grid 12) := box27686_16_gram861_rightRows.map Grid.ofRows
private theorem box27686_16_gram861_right_eq : splitChild? row27686Orientation.signs box27686_16_gram861_run0 0 0 3 7 (81584725255150) true = box27686_16_gram861_right := by decide +kernel

private def box27686_16_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram861_left.bind (run row27686Orientation.signs 32 0x409898b6807387a184a196718671762196b8617597838173217387a1867176219840321061a58173217380737653914387a184a14031a621327043a761a5a27381732173a653635287a1a371537170313270))).map Grid.toRows)
private def box27686_16_gram862_run0 : Option (Grid 12) := box27686_16_gram862_run0Rows.map Grid.ofRows
private theorem box27686_16_gram862_run0_eq : (box27686_16_gram861_left.bind (run row27686Orientation.signs 32 0x409898b6807387a184a196718671762196b8617597838173217387a1867176219840321061a58173217380737653914387a184a14031a621327043a761a5a27381732173a653635287a1a371537170313270)) = box27686_16_gram862_run0 := by decide +kernel

private def box27686_16_gram862_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram862_run0.bind (run row27686Orientation.signs 9 0x409898b6807387a184a196718671762196b8))).map Grid.toRows)
private def box27686_16_gram862_run32 : Option (Grid 12) := box27686_16_gram862_run32Rows.map Grid.ofRows
private theorem box27686_16_gram862_run32_eq : (box27686_16_gram862_run0.bind (run row27686Orientation.signs 9 0x409898b6807387a184a196718671762196b8)) = box27686_16_gram862_run32 := by decide +kernel

private theorem box27686_16_gram862_run : box27686_16_gram861_left.bind (run row27686Orientation.signs 41 0x409898b6807387a184a196718671762196b8617597838173217387a1867176219840321061a58173217380737653914387a184a14031a621327043a761a5a27381732173a653635287a1a371537170313270) = box27686_16_gram862_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409898b6807387a184a196718671762196b8617597838173217387a1867176219840321061a58173217380737653914387a184a14031a621327043a761a5a27381732173a653635287a1a371537170313270 box27686_16_gram862_run0_eq (box27686_16_gram862_run32_eq)

def box27686_16_gram862 : Tree 12 := .close 41 0x409898b6807387a184a196718671762196b8617597838173217387a1867176219840321061a58173217380737653914387a184a14031a621327043a761a5a27381732173a653635287a1a371537170313270
private theorem box27686_16_gram862_checked : box27686_16_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram862_run (by decide +kernel)

private def box27686_16_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram861_right.bind (run row27686Orientation.signs 32 0x409898b6967186717621984096b8617597832173807387a184a18671762132a0984061a5a27381732173807376539143a07287a184a14031a62132a043a761a5a27381732173a073a653a072635287a1a371537170313270))).map Grid.toRows)
private def box27686_16_gram863_run0 : Option (Grid 12) := box27686_16_gram863_run0Rows.map Grid.ofRows
private theorem box27686_16_gram863_run0_eq : (box27686_16_gram861_right.bind (run row27686Orientation.signs 32 0x409898b6967186717621984096b8617597832173807387a184a18671762132a0984061a5a27381732173807376539143a07287a184a14031a62132a043a761a5a27381732173a073a653a072635287a1a371537170313270)) = box27686_16_gram863_run0 := by decide +kernel

private def box27686_16_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram863_run0.bind (run row27686Orientation.signs 12 0x409898b6967186717621984096b8617597832173807387a1))).map Grid.toRows)
private def box27686_16_gram863_run32 : Option (Grid 12) := box27686_16_gram863_run32Rows.map Grid.ofRows
private theorem box27686_16_gram863_run32_eq : (box27686_16_gram863_run0.bind (run row27686Orientation.signs 12 0x409898b6967186717621984096b8617597832173807387a1)) = box27686_16_gram863_run32 := by decide +kernel

private theorem box27686_16_gram863_run : box27686_16_gram861_right.bind (run row27686Orientation.signs 44 0x409898b6967186717621984096b8617597832173807387a184a18671762132a0984061a5a27381732173807376539143a07287a184a14031a62132a043a761a5a27381732173a073a653a072635287a1a371537170313270) = box27686_16_gram863_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x409898b6967186717621984096b8617597832173807387a184a18671762132a0984061a5a27381732173807376539143a07287a184a14031a62132a043a761a5a27381732173a073a653a072635287a1a371537170313270 box27686_16_gram863_run0_eq (box27686_16_gram863_run32_eq)

def box27686_16_gram863 : Tree 12 := .close 44 0x409898b6967186717621984096b8617597832173807387a184a18671762132a0984061a5a27381732173807376539143a07287a184a14031a62132a043a761a5a27381732173a073a653a072635287a1a371537170313270
private theorem box27686_16_gram863_checked : box27686_16_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram861_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram863_run (by decide +kernel)

def box27686_16_gram861 : Tree 12 := .split 13 0x817384a787a15273817387a1537163208173607287a175a1a471 3 7 (81584725255150) box27686_16_gram862 box27686_16_gram863
private theorem box27686_16_gram861_checked : box27686_16_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram857_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram861_run box27686_16_gram861_left_eq box27686_16_gram861_right_eq box27686_16_gram862_checked box27686_16_gram863_checked

def box27686_16_gram857 : Tree 12 := .split 3 0x327076517031 1 10 (103035995500932) box27686_16_gram858 box27686_16_gram861
private theorem box27686_16_gram857_checked : box27686_16_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram851_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram857_run box27686_16_gram857_left_eq box27686_16_gram857_right_eq box27686_16_gram858_checked box27686_16_gram861_checked

def box27686_16_gram851 : Tree 12 := .split 4 0x923087a3a3713270 1 7 (-33774600269927) box27686_16_gram852 box27686_16_gram857
private theorem box27686_16_gram851_checked : box27686_16_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram843_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram851_run box27686_16_gram851_left_eq box27686_16_gram851_right_eq box27686_16_gram852_checked box27686_16_gram857_checked

def box27686_16_gram843 : Tree 12 := .split 0 0x0 3 7 (75615993679327) box27686_16_gram844 box27686_16_gram851
theorem box27686_16_gram843_checked : box27686_16_gram843.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram827_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram843_run box27686_16_gram843_left_eq box27686_16_gram843_right_eq box27686_16_gram844_checked box27686_16_gram851_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

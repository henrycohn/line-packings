module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram2674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2673_left.bind (run row27686Orientation.signs 5 0x3210637275a121303210))).map Grid.toRows)
private def box27686_30_gram2674_run0 : Option (Grid 12) := box27686_30_gram2674_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2674_run0_eq : (box27686_30_gram2673_left.bind (run row27686Orientation.signs 5 0x3210637275a121303210)) = box27686_30_gram2674_run0 := by decide +kernel

private theorem box27686_30_gram2674_run : box27686_30_gram2673_left.bind (run row27686Orientation.signs 5 0x3210637275a121303210) = box27686_30_gram2674_run0 :=
  box27686_30_gram2674_run0_eq

private def box27686_30_gram2674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2674_run0 0 0 1 7 (-40828986136859) false).map Grid.toRows)
private def box27686_30_gram2674_left : Option (Grid 12) := box27686_30_gram2674_leftRows.map Grid.ofRows
private theorem box27686_30_gram2674_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2674_run0 0 0 1 7 (-40828986136859) false = box27686_30_gram2674_left := by decide +kernel

private def box27686_30_gram2674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2674_run0 0 0 1 7 (-40828986136859) true).map Grid.toRows)
private def box27686_30_gram2674_right : Option (Grid 12) := box27686_30_gram2674_rightRows.map Grid.ofRows
private theorem box27686_30_gram2674_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2674_run0 0 0 1 7 (-40828986136859) true = box27686_30_gram2674_right := by decide +kernel

private def box27686_30_gram2675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2674_left.bind (run row27686Orientation.signs 16 0x5273321021733210217332102173321021735371321043a7217375a1a471a371))).map Grid.toRows)
private def box27686_30_gram2675_run0 : Option (Grid 12) := box27686_30_gram2675_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2675_run0_eq : (box27686_30_gram2674_left.bind (run row27686Orientation.signs 16 0x5273321021733210217332102173321021735371321043a7217375a1a471a371)) = box27686_30_gram2675_run0 := by decide +kernel

private theorem box27686_30_gram2675_run : box27686_30_gram2674_left.bind (run row27686Orientation.signs 16 0x5273321021733210217332102173321021735371321043a7217375a1a471a371) = box27686_30_gram2675_run0 :=
  box27686_30_gram2675_run0_eq

private def box27686_30_gram2675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2675_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2675_left : Option (Grid 12) := box27686_30_gram2675_leftRows.map Grid.ofRows
private theorem box27686_30_gram2675_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2675_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2675_left := by decide +kernel

private def box27686_30_gram2675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2675_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2675_right : Option (Grid 12) := box27686_30_gram2675_rightRows.map Grid.ofRows
private theorem box27686_30_gram2675_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2675_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2675_right := by decide +kernel

private def box27686_30_gram2676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2675_left.bind (run row27686Orientation.signs 32 0x61a52173a621321061a52173a621321061a5a273217332102173321081732173a653765391439043635287a197314031321043a787a321739143a37143717031))).map Grid.toRows)
private def box27686_30_gram2676_run0 : Option (Grid 12) := box27686_30_gram2676_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2676_run0_eq : (box27686_30_gram2675_left.bind (run row27686Orientation.signs 32 0x61a52173a621321061a52173a621321061a5a273217332102173321081732173a653765391439043635287a197314031321043a787a321739143a37143717031)) = box27686_30_gram2676_run0 := by decide +kernel

private theorem box27686_30_gram2676_run : box27686_30_gram2675_left.bind (run row27686Orientation.signs 32 0x61a52173a621321061a52173a621321061a5a273217332102173321081732173a653765391439043635287a197314031321043a787a321739143a37143717031) = box27686_30_gram2676_run0 :=
  box27686_30_gram2676_run0_eq

private def box27686_30_gram2676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2676_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2676_left : Option (Grid 12) := box27686_30_gram2676_leftRows.map Grid.ofRows
private theorem box27686_30_gram2676_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2676_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2676_left := by decide +kernel

private def box27686_30_gram2676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2676_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2676_right : Option (Grid 12) := box27686_30_gram2676_rightRows.map Grid.ofRows
private theorem box27686_30_gram2676_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2676_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2676_right := by decide +kernel

private def box27686_30_gram2677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2676_left.bind (run row27686Orientation.signs 21 0x8162826186b996b898b68273817396718621984084a7617587a382a38273807387a175a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram2677_run0 : Option (Grid 12) := box27686_30_gram2677_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2677_run0_eq : (box27686_30_gram2676_left.bind (run row27686Orientation.signs 21 0x8162826186b996b898b68273817396718621984084a7617587a382a38273807387a175a1a471a3717621)) = box27686_30_gram2677_run0 := by decide +kernel

private theorem box27686_30_gram2677_run : box27686_30_gram2676_left.bind (run row27686Orientation.signs 21 0x8162826186b996b898b68273817396718621984084a7617587a382a38273807387a175a1a471a3717621) = box27686_30_gram2677_run0 :=
  box27686_30_gram2677_run0_eq

def box27686_30_gram2677 : Tree 12 := .close 21 0x8162826186b996b898b68273817396718621984084a7617587a382a38273807387a175a1a471a3717621
private theorem box27686_30_gram2677_checked : box27686_30_gram2677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2676_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2677_run (by decide +kernel)

private def box27686_30_gram2678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2676_right.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a19671403186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a37176213210))).map Grid.toRows)
private def box27686_30_gram2678_run0 : Option (Grid 12) := box27686_30_gram2678_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2678_run0_eq : (box27686_30_gram2676_right.bind (run row27686Orientation.signs 32 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a19671403186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a37176213210)) = box27686_30_gram2678_run0 := by decide +kernel

private def box27686_30_gram2678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2678_run0.bind (run row27686Orientation.signs 8 0x96b898b69671973186217621984086b9))).map Grid.toRows)
private def box27686_30_gram2678_run32 : Option (Grid 12) := box27686_30_gram2678_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2678_run32_eq : (box27686_30_gram2678_run0.bind (run row27686Orientation.signs 8 0x96b898b69671973186217621984086b9)) = box27686_30_gram2678_run32 := by decide +kernel

private theorem box27686_30_gram2678_run : box27686_30_gram2676_right.bind (run row27686Orientation.signs 40 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a19671403186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a37176213210) = box27686_30_gram2678_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a19671403186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a37176213210 box27686_30_gram2678_run0_eq (box27686_30_gram2678_run32_eq)

def box27686_30_gram2678 : Tree 12 := .close 40 0x96b898b69671973186217621984086b996b884a798b6617582738173217380739143904387a19671403186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a37176213210
private theorem box27686_30_gram2678_checked : box27686_30_gram2678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2676_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2678_run (by decide +kernel)

def box27686_30_gram2676 : Tree 12 := .split 32 0x61a52173a621321061a52173a621321061a5a273217332102173321081732173a653765391439043635287a197314031321043a787a321739143a37143717031 1 10 (125308936066736) box27686_30_gram2677 box27686_30_gram2678
private theorem box27686_30_gram2676_checked : box27686_30_gram2676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2675_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2676_run box27686_30_gram2676_left_eq box27686_30_gram2676_right_eq box27686_30_gram2677_checked box27686_30_gram2678_checked

private def box27686_30_gram2679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2675_right.bind (run row27686Orientation.signs 32 0x617521737621321061752173762132106175217376213210217332108173217387a197313210817321739143904387a14031327043a761a587a3a65376536352a37143717031))).map Grid.toRows)
private def box27686_30_gram2679_run0 : Option (Grid 12) := box27686_30_gram2679_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2679_run0_eq : (box27686_30_gram2675_right.bind (run row27686Orientation.signs 32 0x617521737621321061752173762132106175217376213210217332108173217387a197313210817321739143904387a14031327043a761a587a3a65376536352a37143717031)) = box27686_30_gram2679_run0 := by decide +kernel

private def box27686_30_gram2679_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2679_run0.bind (run row27686Orientation.signs 3 0x617521737621))).map Grid.toRows)
private def box27686_30_gram2679_run32 : Option (Grid 12) := box27686_30_gram2679_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2679_run32_eq : (box27686_30_gram2679_run0.bind (run row27686Orientation.signs 3 0x617521737621)) = box27686_30_gram2679_run32 := by decide +kernel

private theorem box27686_30_gram2679_run : box27686_30_gram2675_right.bind (run row27686Orientation.signs 35 0x617521737621321061752173762132106175217376213210217332108173217387a197313210817321739143904387a14031327043a761a587a3a65376536352a37143717031) = box27686_30_gram2679_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x617521737621321061752173762132106175217376213210217332108173217387a197313210817321739143904387a14031327043a761a587a3a65376536352a37143717031 box27686_30_gram2679_run0_eq (box27686_30_gram2679_run32_eq)

private def box27686_30_gram2679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2679_run32 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2679_left : Option (Grid 12) := box27686_30_gram2679_leftRows.map Grid.ofRows
private theorem box27686_30_gram2679_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2679_run32 0 0 1 10 (125308936066736) false = box27686_30_gram2679_left := by decide +kernel

private def box27686_30_gram2679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2679_run32 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2679_right : Option (Grid 12) := box27686_30_gram2679_rightRows.map Grid.ofRows
private theorem box27686_30_gram2679_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2679_run32 0 0 1 10 (125308936066736) true = box27686_30_gram2679_right := by decide +kernel

private def box27686_30_gram2680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2679_left.bind (run row27686Orientation.signs 31 0x10838173807281628732826186b996b898b66175827381738073967186217621984084a7617587a382a3a27382738173807387a175a182a1a471a3717621))).map Grid.toRows)
private def box27686_30_gram2680_run0 : Option (Grid 12) := box27686_30_gram2680_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2680_run0_eq : (box27686_30_gram2679_left.bind (run row27686Orientation.signs 31 0x10838173807281628732826186b996b898b66175827381738073967186217621984084a7617587a382a3a27382738173807387a175a182a1a471a3717621)) = box27686_30_gram2680_run0 := by decide +kernel

private theorem box27686_30_gram2680_run : box27686_30_gram2679_left.bind (run row27686Orientation.signs 31 0x10838173807281628732826186b996b898b66175827381738073967186217621984084a7617587a382a3a27382738173807387a175a182a1a471a3717621) = box27686_30_gram2680_run0 :=
  box27686_30_gram2680_run0_eq

def box27686_30_gram2680 : Tree 12 := .close 31 0x10838173807281628732826186b996b898b66175827381738073967186217621984084a7617587a382a3a27382738173807387a175a182a1a471a3717621
private theorem box27686_30_gram2680_checked : box27686_30_gram2680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2679_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2680_run (by decide +kernel)

private def box27686_30_gram2681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2679_right.bind (run row27686Orientation.signs 31 0x86b996b898b696719731984086b996b884a798b69143904387a1967186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_30_gram2681_run0 : Option (Grid 12) := box27686_30_gram2681_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2681_run0_eq : (box27686_30_gram2679_right.bind (run row27686Orientation.signs 31 0x86b996b898b696719731984086b996b884a798b69143904387a1967186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a371)) = box27686_30_gram2681_run0 := by decide +kernel

private theorem box27686_30_gram2681_run : box27686_30_gram2679_right.bind (run row27686Orientation.signs 31 0x86b996b898b696719731984086b996b884a798b69143904387a1967186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a371) = box27686_30_gram2681_run0 :=
  box27686_30_gram2681_run0_eq

def box27686_30_gram2681 : Tree 12 := .close 31 0x86b996b898b696719731984086b996b884a798b69143904387a1967186217621984084a743a7617587a382a3a27382738173807387a175a182a1a471a371
private theorem box27686_30_gram2681_checked : box27686_30_gram2681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2679_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2681_run (by decide +kernel)

def box27686_30_gram2679 : Tree 12 := .split 35 0x617521737621321061752173762132106175217376213210217332108173217387a197313210817321739143904387a14031327043a761a587a3a65376536352a37143717031 1 10 (125308936066736) box27686_30_gram2680 box27686_30_gram2681
private theorem box27686_30_gram2679_checked : box27686_30_gram2679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2675_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2679_run box27686_30_gram2679_left_eq box27686_30_gram2679_right_eq box27686_30_gram2680_checked box27686_30_gram2681_checked

def box27686_30_gram2675 : Tree 12 := .split 16 0x5273321021733210217332102173321021735371321043a7217375a1a471a371 3 7 (51137553204794) box27686_30_gram2676 box27686_30_gram2679
private theorem box27686_30_gram2675_checked : box27686_30_gram2675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2674_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2675_run box27686_30_gram2675_left_eq box27686_30_gram2675_right_eq box27686_30_gram2676_checked box27686_30_gram2679_checked

private def box27686_30_gram2682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2674_right.bind (run row27686Orientation.signs 11 0x61a5a6537653635232105273217375a1a47153714371))).map Grid.toRows)
private def box27686_30_gram2682_run0 : Option (Grid 12) := box27686_30_gram2682_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2682_run0_eq : (box27686_30_gram2674_right.bind (run row27686Orientation.signs 11 0x61a5a6537653635232105273217375a1a47153714371)) = box27686_30_gram2682_run0 := by decide +kernel

private theorem box27686_30_gram2682_run : box27686_30_gram2674_right.bind (run row27686Orientation.signs 11 0x61a5a6537653635232105273217375a1a47153714371) = box27686_30_gram2682_run0 :=
  box27686_30_gram2682_run0_eq

private def box27686_30_gram2682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2682_run0 0 0 3 7 (51137553204794) false).map Grid.toRows)
private def box27686_30_gram2682_left : Option (Grid 12) := box27686_30_gram2682_leftRows.map Grid.ofRows
private theorem box27686_30_gram2682_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2682_run0 0 0 3 7 (51137553204794) false = box27686_30_gram2682_left := by decide +kernel

private def box27686_30_gram2682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2682_run0 0 0 3 7 (51137553204794) true).map Grid.toRows)
private def box27686_30_gram2682_right : Option (Grid 12) := box27686_30_gram2682_rightRows.map Grid.ofRows
private theorem box27686_30_gram2682_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2682_run0 0 0 3 7 (51137553204794) true = box27686_30_gram2682_right := by decide +kernel

private def box27686_30_gram2683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2682_left.bind (run row27686Orientation.signs 23 0x61752173762132102173321021733210b7942173973132108273217391435031321043a787a32173a37153717031))).map Grid.toRows)
private def box27686_30_gram2683_run0 : Option (Grid 12) := box27686_30_gram2683_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2683_run0_eq : (box27686_30_gram2682_left.bind (run row27686Orientation.signs 23 0x61752173762132102173321021733210b7942173973132108273217391435031321043a787a32173a37153717031)) = box27686_30_gram2683_run0 := by decide +kernel

private theorem box27686_30_gram2683_run : box27686_30_gram2682_left.bind (run row27686Orientation.signs 23 0x61752173762132102173321021733210b7942173973132108273217391435031321043a787a32173a37153717031) = box27686_30_gram2683_run0 :=
  box27686_30_gram2683_run0_eq

private def box27686_30_gram2683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2683_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2683_left : Option (Grid 12) := box27686_30_gram2683_leftRows.map Grid.ofRows
private theorem box27686_30_gram2683_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2683_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2683_left := by decide +kernel

private def box27686_30_gram2683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2683_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2683_right : Option (Grid 12) := box27686_30_gram2683_rightRows.map Grid.ofRows
private theorem box27686_30_gram2683_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2683_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2683_right := by decide +kernel

private def box27686_30_gram2684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2683_left.bind (run row27686Orientation.signs 32 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640321084a764a5857382735273817321738073605287a182a1647153714031a621321043a7617587a3a273527381732173507387a175a154a1a471a37176213210))).map Grid.toRows)
private def box27686_30_gram2684_run0 : Option (Grid 12) := box27686_30_gram2684_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2684_run0_eq : (box27686_30_gram2683_left.bind (run row27686Orientation.signs 32 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640321084a764a5857382735273817321738073605287a182a1647153714031a621321043a7617587a3a273527381732173507387a175a154a1a471a37176213210)) = box27686_30_gram2684_run0 := by decide +kernel

private def box27686_30_gram2684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2684_run0.bind (run row27686Orientation.signs 32 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640))).map Grid.toRows)
private def box27686_30_gram2684_run32 : Option (Grid 12) := box27686_30_gram2684_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2684_run32_eq : (box27686_30_gram2684_run0.bind (run row27686Orientation.signs 32 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640)) = box27686_30_gram2684_run32 := by decide +kernel

private def box27686_30_gram2684_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2684_run32.bind (run row27686Orientation.signs 15 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b785))).map Grid.toRows)
private def box27686_30_gram2684_run64 : Option (Grid 12) := box27686_30_gram2684_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2684_run64_eq : (box27686_30_gram2684_run32.bind (run row27686Orientation.signs 15 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b785)) = box27686_30_gram2684_run64 := by decide +kernel

private theorem box27686_30_gram2684_run : box27686_30_gram2683_left.bind (run row27686Orientation.signs 79 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640321084a764a5857382735273817321738073605287a182a1647153714031a621321043a7617587a3a273527381732173507387a175a154a1a471a37176213210) = box27686_30_gram2684_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640321084a764a5857382735273817321738073605287a182a1647153714031a621321043a7617587a3a273527381732173507387a175a154a1a471a37176213210 box27686_30_gram2684_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640 box27686_30_gram2684_run32_eq (box27686_30_gram2684_run64_eq))

def box27686_30_gram2684 : Tree 12 := .close 79 0x81626132826186b963b996b898b6b3769840964086b963b996b898b6b7856475b375617584a1b7818541862176219840964096b898b6b5866475b17582738173217380736352605287a185a184a1b7818471647150318621762198409640321084a764a5857382735273817321738073605287a182a1647153714031a621321043a7617587a3a273527381732173507387a175a154a1a471a37176213210
private theorem box27686_30_gram2684_checked : box27686_30_gram2684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2683_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2684_run (by decide +kernel)

private def box27686_30_gram2685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2683_right.bind (run row27686Orientation.signs 8 0x87a1817387a1403184a743a787a3a371))).map Grid.toRows)
private def box27686_30_gram2685_run0 : Option (Grid 12) := box27686_30_gram2685_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2685_run0_eq : (box27686_30_gram2683_right.bind (run row27686Orientation.signs 8 0x87a1817387a1403184a743a787a3a371)) = box27686_30_gram2685_run0 := by decide +kernel

private theorem box27686_30_gram2685_run : box27686_30_gram2683_right.bind (run row27686Orientation.signs 8 0x87a1817387a1403184a743a787a3a371) = box27686_30_gram2685_run0 :=
  box27686_30_gram2685_run0_eq

private def box27686_30_gram2685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2685_run0 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2685_left : Option (Grid 12) := box27686_30_gram2685_leftRows.map Grid.ofRows
private theorem box27686_30_gram2685_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2685_run0 0 0 1 7 (-35352679045231) false = box27686_30_gram2685_left := by decide +kernel

private def box27686_30_gram2685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2685_run0 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2685_right : Option (Grid 12) := box27686_30_gram2685_rightRows.map Grid.ofRows
private theorem box27686_30_gram2685_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2685_run0 0 0 1 7 (-35352679045231) true = box27686_30_gram2685_right := by decide +kernel

private def box27686_30_gram2686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2685_left.bind (run row27686Orientation.signs 32 0x81b991b898b6b1766175b1938173b7819671973186217621984084a7b384b18487a382a380a3b193a27381732173a07380739143904375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_30_gram2686_run0 : Option (Grid 12) := box27686_30_gram2686_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2686_run0_eq : (box27686_30_gram2685_left.bind (run row27686Orientation.signs 32 0x81b991b898b6b1766175b1938173b7819671973186217621984084a7b384b18487a382a380a3b193a27381732173a07380739143904375a1a4718471a37143717031)) = box27686_30_gram2686_run0 := by decide +kernel

private def box27686_30_gram2686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2686_run0.bind (run row27686Orientation.signs 1 0x81b9))).map Grid.toRows)
private def box27686_30_gram2686_run32 : Option (Grid 12) := box27686_30_gram2686_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2686_run32_eq : (box27686_30_gram2686_run0.bind (run row27686Orientation.signs 1 0x81b9)) = box27686_30_gram2686_run32 := by decide +kernel

private theorem box27686_30_gram2686_run : box27686_30_gram2685_left.bind (run row27686Orientation.signs 33 0x81b991b898b6b1766175b1938173b7819671973186217621984084a7b384b18487a382a380a3b193a27381732173a07380739143904375a1a4718471a37143717031) = box27686_30_gram2686_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81b991b898b6b1766175b1938173b7819671973186217621984084a7b384b18487a382a380a3b193a27381732173a07380739143904375a1a4718471a37143717031 box27686_30_gram2686_run0_eq (box27686_30_gram2686_run32_eq)

def box27686_30_gram2686 : Tree 12 := .close 33 0x81b991b898b6b1766175b1938173b7819671973186217621984084a7b384b18487a382a380a3b193a27381732173a07380739143904375a1a4718471a37143717031
private theorem box27686_30_gram2686_checked : box27686_30_gram2686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2685_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2686_run (by decide +kernel)

private def box27686_30_gram2687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2685_right.bind (run row27686Orientation.signs 31 0x63b996b898b6b376b794b384b781967184716371973186217621984084a743a7617587a382a380a3a27382732173a073914387a175a1a371437170317621))).map Grid.toRows)
private def box27686_30_gram2687_run0 : Option (Grid 12) := box27686_30_gram2687_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2687_run0_eq : (box27686_30_gram2685_right.bind (run row27686Orientation.signs 31 0x63b996b898b6b376b794b384b781967184716371973186217621984084a743a7617587a382a380a3a27382732173a073914387a175a1a371437170317621)) = box27686_30_gram2687_run0 := by decide +kernel

private theorem box27686_30_gram2687_run : box27686_30_gram2685_right.bind (run row27686Orientation.signs 31 0x63b996b898b6b376b794b384b781967184716371973186217621984084a743a7617587a382a380a3a27382732173a073914387a175a1a371437170317621) = box27686_30_gram2687_run0 :=
  box27686_30_gram2687_run0_eq

def box27686_30_gram2687 : Tree 12 := .close 31 0x63b996b898b6b376b794b384b781967184716371973186217621984084a743a7617587a382a380a3a27382732173a073914387a175a1a371437170317621
private theorem box27686_30_gram2687_checked : box27686_30_gram2687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2685_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2687_run (by decide +kernel)

def box27686_30_gram2685 : Tree 12 := .split 8 0x87a1817387a1403184a743a787a3a371 1 7 (-35352679045231) box27686_30_gram2686 box27686_30_gram2687
private theorem box27686_30_gram2685_checked : box27686_30_gram2685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2683_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2685_run box27686_30_gram2685_left_eq box27686_30_gram2685_right_eq box27686_30_gram2686_checked box27686_30_gram2687_checked

def box27686_30_gram2683 : Tree 12 := .split 23 0x61752173762132102173321021733210b7942173973132108273217391435031321043a787a32173a37153717031 1 10 (125308936066736) box27686_30_gram2684 box27686_30_gram2685
private theorem box27686_30_gram2683_checked : box27686_30_gram2683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2682_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2683_run box27686_30_gram2683_left_eq box27686_30_gram2683_right_eq box27686_30_gram2684_checked box27686_30_gram2685_checked

private def box27686_30_gram2688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2682_right.bind (run row27686Orientation.signs 21 0x21733210217332106175b79421739731321082732173914340317621321043a787a32173a37143717031))).map Grid.toRows)
private def box27686_30_gram2688_run0 : Option (Grid 12) := box27686_30_gram2688_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2688_run0_eq : (box27686_30_gram2682_right.bind (run row27686Orientation.signs 21 0x21733210217332106175b79421739731321082732173914340317621321043a787a32173a37143717031)) = box27686_30_gram2688_run0 := by decide +kernel

private theorem box27686_30_gram2688_run : box27686_30_gram2682_right.bind (run row27686Orientation.signs 21 0x21733210217332106175b79421739731321082732173914340317621321043a787a32173a37143717031) = box27686_30_gram2688_run0 :=
  box27686_30_gram2688_run0_eq

private def box27686_30_gram2688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2688_run0 0 0 1 10 (125308936066736) false).map Grid.toRows)
private def box27686_30_gram2688_left : Option (Grid 12) := box27686_30_gram2688_leftRows.map Grid.ofRows
private theorem box27686_30_gram2688_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2688_run0 0 0 1 10 (125308936066736) false = box27686_30_gram2688_left := by decide +kernel

private def box27686_30_gram2688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2688_run0 0 0 1 10 (125308936066736) true).map Grid.toRows)
private def box27686_30_gram2688_right : Option (Grid 12) := box27686_30_gram2688_rightRows.map Grid.ofRows
private theorem box27686_30_gram2688_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2688_run0 0 0 1 10 (125308936066736) true = box27686_30_gram2688_right := by decide +kernel

private def box27686_30_gram2689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2688_left.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1b78186217621b5866175527381732173807387a15371854186217621321084a7b175617587a382a38573a2738173217387a175a154a182a1a471a37176213210))).map Grid.toRows)
private def box27686_30_gram2689_run0 : Option (Grid 12) := box27686_30_gram2689_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2689_run0_eq : (box27686_30_gram2688_left.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1b78186217621b5866175527381732173807387a15371854186217621321084a7b175617587a382a38573a2738173217387a175a154a182a1a471a37176213210)) = box27686_30_gram2689_run0 := by decide +kernel

private def box27686_30_gram2689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2689_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1))).map Grid.toRows)
private def box27686_30_gram2689_run32 : Option (Grid 12) := box27686_30_gram2689_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2689_run32_eq : (box27686_30_gram2689_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1)) = box27686_30_gram2689_run32 := by decide +kernel

private def box27686_30_gram2689_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2689_run32.bind (run row27686Orientation.signs 4 0x21b6b17661a56175))).map Grid.toRows)
private def box27686_30_gram2689_run64 : Option (Grid 12) := box27686_30_gram2689_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2689_run64_eq : (box27686_30_gram2689_run32.bind (run row27686Orientation.signs 4 0x21b6b17661a56175)) = box27686_30_gram2689_run64 := by decide +kernel

private theorem box27686_30_gram2689_run : box27686_30_gram2688_left.bind (run row27686Orientation.signs 68 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1b78186217621b5866175527381732173807387a15371854186217621321084a7b175617587a382a38573a2738173217387a175a154a182a1a471a37176213210) = box27686_30_gram2689_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1b78186217621b5866175527381732173807387a15371854186217621321084a7b175617587a382a38573a2738173217387a175a154a182a1a471a37176213210 box27686_30_gram2689_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1 box27686_30_gram2689_run32_eq (box27686_30_gram2689_run64_eq))

def box27686_30_gram2689 : Tree 12 := .close 68 0x21b6b17661a56175b265b593b193b283a653b5627632b281b371954163b891b8b376b176b193b78387a1b781b38163719840b176b785b1756175b16585738273817387a185a184a1b78186217621b5866175527381732173807387a15371854186217621321084a7b175617587a382a38573a2738173217387a175a154a182a1a471a37176213210
private theorem box27686_30_gram2689_checked : box27686_30_gram2689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2688_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2689_run (by decide +kernel)

private def box27686_30_gram2690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2688_right.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a182a150317621321084a7957482a3a27352738173217380735073914387a164a16471537153414031321043a7a675617587a3217375a154a1a471a37176213210))).map Grid.toRows)
private def box27686_30_gram2690_run0 : Option (Grid 12) := box27686_30_gram2690_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2690_run0_eq : (box27686_30_gram2688_right.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a182a150317621321084a7957482a3a27352738173217380735073914387a164a16471537153414031321043a7a675617587a3217375a154a1a471a37176213210)) = box27686_30_gram2690_run0 := by decide +kernel

private def box27686_30_gram2690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2690_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a1))).map Grid.toRows)
private def box27686_30_gram2690_run32 : Option (Grid 12) := box27686_30_gram2690_run32Rows.map Grid.ofRows
private theorem box27686_30_gram2690_run32_eq : (box27686_30_gram2690_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a1)) = box27686_30_gram2690_run32 := by decide +kernel

private def box27686_30_gram2690_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2690_run32.bind (run row27686Orientation.signs 10 0x96b898b696b898b696b898b696b898b696b898b6))).map Grid.toRows)
private def box27686_30_gram2690_run64 : Option (Grid 12) := box27686_30_gram2690_run64Rows.map Grid.ofRows
private theorem box27686_30_gram2690_run64_eq : (box27686_30_gram2690_run32.bind (run row27686Orientation.signs 10 0x96b898b696b898b696b898b696b898b696b898b6)) = box27686_30_gram2690_run64 := by decide +kernel

private theorem box27686_30_gram2690_run : box27686_30_gram2688_right.bind (run row27686Orientation.signs 74 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a182a150317621321084a7957482a3a27352738173217380735073914387a164a16471537153414031321043a7a675617587a3217375a154a1a471a37176213210) = box27686_30_gram2690_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a182a150317621321084a7957482a3a27352738173217380735073914387a164a16471537153414031321043a7a675617587a3217375a154a1a471a37176213210 box27686_30_gram2690_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a1 box27686_30_gram2690_run32_eq (box27686_30_gram2690_run64_eq))

private def box27686_30_gram2690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2690_run64 0 0 1 7 (-35352679045231) false).map Grid.toRows)
private def box27686_30_gram2690_left : Option (Grid 12) := box27686_30_gram2690_leftRows.map Grid.ofRows
private theorem box27686_30_gram2690_left_eq : splitChild? row27686Orientation.signs box27686_30_gram2690_run64 0 0 1 7 (-35352679045231) false = box27686_30_gram2690_left := by decide +kernel

private def box27686_30_gram2690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram2690_run64 0 0 1 7 (-35352679045231) true).map Grid.toRows)
private def box27686_30_gram2690_right : Option (Grid 12) := box27686_30_gram2690_rightRows.map Grid.ofRows
private theorem box27686_30_gram2690_right_eq : splitChild? row27686Orientation.signs box27686_30_gram2690_run64 0 0 1 7 (-35352679045231) true = box27686_30_gram2690_right := by decide +kernel

private def box27686_30_gram2691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2690_left.bind (run row27686Orientation.signs 26 0x81628132826132a086b996b898b696756175957482a3a27381732173a07397539543a07275a15471a37153714371973170317621))).map Grid.toRows)
private def box27686_30_gram2691_run0 : Option (Grid 12) := box27686_30_gram2691_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2691_run0_eq : (box27686_30_gram2690_left.bind (run row27686Orientation.signs 26 0x81628132826132a086b996b898b696756175957482a3a27381732173a07397539543a07275a15471a37153714371973170317621)) = box27686_30_gram2691_run0 := by decide +kernel

private theorem box27686_30_gram2691_run : box27686_30_gram2690_left.bind (run row27686Orientation.signs 26 0x81628132826132a086b996b898b696756175957482a3a27381732173a07397539543a07275a15471a37153714371973170317621) = box27686_30_gram2691_run0 :=
  box27686_30_gram2691_run0_eq

def box27686_30_gram2691 : Tree 12 := .close 26 0x81628132826132a086b996b898b696756175957482a3a27381732173a07397539543a07275a15471a37153714371973170317621
private theorem box27686_30_gram2691_checked : box27686_30_gram2691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2690_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2691_run (by decide +kernel)

private def box27686_30_gram2692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram2690_right.bind (run row27686Orientation.signs 24 0x763276816371321086b963b996b8b39898b696756175957487a3817321739753954387a175a15471a371537143717621))).map Grid.toRows)
private def box27686_30_gram2692_run0 : Option (Grid 12) := box27686_30_gram2692_run0Rows.map Grid.ofRows
private theorem box27686_30_gram2692_run0_eq : (box27686_30_gram2690_right.bind (run row27686Orientation.signs 24 0x763276816371321086b963b996b8b39898b696756175957487a3817321739753954387a175a15471a371537143717621)) = box27686_30_gram2692_run0 := by decide +kernel

private theorem box27686_30_gram2692_run : box27686_30_gram2690_right.bind (run row27686Orientation.signs 24 0x763276816371321086b963b996b8b39898b696756175957487a3817321739753954387a175a15471a371537143717621) = box27686_30_gram2692_run0 :=
  box27686_30_gram2692_run0_eq

def box27686_30_gram2692 : Tree 12 := .close 24 0x763276816371321086b963b996b8b39898b696756175957487a3817321739753954387a175a15471a371537143717621
private theorem box27686_30_gram2692_checked : box27686_30_gram2692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2690_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram2692_run (by decide +kernel)

def box27686_30_gram2690 : Tree 12 := .split 74 0x96b898b696b898b696b898b696b898b696b898b6984096b898b684a1862196b898b69840964096b898b66475617582a381732173807387a184a16471862176219840964032106475617581732173605287a184a182a150317621321084a7957482a3a27352738173217380735073914387a164a16471537153414031321043a7a675617587a3217375a154a1a471a37176213210 1 7 (-35352679045231) box27686_30_gram2691 box27686_30_gram2692
private theorem box27686_30_gram2690_checked : box27686_30_gram2690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2688_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2690_run box27686_30_gram2690_left_eq box27686_30_gram2690_right_eq box27686_30_gram2691_checked box27686_30_gram2692_checked

def box27686_30_gram2688 : Tree 12 := .split 21 0x21733210217332106175b79421739731321082732173914340317621321043a787a32173a37143717031 1 10 (125308936066736) box27686_30_gram2689 box27686_30_gram2690
private theorem box27686_30_gram2688_checked : box27686_30_gram2688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2682_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2688_run box27686_30_gram2688_left_eq box27686_30_gram2688_right_eq box27686_30_gram2689_checked box27686_30_gram2690_checked

def box27686_30_gram2682 : Tree 12 := .split 11 0x61a5a6537653635232105273217375a1a47153714371 3 7 (51137553204794) box27686_30_gram2683 box27686_30_gram2688
private theorem box27686_30_gram2682_checked : box27686_30_gram2682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2674_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2682_run box27686_30_gram2682_left_eq box27686_30_gram2682_right_eq box27686_30_gram2683_checked box27686_30_gram2688_checked

def box27686_30_gram2674 : Tree 12 := .split 5 0x3210637275a121303210 1 7 (-40828986136859) box27686_30_gram2675 box27686_30_gram2682
theorem box27686_30_gram2674_checked : box27686_30_gram2674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram2673_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram2674_run box27686_30_gram2674_left_eq box27686_30_gram2674_right_eq box27686_30_gram2675_checked box27686_30_gram2682_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

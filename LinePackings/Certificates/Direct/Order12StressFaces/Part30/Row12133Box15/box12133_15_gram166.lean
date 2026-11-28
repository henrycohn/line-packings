module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram165_left.bind (run row12133Orientation.signs 2 0x81434381))).map Grid.toRows)
private def box12133_15_gram166_run0 : Option (Grid 12) := box12133_15_gram166_run0Rows.map Grid.ofRows
private theorem box12133_15_gram166_run0_eq : (box12133_15_gram165_left.bind (run row12133Orientation.signs 2 0x81434381)) = box12133_15_gram166_run0 := by decide +kernel

private theorem box12133_15_gram166_run : box12133_15_gram165_left.bind (run row12133Orientation.signs 2 0x81434381) = box12133_15_gram166_run0 :=
  box12133_15_gram166_run0_eq

private def box12133_15_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram166_run0 0 0 1 10 (52354182665581) false).map Grid.toRows)
private def box12133_15_gram166_left : Option (Grid 12) := box12133_15_gram166_leftRows.map Grid.ofRows
private theorem box12133_15_gram166_left_eq : splitChild? row12133Orientation.signs box12133_15_gram166_run0 0 0 1 10 (52354182665581) false = box12133_15_gram166_left := by decide +kernel

private def box12133_15_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram166_run0 0 0 1 10 (52354182665581) true).map Grid.toRows)
private def box12133_15_gram166_right : Option (Grid 12) := box12133_15_gram166_rightRows.map Grid.ofRows
private theorem box12133_15_gram166_right_eq : splitChild? row12133Orientation.signs box12133_15_gram166_run0 0 0 1 10 (52354182665581) true = box12133_15_gram166_right := by decide +kernel

private def box12133_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram166_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram167_run0 : Option (Grid 12) := box12133_15_gram167_run0Rows.map Grid.ofRows
private theorem box12133_15_gram167_run0_eq : (box12133_15_gram166_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram167_run0 := by decide +kernel

private theorem box12133_15_gram167_run : box12133_15_gram166_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram167_run0 :=
  box12133_15_gram167_run0_eq

private def box12133_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram167_run0 0 0 4 8 (53189426773585) false).map Grid.toRows)
private def box12133_15_gram167_left : Option (Grid 12) := box12133_15_gram167_leftRows.map Grid.ofRows
private theorem box12133_15_gram167_left_eq : splitChild? row12133Orientation.signs box12133_15_gram167_run0 0 0 4 8 (53189426773585) false = box12133_15_gram167_left := by decide +kernel

private def box12133_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram167_run0 0 0 4 8 (53189426773585) true).map Grid.toRows)
private def box12133_15_gram167_right : Option (Grid 12) := box12133_15_gram167_rightRows.map Grid.ofRows
private theorem box12133_15_gram167_right_eq : splitChild? row12133Orientation.signs box12133_15_gram167_run0 0 0 4 8 (53189426773585) true = box12133_15_gram167_right := by decide +kernel

private def box12133_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram167_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b03121303210b398938421b343b19381324021304210b398b198938442b3b493814343b1b2314031324021304210b39843b19381408180314031324042109384b493814343b19381408180314031b398b1989384814393814381b498918481434381))).map Grid.toRows)
private def box12133_15_gram168_run0 : Option (Grid 12) := box12133_15_gram168_run0Rows.map Grid.ofRows
private theorem box12133_15_gram168_run0_eq : (box12133_15_gram167_left.bind (run row12133Orientation.signs 32 0xb062603232b1b231b03121303210b398938421b343b19381324021304210b398b198938442b3b493814343b1b2314031324021304210b39843b19381408180314031324042109384b493814343b19381408180314031b398b1989384814393814381b498918481434381)) = box12133_15_gram168_run0 := by decide +kernel

private def box12133_15_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram168_run0.bind (run row12133Orientation.signs 21 0xb062603232b1b231b03121303210b398938421b343b19381324021304210b398b198938442b3b4938143))).map Grid.toRows)
private def box12133_15_gram168_run32 : Option (Grid 12) := box12133_15_gram168_run32Rows.map Grid.ofRows
private theorem box12133_15_gram168_run32_eq : (box12133_15_gram168_run0.bind (run row12133Orientation.signs 21 0xb062603232b1b231b03121303210b398938421b343b19381324021304210b398b198938442b3b4938143)) = box12133_15_gram168_run32 := by decide +kernel

private theorem box12133_15_gram168_run : box12133_15_gram167_left.bind (run row12133Orientation.signs 53 0xb062603232b1b231b03121303210b398938421b343b19381324021304210b398b198938442b3b493814343b1b2314031324021304210b39843b19381408180314031324042109384b493814343b19381408180314031b398b1989384814393814381b498918481434381) = box12133_15_gram168_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0xb062603232b1b231b03121303210b398938421b343b19381324021304210b398b198938442b3b493814343b1b2314031324021304210b39843b19381408180314031324042109384b493814343b19381408180314031b398b1989384814393814381b498918481434381 box12133_15_gram168_run0_eq (box12133_15_gram168_run32_eq)

def box12133_15_gram168 : Tree 12 := .close 53 0xb062603232b1b231b03121303210b398938421b343b19381324021304210b398b198938442b3b493814343b1b2314031324021304210b39843b19381408180314031324042109384b493814343b19381408180314031b398b1989384814393814381b498918481434381
private theorem box12133_15_gram168_checked : box12133_15_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram167_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram168_run (by decide +kernel)

private def box12133_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram167_right.bind (run row12133Orientation.signs 14 0x4031814343b1b198b384814343b1b384b184b498b198918481434381))).map Grid.toRows)
private def box12133_15_gram169_run0 : Option (Grid 12) := box12133_15_gram169_run0Rows.map Grid.ofRows
private theorem box12133_15_gram169_run0_eq : (box12133_15_gram167_right.bind (run row12133Orientation.signs 14 0x4031814343b1b198b384814343b1b384b184b498b198918481434381)) = box12133_15_gram169_run0 := by decide +kernel

private theorem box12133_15_gram169_run : box12133_15_gram167_right.bind (run row12133Orientation.signs 14 0x4031814343b1b198b384814343b1b384b184b498b198918481434381) = box12133_15_gram169_run0 :=
  box12133_15_gram169_run0_eq

private def box12133_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram169_run0 0 0 1 8 (177786934857557) false).map Grid.toRows)
private def box12133_15_gram169_left : Option (Grid 12) := box12133_15_gram169_leftRows.map Grid.ofRows
private theorem box12133_15_gram169_left_eq : splitChild? row12133Orientation.signs box12133_15_gram169_run0 0 0 1 8 (177786934857557) false = box12133_15_gram169_left := by decide +kernel

private def box12133_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram169_run0 0 0 1 8 (177786934857557) true).map Grid.toRows)
private def box12133_15_gram169_right : Option (Grid 12) := box12133_15_gram169_rightRows.map Grid.ofRows
private theorem box12133_15_gram169_right_eq : splitChild? row12133Orientation.signs box12133_15_gram169_run0 0 0 1 8 (177786934857557) true = box12133_15_gram169_right := by decide +kernel

private def box12133_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram169_left.bind (run row12133Orientation.signs 24 0x213032404210213032404210213054b8b08451834031b5803240421043b140315398b198b3849384b043438140818031))).map Grid.toRows)
private def box12133_15_gram170_run0 : Option (Grid 12) := box12133_15_gram170_run0Rows.map Grid.ofRows
private theorem box12133_15_gram170_run0_eq : (box12133_15_gram169_left.bind (run row12133Orientation.signs 24 0x213032404210213032404210213054b8b08451834031b5803240421043b140315398b198b3849384b043438140818031)) = box12133_15_gram170_run0 := by decide +kernel

private theorem box12133_15_gram170_run : box12133_15_gram169_left.bind (run row12133Orientation.signs 24 0x213032404210213032404210213054b8b08451834031b5803240421043b140315398b198b3849384b043438140818031) = box12133_15_gram170_run0 :=
  box12133_15_gram170_run0_eq

private def box12133_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram170_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram170_left : Option (Grid 12) := box12133_15_gram170_leftRows.map Grid.ofRows
private theorem box12133_15_gram170_left_eq : splitChild? row12133Orientation.signs box12133_15_gram170_run0 0 0 1 10 (41115277309591) false = box12133_15_gram170_left := by decide +kernel

private def box12133_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram170_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram170_right : Option (Grid 12) := box12133_15_gram170_rightRows.map Grid.ofRows
private theorem box12133_15_gram170_right_eq : splitChild? row12133Orientation.signs box12133_15_gram170_run0 0 0 1 10 (41115277309591) true = box12133_15_gram170_right := by decide +kernel

private def box12133_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram170_left.bind (run row12133Orientation.signs 25 0x60b2b0626032b2312130321021b332402130421042b332402130421042b332402130421042b33240213042b342a132404210))).map Grid.toRows)
private def box12133_15_gram171_run0 : Option (Grid 12) := box12133_15_gram171_run0Rows.map Grid.ofRows
private theorem box12133_15_gram171_run0_eq : (box12133_15_gram170_left.bind (run row12133Orientation.signs 25 0x60b2b0626032b2312130321021b332402130421042b332402130421042b332402130421042b33240213042b342a132404210)) = box12133_15_gram171_run0 := by decide +kernel

private theorem box12133_15_gram171_run : box12133_15_gram170_left.bind (run row12133Orientation.signs 25 0x60b2b0626032b2312130321021b332402130421042b332402130421042b332402130421042b33240213042b342a132404210) = box12133_15_gram171_run0 :=
  box12133_15_gram171_run0_eq

def box12133_15_gram171 : Tree 12 := .close 25 0x60b2b0626032b2312130321021b332402130421042b332402130421042b332402130421042b33240213042b342a132404210
private theorem box12133_15_gram171_checked : box12133_15_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram170_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram171_run (by decide +kernel)

private def box12133_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram170_right.bind (run row12133Orientation.signs 16 0x5183537132404210213051a43240421054b8b5a175a142a1ba8551a4ba84a841))).map Grid.toRows)
private def box12133_15_gram172_run0 : Option (Grid 12) := box12133_15_gram172_run0Rows.map Grid.ofRows
private theorem box12133_15_gram172_run0_eq : (box12133_15_gram170_right.bind (run row12133Orientation.signs 16 0x5183537132404210213051a43240421054b8b5a175a142a1ba8551a4ba84a841)) = box12133_15_gram172_run0 := by decide +kernel

private theorem box12133_15_gram172_run : box12133_15_gram170_right.bind (run row12133Orientation.signs 16 0x5183537132404210213051a43240421054b8b5a175a142a1ba8551a4ba84a841) = box12133_15_gram172_run0 :=
  box12133_15_gram172_run0_eq

private def box12133_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram172_run0 0 0 4 8 (61774820460330) false).map Grid.toRows)
private def box12133_15_gram172_left : Option (Grid 12) := box12133_15_gram172_leftRows.map Grid.ofRows
private theorem box12133_15_gram172_left_eq : splitChild? row12133Orientation.signs box12133_15_gram172_run0 0 0 4 8 (61774820460330) false = box12133_15_gram172_left := by decide +kernel

private def box12133_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram172_run0 0 0 4 8 (61774820460330) true).map Grid.toRows)
private def box12133_15_gram172_right : Option (Grid 12) := box12133_15_gram172_rightRows.map Grid.ofRows
private theorem box12133_15_gram172_right_eq : splitChild? row12133Orientation.signs box12133_15_gram172_run0 0 0 4 8 (61774820460330) true = box12133_15_gram172_right := by decide +kernel

private def box12133_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram172_left.bind (run row12133Orientation.signs 32 0x715275a12130321021ba72b6b7a6ba8551a45183b7a1b5a1b2a1a251ba412130321021ba54b8b4985398b198ba85ba8493849184b5a1ba814381a251a8412130))).map Grid.toRows)
private def box12133_15_gram173_run0 : Option (Grid 12) := box12133_15_gram173_run0Rows.map Grid.ofRows
private theorem box12133_15_gram173_run0_eq : (box12133_15_gram172_left.bind (run row12133Orientation.signs 32 0x715275a12130321021ba72b6b7a6ba8551a45183b7a1b5a1b2a1a251ba412130321021ba54b8b4985398b198ba85ba8493849184b5a1ba814381a251a8412130)) = box12133_15_gram173_run0 := by decide +kernel

private theorem box12133_15_gram173_run : box12133_15_gram172_left.bind (run row12133Orientation.signs 32 0x715275a12130321021ba72b6b7a6ba8551a45183b7a1b5a1b2a1a251ba412130321021ba54b8b4985398b198ba85ba8493849184b5a1ba814381a251a8412130) = box12133_15_gram173_run0 :=
  box12133_15_gram173_run0_eq

def box12133_15_gram173 : Tree 12 := .close 32 0x715275a12130321021ba72b6b7a6ba8551a45183b7a1b5a1b2a1a251ba412130321021ba54b8b4985398b198ba85ba8493849184b5a1ba814381a251a8412130
private theorem box12133_15_gram173_checked : box12133_15_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram172_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram173_run (by decide +kernel)

private def box12133_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram172_right.bind (run row12133Orientation.signs 17 0xb3212130321021bab184a251ba412130321021bab498b198ba85ba849184a251a841))).map Grid.toRows)
private def box12133_15_gram174_run0 : Option (Grid 12) := box12133_15_gram174_run0Rows.map Grid.ofRows
private theorem box12133_15_gram174_run0_eq : (box12133_15_gram172_right.bind (run row12133Orientation.signs 17 0xb3212130321021bab184a251ba412130321021bab498b198ba85ba849184a251a841)) = box12133_15_gram174_run0 := by decide +kernel

private theorem box12133_15_gram174_run : box12133_15_gram172_right.bind (run row12133Orientation.signs 17 0xb3212130321021bab184a251ba412130321021bab498b198ba85ba849184a251a841) = box12133_15_gram174_run0 :=
  box12133_15_gram174_run0_eq

def box12133_15_gram174 : Tree 12 := .close 17 0xb3212130321021bab184a251ba412130321021bab498b198ba85ba849184a251a841
private theorem box12133_15_gram174_checked : box12133_15_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram174_run (by decide +kernel)

def box12133_15_gram172 : Tree 12 := .split 16 0x5183537132404210213051a43240421054b8b5a175a142a1ba8551a4ba84a841 4 8 (61774820460330) box12133_15_gram173 box12133_15_gram174
private theorem box12133_15_gram172_checked : box12133_15_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram170_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram172_run box12133_15_gram172_left_eq box12133_15_gram172_right_eq box12133_15_gram173_checked box12133_15_gram174_checked

def box12133_15_gram170 : Tree 12 := .split 24 0x213032404210213032404210213054b8b08451834031b5803240421043b140315398b198b3849384b043438140818031 1 10 (41115277309591) box12133_15_gram171 box12133_15_gram172
private theorem box12133_15_gram170_checked : box12133_15_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram169_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram170_run box12133_15_gram170_left_eq box12133_15_gram170_right_eq box12133_15_gram171_checked box12133_15_gram172_checked

private def box12133_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram169_right.bind (run row12133Orientation.signs 32 0x40b880b440b3b0626032b231803140312130321021b3814343b132402130421042b3408380314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b498b198b384918440838143438184318031))).map Grid.toRows)
private def box12133_15_gram175_run0 : Option (Grid 12) := box12133_15_gram175_run0Rows.map Grid.ofRows
private theorem box12133_15_gram175_run0_eq : (box12133_15_gram169_right.bind (run row12133Orientation.signs 32 0x40b880b440b3b0626032b231803140312130321021b3814343b132402130421042b3408380314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b498b198b384918440838143438184318031)) = box12133_15_gram175_run0 := by decide +kernel

private def box12133_15_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram175_run0.bind (run row12133Orientation.signs 20 0x40b880b440b3b0626032b231803140312130321021b3814343b132402130421042b3408380314031))).map Grid.toRows)
private def box12133_15_gram175_run32 : Option (Grid 12) := box12133_15_gram175_run32Rows.map Grid.ofRows
private theorem box12133_15_gram175_run32_eq : (box12133_15_gram175_run0.bind (run row12133Orientation.signs 20 0x40b880b440b3b0626032b231803140312130321021b3814343b132402130421042b3408380314031)) = box12133_15_gram175_run32 := by decide +kernel

private theorem box12133_15_gram175_run : box12133_15_gram169_right.bind (run row12133Orientation.signs 52 0x40b880b440b3b0626032b231803140312130321021b3814343b132402130421042b3408380314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b498b198b384918440838143438184318031) = box12133_15_gram175_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0x40b880b440b3b0626032b231803140312130321021b3814343b132402130421042b3408380314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b498b198b384918440838143438184318031 box12133_15_gram175_run0_eq (box12133_15_gram175_run32_eq)

def box12133_15_gram175 : Tree 12 := .close 52 0x40b880b440b3b0626032b231803140312130321021b3814343b132402130421042b3408380314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b498b198b384918440838143438184318031
private theorem box12133_15_gram175_checked : box12133_15_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram169_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram175_run (by decide +kernel)

def box12133_15_gram169 : Tree 12 := .split 14 0x4031814343b1b198b384814343b1b384b184b498b198918481434381 1 8 (177786934857557) box12133_15_gram170 box12133_15_gram175
private theorem box12133_15_gram169_checked : box12133_15_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram167_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram169_run box12133_15_gram169_left_eq box12133_15_gram169_right_eq box12133_15_gram170_checked box12133_15_gram175_checked

def box12133_15_gram167 : Tree 12 := .split 1 0x42a1 4 8 (53189426773585) box12133_15_gram168 box12133_15_gram169
private theorem box12133_15_gram167_checked : box12133_15_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram166_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram167_run box12133_15_gram167_left_eq box12133_15_gram167_right_eq box12133_15_gram168_checked box12133_15_gram169_checked

private theorem box12133_15_gram176_run : box12133_15_gram166_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram166_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram166_right

private def box12133_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram166_right 0 0 4 8 (53189426773585) false).map Grid.toRows)
private def box12133_15_gram176_left : Option (Grid 12) := box12133_15_gram176_leftRows.map Grid.ofRows
private theorem box12133_15_gram176_left_eq : splitChild? row12133Orientation.signs box12133_15_gram166_right 0 0 4 8 (53189426773585) false = box12133_15_gram176_left := by decide +kernel

private def box12133_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram166_right 0 0 4 8 (53189426773585) true).map Grid.toRows)
private def box12133_15_gram176_right : Option (Grid 12) := box12133_15_gram176_rightRows.map Grid.ofRows
private theorem box12133_15_gram176_right_eq : splitChild? row12133Orientation.signs box12133_15_gram166_right 0 0 4 8 (53189426773585) true = box12133_15_gram176_right := by decide +kernel

private def box12133_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram176_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b5a1b2a1ba51a251ba4190318031b58051a950a951b8a09551a49384b4935483814343b19381a041b03190314031b3985398b198509893848143ba819381438190814081a941a84190318031b498b198918481434381))).map Grid.toRows)
private def box12133_15_gram177_run0 : Option (Grid 12) := box12133_15_gram177_run0Rows.map Grid.ofRows
private theorem box12133_15_gram177_run0_eq : (box12133_15_gram176_left.bind (run row12133Orientation.signs 32 0x80b990b8b052b5a1b2a1ba51a251ba4190318031b58051a950a951b8a09551a49384b4935483814343b19381a041b03190314031b3985398b198509893848143ba819381438190814081a941a84190318031b498b198918481434381)) = box12133_15_gram177_run0 := by decide +kernel

private def box12133_15_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram177_run0.bind (run row12133Orientation.signs 14 0x80b990b8b052b5a1b2a1ba51a251ba4190318031b58051a950a951b8))).map Grid.toRows)
private def box12133_15_gram177_run32 : Option (Grid 12) := box12133_15_gram177_run32Rows.map Grid.ofRows
private theorem box12133_15_gram177_run32_eq : (box12133_15_gram177_run0.bind (run row12133Orientation.signs 14 0x80b990b8b052b5a1b2a1ba51a251ba4190318031b58051a950a951b8)) = box12133_15_gram177_run32 := by decide +kernel

private theorem box12133_15_gram177_run : box12133_15_gram176_left.bind (run row12133Orientation.signs 46 0x80b990b8b052b5a1b2a1ba51a251ba4190318031b58051a950a951b8a09551a49384b4935483814343b19381a041b03190314031b3985398b198509893848143ba819381438190814081a941a84190318031b498b198918481434381) = box12133_15_gram177_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x80b990b8b052b5a1b2a1ba51a251ba4190318031b58051a950a951b8a09551a49384b4935483814343b19381a041b03190314031b3985398b198509893848143ba819381438190814081a941a84190318031b498b198918481434381 box12133_15_gram177_run0_eq (box12133_15_gram177_run32_eq)

def box12133_15_gram177 : Tree 12 := .close 46 0x80b990b8b052b5a1b2a1ba51a251ba4190318031b58051a950a951b8a09551a49384b4935483814343b19381a041b03190314031b3985398b198509893848143ba819381438190814081a941a84190318031b498b198918481434381
private theorem box12133_15_gram177_checked : box12133_15_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram176_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram177_run (by decide +kernel)

private def box12133_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram176_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b130ba8440b35183b052b2a1b58153815081a851a251b1985098918551a454b8b581ba8551a454b8b58151a4518354b85398b198b580938490848143b04343b1903180314031b3849384814343b1b198ba84b384b1844381b498918481434381a841))).map Grid.toRows)
private def box12133_15_gram178_run0 : Option (Grid 12) := box12133_15_gram178_run0Rows.map Grid.ofRows
private theorem box12133_15_gram178_run0_eq : (box12133_15_gram176_right.bind (run row12133Orientation.signs 32 0xb052b5a1b2a150a1ba51ba41a041b130ba8440b35183b052b2a1b58153815081a851a251b1985098918551a454b8b581ba8551a454b8b58151a4518354b85398b198b580938490848143b04343b1903180314031b3849384814343b1b198ba84b384b1844381b498918481434381a841)) = box12133_15_gram178_run0 := by decide +kernel

private def box12133_15_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram178_run0.bind (run row12133Orientation.signs 24 0xb052b5a1b2a150a1ba51ba41a041b130ba8440b35183b052b2a1b58153815081a851a251b1985098918551a454b8b581))).map Grid.toRows)
private def box12133_15_gram178_run32 : Option (Grid 12) := box12133_15_gram178_run32Rows.map Grid.ofRows
private theorem box12133_15_gram178_run32_eq : (box12133_15_gram178_run0.bind (run row12133Orientation.signs 24 0xb052b5a1b2a150a1ba51ba41a041b130ba8440b35183b052b2a1b58153815081a851a251b1985098918551a454b8b581)) = box12133_15_gram178_run32 := by decide +kernel

private theorem box12133_15_gram178_run : box12133_15_gram176_right.bind (run row12133Orientation.signs 56 0xb052b5a1b2a150a1ba51ba41a041b130ba8440b35183b052b2a1b58153815081a851a251b1985098918551a454b8b581ba8551a454b8b58151a4518354b85398b198b580938490848143b04343b1903180314031b3849384814343b1b198ba84b384b1844381b498918481434381a841) = box12133_15_gram178_run32 :=
  run_from_eq row12133Orientation.signs 32 24 0xb052b5a1b2a150a1ba51ba41a041b130ba8440b35183b052b2a1b58153815081a851a251b1985098918551a454b8b581ba8551a454b8b58151a4518354b85398b198b580938490848143b04343b1903180314031b3849384814343b1b198ba84b384b1844381b498918481434381a841 box12133_15_gram178_run0_eq (box12133_15_gram178_run32_eq)

def box12133_15_gram178 : Tree 12 := .close 56 0xb052b5a1b2a150a1ba51ba41a041b130ba8440b35183b052b2a1b58153815081a851a251b1985098918551a454b8b581ba8551a454b8b58151a4518354b85398b198b580938490848143b04343b1903180314031b3849384814343b1b198ba84b384b1844381b498918481434381a841
private theorem box12133_15_gram178_checked : box12133_15_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram176_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram178_run (by decide +kernel)

def box12133_15_gram176 : Tree 12 := .split 0 0x0 4 8 (53189426773585) box12133_15_gram177 box12133_15_gram178
private theorem box12133_15_gram176_checked : box12133_15_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram166_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram176_run box12133_15_gram176_left_eq box12133_15_gram176_right_eq box12133_15_gram177_checked box12133_15_gram178_checked

def box12133_15_gram166 : Tree 12 := .split 2 0x81434381 1 10 (52354182665581) box12133_15_gram167 box12133_15_gram176
theorem box12133_15_gram166_checked : box12133_15_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram165_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram166_run box12133_15_gram166_left_eq box12133_15_gram166_right_eq box12133_15_gram167_checked box12133_15_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

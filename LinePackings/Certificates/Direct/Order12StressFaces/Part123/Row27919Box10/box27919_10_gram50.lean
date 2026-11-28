module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box10.Bounds

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram49_left.bind (run row27919Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box27919_10_gram50_run0 : Option (Grid 12) := box27919_10_gram50_run0Rows.map Grid.ofRows
private theorem box27919_10_gram50_run0_eq : (box27919_10_gram49_left.bind (run row27919Orientation.signs 2 0x54718271)) = box27919_10_gram50_run0 := by decide +kernel

private theorem box27919_10_gram50_run : box27919_10_gram49_left.bind (run row27919Orientation.signs 2 0x54718271) = box27919_10_gram50_run0 :=
  box27919_10_gram50_run0_eq

private def box27919_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram50_run0 0 0 3 7 (58801836223723) false).map Grid.toRows)
private def box27919_10_gram50_left : Option (Grid 12) := box27919_10_gram50_leftRows.map Grid.ofRows
private theorem box27919_10_gram50_left_eq : splitChild? row27919Orientation.signs box27919_10_gram50_run0 0 0 3 7 (58801836223723) false = box27919_10_gram50_left := by decide +kernel

private def box27919_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram50_run0 0 0 3 7 (58801836223723) true).map Grid.toRows)
private def box27919_10_gram50_right : Option (Grid 12) := box27919_10_gram50_rightRows.map Grid.ofRows
private theorem box27919_10_gram50_right_eq : splitChild? row27919Orientation.signs box27919_10_gram50_run0 0 0 3 7 (58801836223723) true = box27919_10_gram50_right := by decide +kernel

private def box27919_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram50_left.bind (run row27919Orientation.signs 3 0x854143758173))).map Grid.toRows)
private def box27919_10_gram51_run0 : Option (Grid 12) := box27919_10_gram51_run0Rows.map Grid.ofRows
private theorem box27919_10_gram51_run0_eq : (box27919_10_gram50_left.bind (run row27919Orientation.signs 3 0x854143758173)) = box27919_10_gram51_run0 := by decide +kernel

private theorem box27919_10_gram51_run : box27919_10_gram50_left.bind (run row27919Orientation.signs 3 0x854143758173) = box27919_10_gram51_run0 :=
  box27919_10_gram51_run0_eq

private def box27919_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram51_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27919_10_gram51_left : Option (Grid 12) := box27919_10_gram51_leftRows.map Grid.ofRows
private theorem box27919_10_gram51_left_eq : splitChild? row27919Orientation.signs box27919_10_gram51_run0 0 0 1 7 (-103645249932293) false = box27919_10_gram51_left := by decide +kernel

private def box27919_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram51_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27919_10_gram51_right : Option (Grid 12) := box27919_10_gram51_rightRows.map Grid.ofRows
private theorem box27919_10_gram51_right_eq : splitChild? row27919Orientation.signs box27919_10_gram51_run0 0 0 1 7 (-103645249932293) true = box27919_10_gram51_right := by decide +kernel

private def box27919_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram51_left.bind (run row27919Orientation.signs 32 0xa2744251a04121305287a574a1748273a7913210a174a79121303210a1749853a7912130a394a194857391739753945353414031327054714371827132717031))).map Grid.toRows)
private def box27919_10_gram52_run0 : Option (Grid 12) := box27919_10_gram52_run0Rows.map Grid.ofRows
private theorem box27919_10_gram52_run0_eq : (box27919_10_gram51_left.bind (run row27919Orientation.signs 32 0xa2744251a04121305287a574a1748273a7913210a174a79121303210a1749853a7912130a394a194857391739753945353414031327054714371827132717031)) = box27919_10_gram52_run0 := by decide +kernel

private theorem box27919_10_gram52_run : box27919_10_gram51_left.bind (run row27919Orientation.signs 32 0xa2744251a04121305287a574a1748273a7913210a174a79121303210a1749853a7912130a394a194857391739753945353414031327054714371827132717031) = box27919_10_gram52_run0 :=
  box27919_10_gram52_run0_eq

private def box27919_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram52_run0 0 0 3 7 (53069149997144) false).map Grid.toRows)
private def box27919_10_gram52_left : Option (Grid 12) := box27919_10_gram52_leftRows.map Grid.ofRows
private theorem box27919_10_gram52_left_eq : splitChild? row27919Orientation.signs box27919_10_gram52_run0 0 0 3 7 (53069149997144) false = box27919_10_gram52_left := by decide +kernel

private def box27919_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram52_run0 0 0 3 7 (53069149997144) true).map Grid.toRows)
private def box27919_10_gram52_right : Option (Grid 12) := box27919_10_gram52_rightRows.map Grid.ofRows
private theorem box27919_10_gram52_right_eq : splitChild? row27919Orientation.signs box27919_10_gram52_run0 0 0 3 7 (53069149997144) true = box27919_10_gram52_right := by decide +kernel

private def box27919_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram52_left.bind (run row27919Orientation.signs 32 0x50a4a574a074a754a793a593a062a3526081a59061a8a253a06261526052a891a82121305287a3956184a574a17490839873857382735073a8539753a253a543a791534140313270a8405287a395a394a094857391738173807397539453a54343717031))).map Grid.toRows)
private def box27919_10_gram53_run0 : Option (Grid 12) := box27919_10_gram53_run0Rows.map Grid.ofRows
private theorem box27919_10_gram53_run0_eq : (box27919_10_gram52_left.bind (run row27919Orientation.signs 32 0x50a4a574a074a754a793a593a062a3526081a59061a8a253a06261526052a891a82121305287a3956184a574a17490839873857382735073a8539753a253a543a791534140313270a8405287a395a394a094857391738173807397539453a54343717031)) = box27919_10_gram53_run0 := by decide +kernel

private def box27919_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram53_run0.bind (run row27919Orientation.signs 18 0x50a4a574a074a754a793a593a062a3526081a59061a8a253a06261526052a891a8212130))).map Grid.toRows)
private def box27919_10_gram53_run32 : Option (Grid 12) := box27919_10_gram53_run32Rows.map Grid.ofRows
private theorem box27919_10_gram53_run32_eq : (box27919_10_gram53_run0.bind (run row27919Orientation.signs 18 0x50a4a574a074a754a793a593a062a3526081a59061a8a253a06261526052a891a8212130)) = box27919_10_gram53_run32 := by decide +kernel

private theorem box27919_10_gram53_run : box27919_10_gram52_left.bind (run row27919Orientation.signs 50 0x50a4a574a074a754a793a593a062a3526081a59061a8a253a06261526052a891a82121305287a3956184a574a17490839873857382735073a8539753a253a543a791534140313270a8405287a395a394a094857391738173807397539453a54343717031) = box27919_10_gram53_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x50a4a574a074a754a793a593a062a3526081a59061a8a253a06261526052a891a82121305287a3956184a574a17490839873857382735073a8539753a253a543a791534140313270a8405287a395a394a094857391738173807397539453a54343717031 box27919_10_gram53_run0_eq (box27919_10_gram53_run32_eq)

def box27919_10_gram53 : Tree 12 := .close 50 0x50a4a574a074a754a793a593a062a3526081a59061a8a253a06261526052a891a82121305287a3956184a574a17490839873857382735073a8539753a253a543a791534140313270a8405287a395a394a094857391738173807397539453a54343717031
private theorem box27919_10_gram53_checked : box27919_10_gram53.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram53_run (by decide +kernel)

private def box27919_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram52_right.bind (run row27919Orientation.signs 32 0x312032a5a395a574a793a593a352a590a7403210a095a543a06260524031502121305287a395a295a3948573827390735073975394539253a543437132717031))).map Grid.toRows)
private def box27919_10_gram54_run0 : Option (Grid 12) := box27919_10_gram54_run0Rows.map Grid.ofRows
private theorem box27919_10_gram54_run0_eq : (box27919_10_gram52_right.bind (run row27919Orientation.signs 32 0x312032a5a395a574a793a593a352a590a7403210a095a543a06260524031502121305287a395a295a3948573827390735073975394539253a543437132717031)) = box27919_10_gram54_run0 := by decide +kernel

private theorem box27919_10_gram54_run : box27919_10_gram52_right.bind (run row27919Orientation.signs 32 0x312032a5a395a574a793a593a352a590a7403210a095a543a06260524031502121305287a395a295a3948573827390735073975394539253a543437132717031) = box27919_10_gram54_run0 :=
  box27919_10_gram54_run0_eq

def box27919_10_gram54 : Tree 12 := .close 32 0x312032a5a395a574a793a593a352a590a7403210a095a543a06260524031502121305287a395a295a3948573827390735073975394539253a543437132717031
private theorem box27919_10_gram54_checked : box27919_10_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram52_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram54_run (by decide +kernel)

def box27919_10_gram52 : Tree 12 := .split 32 0xa2744251a04121305287a574a1748273a7913210a174a79121303210a1749853a7912130a394a194857391739753945353414031327054714371827132717031 3 7 (53069149997144) box27919_10_gram53 box27919_10_gram54
private theorem box27919_10_gram52_checked : box27919_10_gram52.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram52_run box27919_10_gram52_left_eq box27919_10_gram52_right_eq box27919_10_gram53_checked box27919_10_gram54_checked

private def box27919_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram51_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a174a754a793a5935273a753a543a35232a5a593a253a543a352a395a593a352a574a791a174a791a174a791a174a7915287a19485738273917321739753945353413270547143717031))).map Grid.toRows)
private def box27919_10_gram55_run0 : Option (Grid 12) := box27919_10_gram55_run0Rows.map Grid.ofRows
private theorem box27919_10_gram55_run0_eq : (box27919_10_gram51_right.bind (run row27919Orientation.signs 32 0x321032a521a5a395a174a754a793a5935273a753a543a35232a5a593a253a543a352a395a593a352a574a791a174a791a174a791a174a7915287a19485738273917321739753945353413270547143717031)) = box27919_10_gram55_run0 := by decide +kernel

private def box27919_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram55_run0.bind (run row27919Orientation.signs 9 0x321032a521a5a395a174a754a793a5935273))).map Grid.toRows)
private def box27919_10_gram55_run32 : Option (Grid 12) := box27919_10_gram55_run32Rows.map Grid.ofRows
private theorem box27919_10_gram55_run32_eq : (box27919_10_gram55_run0.bind (run row27919Orientation.signs 9 0x321032a521a5a395a174a754a793a5935273)) = box27919_10_gram55_run32 := by decide +kernel

private theorem box27919_10_gram55_run : box27919_10_gram51_right.bind (run row27919Orientation.signs 41 0x321032a521a5a395a174a754a793a5935273a753a543a35232a5a593a253a543a352a395a593a352a574a791a174a791a174a791a174a7915287a19485738273917321739753945353413270547143717031) = box27919_10_gram55_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x321032a521a5a395a174a754a793a5935273a753a543a35232a5a593a253a543a352a395a593a352a574a791a174a791a174a791a174a7915287a19485738273917321739753945353413270547143717031 box27919_10_gram55_run0_eq (box27919_10_gram55_run32_eq)

def box27919_10_gram55 : Tree 12 := .close 41 0x321032a521a5a395a174a754a793a5935273a753a543a35232a5a593a253a543a352a395a593a352a574a791a174a791a174a791a174a7915287a19485738273917321739753945353413270547143717031
private theorem box27919_10_gram55_checked : box27919_10_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram55_run (by decide +kernel)

def box27919_10_gram51 : Tree 12 := .split 3 0x854143758173 1 7 (-103645249932293) box27919_10_gram52 box27919_10_gram55
private theorem box27919_10_gram51_checked : box27919_10_gram51.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram51_run box27919_10_gram51_left_eq box27919_10_gram51_right_eq box27919_10_gram52_checked box27919_10_gram55_checked

private def box27919_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram50_right.bind (run row27919Orientation.signs 3 0x854143755371))).map Grid.toRows)
private def box27919_10_gram56_run0 : Option (Grid 12) := box27919_10_gram56_run0Rows.map Grid.ofRows
private theorem box27919_10_gram56_run0_eq : (box27919_10_gram50_right.bind (run row27919Orientation.signs 3 0x854143755371)) = box27919_10_gram56_run0 := by decide +kernel

private theorem box27919_10_gram56_run : box27919_10_gram50_right.bind (run row27919Orientation.signs 3 0x854143755371) = box27919_10_gram56_run0 :=
  box27919_10_gram56_run0_eq

private def box27919_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram56_run0 0 0 1 7 (-103645249932293) false).map Grid.toRows)
private def box27919_10_gram56_left : Option (Grid 12) := box27919_10_gram56_leftRows.map Grid.ofRows
private theorem box27919_10_gram56_left_eq : splitChild? row27919Orientation.signs box27919_10_gram56_run0 0 0 1 7 (-103645249932293) false = box27919_10_gram56_left := by decide +kernel

private def box27919_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram56_run0 0 0 1 7 (-103645249932293) true).map Grid.toRows)
private def box27919_10_gram56_right : Option (Grid 12) := box27919_10_gram56_rightRows.map Grid.ofRows
private theorem box27919_10_gram56_right_eq : splitChild? row27919Orientation.signs box27919_10_gram56_run0 0 0 1 7 (-103645249932293) true = box27919_10_gram56_right := by decide +kernel

private def box27919_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram56_left.bind (run row27919Orientation.signs 32 0x63b96320321065b2b28121303210968350212130632032105287987382739853b35263526052213032105287b37585738273507397538541534121303210b17581732173b78154714371827132717031))).map Grid.toRows)
private def box27919_10_gram57_run0 : Option (Grid 12) := box27919_10_gram57_run0Rows.map Grid.ofRows
private theorem box27919_10_gram57_run0_eq : (box27919_10_gram56_left.bind (run row27919Orientation.signs 32 0x63b96320321065b2b28121303210968350212130632032105287987382739853b35263526052213032105287b37585738273507397538541534121303210b17581732173b78154714371827132717031)) = box27919_10_gram57_run0 := by decide +kernel

private def box27919_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram57_run0.bind (run row27919Orientation.signs 8 0x63b96320321065b2b281213032109683))).map Grid.toRows)
private def box27919_10_gram57_run32 : Option (Grid 12) := box27919_10_gram57_run32Rows.map Grid.ofRows
private theorem box27919_10_gram57_run32_eq : (box27919_10_gram57_run0.bind (run row27919Orientation.signs 8 0x63b96320321065b2b281213032109683)) = box27919_10_gram57_run32 := by decide +kernel

private theorem box27919_10_gram57_run : box27919_10_gram56_left.bind (run row27919Orientation.signs 40 0x63b96320321065b2b28121303210968350212130632032105287987382739853b35263526052213032105287b37585738273507397538541534121303210b17581732173b78154714371827132717031) = box27919_10_gram57_run32 :=
  run_from_eq row27919Orientation.signs 32 8 0x63b96320321065b2b28121303210968350212130632032105287987382739853b35263526052213032105287b37585738273507397538541534121303210b17581732173b78154714371827132717031 box27919_10_gram57_run0_eq (box27919_10_gram57_run32_eq)

private def box27919_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram57_run32 0 0 3 7 (64534522450302) false).map Grid.toRows)
private def box27919_10_gram57_left : Option (Grid 12) := box27919_10_gram57_leftRows.map Grid.ofRows
private theorem box27919_10_gram57_left_eq : splitChild? row27919Orientation.signs box27919_10_gram57_run32 0 0 3 7 (64534522450302) false = box27919_10_gram57_left := by decide +kernel

private def box27919_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram57_run32 0 0 3 7 (64534522450302) true).map Grid.toRows)
private def box27919_10_gram57_right : Option (Grid 12) := box27919_10_gram57_rightRows.map Grid.ofRows
private theorem box27919_10_gram57_right_eq : splitChild? row27919Orientation.signs box27919_10_gram57_run32 0 0 3 7 (64534522450302) true = box27919_10_gram57_right := by decide +kernel

private def box27919_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram57_left.bind (run row27919Orientation.signs 32 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785b375a394a1949873857391739073507397539653945365b261526052b481b281b08184715341403163b9b3875287b785b3758573817380735073965343717031))).map Grid.toRows)
private def box27919_10_gram58_run0 : Option (Grid 12) := box27919_10_gram58_run0Rows.map Grid.ofRows
private theorem box27919_10_gram58_run0_eq : (box27919_10_gram57_left.bind (run row27919Orientation.signs 32 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785b375a394a1949873857391739073507397539653945365b261526052b481b281b08184715341403163b9b3875287b785b3758573817380735073965343717031)) = box27919_10_gram58_run0 := by decide +kernel

private def box27919_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram58_run0.bind (run row27919Orientation.signs 32 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785))).map Grid.toRows)
private def box27919_10_gram58_run32 : Option (Grid 12) := box27919_10_gram58_run32Rows.map Grid.ofRows
private theorem box27919_10_gram58_run32_eq : (box27919_10_gram58_run0.bind (run row27919Orientation.signs 32 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785)) = box27919_10_gram58_run32 := by decide +kernel

private def box27919_10_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram58_run32.bind (run row27919Orientation.signs 28 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6))).map Grid.toRows)
private def box27919_10_gram58_run64 : Option (Grid 12) := box27919_10_gram58_run64Rows.map Grid.ofRows
private theorem box27919_10_gram58_run64_eq : (box27919_10_gram58_run32.bind (run row27919Orientation.signs 28 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6)) = box27919_10_gram58_run64 := by decide +kernel

private theorem box27919_10_gram58_run : box27919_10_gram57_left.bind (run row27919Orientation.signs 92 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785b375a394a1949873857391739073507397539653945365b261526052b481b281b08184715341403163b9b3875287b785b3758573817380735073965343717031) = box27919_10_gram58_run64 :=
  run_from_eq row27919Orientation.signs 32 60 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785b375a394a1949873857391739073507397539653945365b261526052b481b281b08184715341403163b9b3875287b785b3758573817380735073965343717031 box27919_10_gram58_run0_eq (run_from_eq row27919Orientation.signs 32 28 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785 box27919_10_gram58_run32_eq (box27919_10_gram58_run64_eq))

def box27919_10_gram58 : Tree 12 := .close 92 0xa953a54395b2a352a590b2a692a5a395a574a253a543a062a352ba81a790a840a8b9a395a295a574a1746073a062a742a790ba4063b992a6a29596736073a062a0527632632063b992a6a295b08496736073a5437632632063b9b475b375a5749673607392537632a79176814251632063b9b3875287b785b375a394a1949873857391739073507397539653945365b261526052b481b281b08184715341403163b9b3875287b785b3758573817380735073965343717031
private theorem box27919_10_gram58_checked : box27919_10_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram58_run (by decide +kernel)

private def box27919_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram57_right.bind (run row27919Orientation.signs 32 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273965365b2b152b781b28121306320321063b9b15260527642b281847142514031b3212130b3875287b78597838573827381735073975396539453437132717031))).map Grid.toRows)
private def box27919_10_gram59_run0 : Option (Grid 12) := box27919_10_gram59_run0Rows.map Grid.ofRows
private theorem box27919_10_gram59_run0_eq : (box27919_10_gram57_right.bind (run row27919Orientation.signs 32 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273965365b2b152b781b28121306320321063b9b15260527642b281847142514031b3212130b3875287b78597838573827381735073975396539453437132717031)) = box27919_10_gram59_run0 := by decide +kernel

private def box27919_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram59_run0.bind (run row27919Orientation.signs 32 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273))).map Grid.toRows)
private def box27919_10_gram59_run32 : Option (Grid 12) := box27919_10_gram59_run32Rows.map Grid.ofRows
private theorem box27919_10_gram59_run32_eq : (box27919_10_gram59_run0.bind (run row27919Orientation.signs 32 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273)) = box27919_10_gram59_run32 := by decide +kernel

private def box27919_10_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram59_run32.bind (run row27919Orientation.signs 29 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273))).map Grid.toRows)
private def box27919_10_gram59_run64 : Option (Grid 12) := box27919_10_gram59_run64Rows.map Grid.ofRows
private theorem box27919_10_gram59_run64_eq : (box27919_10_gram59_run32.bind (run row27919Orientation.signs 29 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273)) = box27919_10_gram59_run64 := by decide +kernel

private theorem box27919_10_gram59_run : box27919_10_gram57_right.bind (run row27919Orientation.signs 93 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273965365b2b152b781b28121306320321063b9b15260527642b281847142514031b3212130b3875287b78597838573827381735073975396539453437132717031) = box27919_10_gram59_run64 :=
  run_from_eq row27919Orientation.signs 32 61 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273965365b2b152b781b28121306320321063b9b15260527642b281847142514031b3212130b3875287b78597838573827381735073975396539453437132717031 box27919_10_gram59_run0_eq (run_from_eq row27919Orientation.signs 32 29 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273 box27919_10_gram59_run32_eq (box27919_10_gram59_run64_eq))

private def box27919_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram59_run64 0 0 1 7 (-109305216437153) false).map Grid.toRows)
private def box27919_10_gram59_left : Option (Grid 12) := box27919_10_gram59_leftRows.map Grid.ofRows
private theorem box27919_10_gram59_left_eq : splitChild? row27919Orientation.signs box27919_10_gram59_run64 0 0 1 7 (-109305216437153) false = box27919_10_gram59_left := by decide +kernel

private def box27919_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram59_run64 0 0 1 7 (-109305216437153) true).map Grid.toRows)
private def box27919_10_gram59_right : Option (Grid 12) := box27919_10_gram59_rightRows.map Grid.ofRows
private theorem box27919_10_gram59_right_eq : splitChild? row27919Orientation.signs box27919_10_gram59_run64 0 0 1 7 (-109305216437153) true = box27919_10_gram59_right := by decide +kernel

private def box27919_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram59_left.bind (run row27919Orientation.signs 32 0x96a49673975376539453645395b265b297327632b281532121306320321063b964a9b387528792b6b785b375b17596a48273817321739453645365b2b152b781b281857154714371827132719620))).map Grid.toRows)
private def box27919_10_gram60_run0 : Option (Grid 12) := box27919_10_gram60_run0Rows.map Grid.ofRows
private theorem box27919_10_gram60_run0_eq : (box27919_10_gram59_left.bind (run row27919Orientation.signs 32 0x96a49673975376539453645395b265b297327632b281532121306320321063b964a9b387528792b6b785b375b17596a48273817321739453645365b2b152b781b281857154714371827132719620)) = box27919_10_gram60_run0 := by decide +kernel

private def box27919_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram60_run0.bind (run row27919Orientation.signs 7 0x96a49673975376539453645395b2))).map Grid.toRows)
private def box27919_10_gram60_run32 : Option (Grid 12) := box27919_10_gram60_run32Rows.map Grid.ofRows
private theorem box27919_10_gram60_run32_eq : (box27919_10_gram60_run0.bind (run row27919Orientation.signs 7 0x96a49673975376539453645395b2)) = box27919_10_gram60_run32 := by decide +kernel

private theorem box27919_10_gram60_run : box27919_10_gram59_left.bind (run row27919Orientation.signs 39 0x96a49673975376539453645395b265b297327632b281532121306320321063b964a9b387528792b6b785b375b17596a48273817321739453645365b2b152b781b281857154714371827132719620) = box27919_10_gram60_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x96a49673975376539453645395b265b297327632b281532121306320321063b964a9b387528792b6b785b375b17596a48273817321739453645365b2b152b781b281857154714371827132719620 box27919_10_gram60_run0_eq (box27919_10_gram60_run32_eq)

def box27919_10_gram60 : Tree 12 := .close 39 0x96a49673975376539453645395b265b297327632b281532121306320321063b964a9b387528792b6b785b375b17596a48273817321739453645365b2b152b781b281857154714371827132719620
private theorem box27919_10_gram60_checked : box27919_10_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram60_run (by decide +kernel)

private def box27919_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram59_right.bind (run row27919Orientation.signs 18 0x94a0a094907397539453a062a2915341a0414031a1949173945392535471537143717031))).map Grid.toRows)
private def box27919_10_gram61_run0 : Option (Grid 12) := box27919_10_gram61_run0Rows.map Grid.ofRows
private theorem box27919_10_gram61_run0_eq : (box27919_10_gram59_right.bind (run row27919Orientation.signs 18 0x94a0a094907397539453a062a2915341a0414031a1949173945392535471537143717031)) = box27919_10_gram61_run0 := by decide +kernel

private theorem box27919_10_gram61_run : box27919_10_gram59_right.bind (run row27919Orientation.signs 18 0x94a0a094907397539453a062a2915341a0414031a1949173945392535471537143717031) = box27919_10_gram61_run0 :=
  box27919_10_gram61_run0_eq

def box27919_10_gram61 : Tree 12 := .close 18 0x94a0a094907397539453a062a2915341a0414031a1949173945392535471537143717031
private theorem box27919_10_gram61_checked : box27919_10_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram61_run (by decide +kernel)

def box27919_10_gram59 : Tree 12 := .split 93 0x63b964a9b38792b6b175b781b281b321962092b6b175608482739253b152b781b281321064a9b175b152b781b281213096206320321060848273807364a9b152b28121309620321092b6b1759673827390736073925370537632b781b281502121306320321063b9b387b152b781b281b32121303210b1758273965365b2b152b781b28121306320321063b9b15260527642b281847142514031b3212130b3875287b78597838573827381735073975396539453437132717031 1 7 (-109305216437153) box27919_10_gram60 box27919_10_gram61
private theorem box27919_10_gram59_checked : box27919_10_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram59_run box27919_10_gram59_left_eq box27919_10_gram59_right_eq box27919_10_gram60_checked box27919_10_gram61_checked

def box27919_10_gram57 : Tree 12 := .split 40 0x63b96320321065b2b28121303210968350212130632032105287987382739853b35263526052213032105287b37585738273507397538541534121303210b17581732173b78154714371827132717031 3 7 (64534522450302) box27919_10_gram58 box27919_10_gram59
private theorem box27919_10_gram57_checked : box27919_10_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram57_run box27919_10_gram57_left_eq box27919_10_gram57_right_eq box27919_10_gram58_checked box27919_10_gram59_checked

private def box27919_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram56_right.bind (run row27919Orientation.signs 8 0x53419870907380739753547143717031))).map Grid.toRows)
private def box27919_10_gram62_run0 : Option (Grid 12) := box27919_10_gram62_run0Rows.map Grid.ofRows
private theorem box27919_10_gram62_run0_eq : (box27919_10_gram56_right.bind (run row27919Orientation.signs 8 0x53419870907380739753547143717031)) = box27919_10_gram62_run0 := by decide +kernel

private theorem box27919_10_gram62_run : box27919_10_gram56_right.bind (run row27919Orientation.signs 8 0x53419870907380739753547143717031) = box27919_10_gram62_run0 :=
  box27919_10_gram62_run0_eq

private def box27919_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram62_run0 0 0 3 7 (64534522450302) false).map Grid.toRows)
private def box27919_10_gram62_left : Option (Grid 12) := box27919_10_gram62_leftRows.map Grid.ofRows
private theorem box27919_10_gram62_left_eq : splitChild? row27919Orientation.signs box27919_10_gram62_run0 0 0 3 7 (64534522450302) false = box27919_10_gram62_left := by decide +kernel

private def box27919_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram62_run0 0 0 3 7 (64534522450302) true).map Grid.toRows)
private def box27919_10_gram62_right : Option (Grid 12) := box27919_10_gram62_rightRows.map Grid.ofRows
private theorem box27919_10_gram62_right_eq : splitChild? row27919Orientation.signs box27919_10_gram62_run0 0 0 3 7 (64534522450302) true = box27919_10_gram62_right := by decide +kernel

private def box27919_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram62_left.bind (run row27919Orientation.signs 32 0xa592a5323271213092a532a5a395a593a253a543a352a395a574a593a352a791a391a574a174a791a1749253a7915287a1748573827391739753a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_10_gram63_run0 : Option (Grid 12) := box27919_10_gram63_run0Rows.map Grid.ofRows
private theorem box27919_10_gram63_run0_eq : (box27919_10_gram62_left.bind (run row27919Orientation.signs 32 0xa592a5323271213092a532a5a395a593a253a543a352a395a574a593a352a791a391a574a174a791a1749253a7915287a1748573827391739753a79153413270a19491739753945343717031)) = box27919_10_gram63_run0 := by decide +kernel

private def box27919_10_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram63_run0.bind (run row27919Orientation.signs 6 0xa592a5323271213092a532a5))).map Grid.toRows)
private def box27919_10_gram63_run32 : Option (Grid 12) := box27919_10_gram63_run32Rows.map Grid.ofRows
private theorem box27919_10_gram63_run32_eq : (box27919_10_gram63_run0.bind (run row27919Orientation.signs 6 0xa592a5323271213092a532a5)) = box27919_10_gram63_run32 := by decide +kernel

private theorem box27919_10_gram63_run : box27919_10_gram62_left.bind (run row27919Orientation.signs 38 0xa592a5323271213092a532a5a395a593a253a543a352a395a574a593a352a791a391a574a174a791a1749253a7915287a1748573827391739753a79153413270a19491739753945343717031) = box27919_10_gram63_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0xa592a5323271213092a532a5a395a593a253a543a352a395a574a593a352a791a391a574a174a791a1749253a7915287a1748573827391739753a79153413270a19491739753945343717031 box27919_10_gram63_run0_eq (box27919_10_gram63_run32_eq)

def box27919_10_gram63 : Tree 12 := .close 38 0xa592a5323271213092a532a5a395a593a253a543a352a395a574a593a352a791a391a574a174a791a1749253a7915287a1748573827391739753a79153413270a19491739753945343717031
private theorem box27919_10_gram63_checked : box27919_10_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram63_run (by decide +kernel)

private def box27919_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram62_right.bind (run row27919Orientation.signs 5 0x52878573827332707031))).map Grid.toRows)
private def box27919_10_gram64_run0 : Option (Grid 12) := box27919_10_gram64_run0Rows.map Grid.ofRows
private theorem box27919_10_gram64_run0_eq : (box27919_10_gram62_right.bind (run row27919Orientation.signs 5 0x52878573827332707031)) = box27919_10_gram64_run0 := by decide +kernel

private theorem box27919_10_gram64_run : box27919_10_gram62_right.bind (run row27919Orientation.signs 5 0x52878573827332707031) = box27919_10_gram64_run0 :=
  box27919_10_gram64_run0_eq

private def box27919_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram64_run0 0 0 1 7 (-97985283427433) false).map Grid.toRows)
private def box27919_10_gram64_left : Option (Grid 12) := box27919_10_gram64_leftRows.map Grid.ofRows
private theorem box27919_10_gram64_left_eq : splitChild? row27919Orientation.signs box27919_10_gram64_run0 0 0 1 7 (-97985283427433) false = box27919_10_gram64_left := by decide +kernel

private def box27919_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram64_run0 0 0 1 7 (-97985283427433) true).map Grid.toRows)
private def box27919_10_gram64_right : Option (Grid 12) := box27919_10_gram64_rightRows.map Grid.ofRows
private theorem box27919_10_gram64_right_eq : splitChild? row27919Orientation.signs box27919_10_gram64_run0 0 0 1 7 (-97985283427433) true = box27919_10_gram64_right := by decide +kernel

private def box27919_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram64_left.bind (run row27919Orientation.signs 32 0x32a5a395a593a543a352a5905287a395a0958573a543a0626052a291a281a841a5415341a0414031502132702130a8b9a394a194987382739173817390735073975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_10_gram65_run0 : Option (Grid 12) := box27919_10_gram65_run0Rows.map Grid.ofRows
private theorem box27919_10_gram65_run0_eq : (box27919_10_gram64_left.bind (run row27919Orientation.signs 32 0x32a5a395a593a543a352a5905287a395a0958573a543a0626052a291a281a841a5415341a0414031502132702130a8b9a394a194987382739173817390735073975394539253547153714371827132717031)) = box27919_10_gram65_run0 := by decide +kernel

private def box27919_10_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram65_run0.bind (run row27919Orientation.signs 9 0x32a5a395a593a543a352a5905287a395a095))).map Grid.toRows)
private def box27919_10_gram65_run32 : Option (Grid 12) := box27919_10_gram65_run32Rows.map Grid.ofRows
private theorem box27919_10_gram65_run32_eq : (box27919_10_gram65_run0.bind (run row27919Orientation.signs 9 0x32a5a395a593a543a352a5905287a395a095)) = box27919_10_gram65_run32 := by decide +kernel

private theorem box27919_10_gram65_run : box27919_10_gram64_left.bind (run row27919Orientation.signs 41 0x32a5a395a593a543a352a5905287a395a0958573a543a0626052a291a281a841a5415341a0414031502132702130a8b9a394a194987382739173817390735073975394539253547153714371827132717031) = box27919_10_gram65_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x32a5a395a593a543a352a5905287a395a0958573a543a0626052a291a281a841a5415341a0414031502132702130a8b9a394a194987382739173817390735073975394539253547153714371827132717031 box27919_10_gram65_run0_eq (box27919_10_gram65_run32_eq)

def box27919_10_gram65 : Tree 12 := .close 41 0x32a5a395a593a543a352a5905287a395a0958573a543a0626052a291a281a841a5415341a0414031502132702130a8b9a394a194987382739173817390735073975394539253547153714371827132717031
private theorem box27919_10_gram65_checked : box27919_10_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram64_left = true :=
  Tree.checkToFrom_close_eq box27919_10_gram65_run (by decide +kernel)

private def box27919_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram64_right.bind (run row27919Orientation.signs 22 0x32a5a395a593a543a3525287a395a5748573a543a7913270a394a194a5749173975394535471537143717031))).map Grid.toRows)
private def box27919_10_gram66_run0 : Option (Grid 12) := box27919_10_gram66_run0Rows.map Grid.ofRows
private theorem box27919_10_gram66_run0_eq : (box27919_10_gram64_right.bind (run row27919Orientation.signs 22 0x32a5a395a593a543a3525287a395a5748573a543a7913270a394a194a5749173975394535471537143717031)) = box27919_10_gram66_run0 := by decide +kernel

private theorem box27919_10_gram66_run : box27919_10_gram64_right.bind (run row27919Orientation.signs 22 0x32a5a395a593a543a3525287a395a5748573a543a7913270a394a194a5749173975394535471537143717031) = box27919_10_gram66_run0 :=
  box27919_10_gram66_run0_eq

def box27919_10_gram66 : Tree 12 := .close 22 0x32a5a395a593a543a3525287a395a5748573a543a7913270a394a194a5749173975394535471537143717031
private theorem box27919_10_gram66_checked : box27919_10_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box27919_10_gram66_run (by decide +kernel)

def box27919_10_gram64 : Tree 12 := .split 5 0x52878573827332707031 1 7 (-97985283427433) box27919_10_gram65 box27919_10_gram66
private theorem box27919_10_gram64_checked : box27919_10_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram62_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram64_run box27919_10_gram64_left_eq box27919_10_gram64_right_eq box27919_10_gram65_checked box27919_10_gram66_checked

def box27919_10_gram62 : Tree 12 := .split 8 0x53419870907380739753547143717031 3 7 (64534522450302) box27919_10_gram63 box27919_10_gram64
private theorem box27919_10_gram62_checked : box27919_10_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram62_run box27919_10_gram62_left_eq box27919_10_gram62_right_eq box27919_10_gram63_checked box27919_10_gram64_checked

def box27919_10_gram56 : Tree 12 := .split 3 0x854143755371 1 7 (-103645249932293) box27919_10_gram57 box27919_10_gram62
private theorem box27919_10_gram56_checked : box27919_10_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box27919_10_gram56_run box27919_10_gram56_left_eq box27919_10_gram56_right_eq box27919_10_gram57_checked box27919_10_gram62_checked

def box27919_10_gram50 : Tree 12 := .split 2 0x54718271 3 7 (58801836223723) box27919_10_gram51 box27919_10_gram56
theorem box27919_10_gram50_checked : box27919_10_gram50.checkToFrom row27919Orientation.signs (fun _ => false) box27919_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box27919_10_gram50_run box27919_10_gram50_left_eq box27919_10_gram50_right_eq box27919_10_gram51_checked box27919_10_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

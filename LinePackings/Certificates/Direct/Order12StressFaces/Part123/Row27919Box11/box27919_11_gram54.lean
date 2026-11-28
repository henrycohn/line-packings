module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box11.Bounds

/-! # Gram checks for row 27919 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram53_left.bind (run row27919Orientation.signs 4 0x4375547153718271))).map Grid.toRows)
private def box27919_11_gram54_run0 : Option (Grid 12) := box27919_11_gram54_run0Rows.map Grid.ofRows
private theorem box27919_11_gram54_run0_eq : (box27919_11_gram53_left.bind (run row27919Orientation.signs 4 0x4375547153718271)) = box27919_11_gram54_run0 := by decide +kernel

private theorem box27919_11_gram54_run : box27919_11_gram53_left.bind (run row27919Orientation.signs 4 0x4375547153718271) = box27919_11_gram54_run0 :=
  box27919_11_gram54_run0_eq

private def box27919_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram54_run0 0 0 3 7 (59701188464666) false).map Grid.toRows)
private def box27919_11_gram54_left : Option (Grid 12) := box27919_11_gram54_leftRows.map Grid.ofRows
private theorem box27919_11_gram54_left_eq : splitChild? row27919Orientation.signs box27919_11_gram54_run0 0 0 3 7 (59701188464666) false = box27919_11_gram54_left := by decide +kernel

private def box27919_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram54_run0 0 0 3 7 (59701188464666) true).map Grid.toRows)
private def box27919_11_gram54_right : Option (Grid 12) := box27919_11_gram54_rightRows.map Grid.ofRows
private theorem box27919_11_gram54_right_eq : splitChild? row27919Orientation.signs box27919_11_gram54_run0 0 0 3 7 (59701188464666) true = box27919_11_gram54_right := by decide +kernel

private def box27919_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram54_left.bind (run row27919Orientation.signs 3 0x615285418173))).map Grid.toRows)
private def box27919_11_gram55_run0 : Option (Grid 12) := box27919_11_gram55_run0Rows.map Grid.ofRows
private theorem box27919_11_gram55_run0_eq : (box27919_11_gram54_left.bind (run row27919Orientation.signs 3 0x615285418173)) = box27919_11_gram55_run0 := by decide +kernel

private theorem box27919_11_gram55_run : box27919_11_gram54_left.bind (run row27919Orientation.signs 3 0x615285418173) = box27919_11_gram55_run0 :=
  box27919_11_gram55_run0_eq

private def box27919_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram55_run0 0 0 1 7 (-103857954392577) false).map Grid.toRows)
private def box27919_11_gram55_left : Option (Grid 12) := box27919_11_gram55_leftRows.map Grid.ofRows
private theorem box27919_11_gram55_left_eq : splitChild? row27919Orientation.signs box27919_11_gram55_run0 0 0 1 7 (-103857954392577) false = box27919_11_gram55_left := by decide +kernel

private def box27919_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram55_run0 0 0 1 7 (-103857954392577) true).map Grid.toRows)
private def box27919_11_gram55_right : Option (Grid 12) := box27919_11_gram55_rightRows.map Grid.ofRows
private theorem box27919_11_gram55_right_eq : splitChild? row27919Orientation.signs box27919_11_gram55_run0 0 0 1 7 (-103857954392577) true = box27919_11_gram55_right := by decide +kernel

private def box27919_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram55_left.bind (run row27919Orientation.signs 32 0x321063b9965321306320321063b9965365b2b3526052b28121306320321063b952878273b352605221303210528796b7b475b3758573507397537681b481b0818471b7515341403121303210b175817321738073b78154714371827132717031))).map Grid.toRows)
private def box27919_11_gram56_run0 : Option (Grid 12) := box27919_11_gram56_run0Rows.map Grid.ofRows
private theorem box27919_11_gram56_run0_eq : (box27919_11_gram55_left.bind (run row27919Orientation.signs 32 0x321063b9965321306320321063b9965365b2b3526052b28121306320321063b952878273b352605221303210528796b7b475b3758573507397537681b481b0818471b7515341403121303210b175817321738073b78154714371827132717031)) = box27919_11_gram56_run0 := by decide +kernel

private def box27919_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram56_run0.bind (run row27919Orientation.signs 16 0x321063b9965321306320321063b9965365b2b3526052b28121306320321063b9))).map Grid.toRows)
private def box27919_11_gram56_run32 : Option (Grid 12) := box27919_11_gram56_run32Rows.map Grid.ofRows
private theorem box27919_11_gram56_run32_eq : (box27919_11_gram56_run0.bind (run row27919Orientation.signs 16 0x321063b9965321306320321063b9965365b2b3526052b28121306320321063b9)) = box27919_11_gram56_run32 := by decide +kernel

private theorem box27919_11_gram56_run : box27919_11_gram55_left.bind (run row27919Orientation.signs 48 0x321063b9965321306320321063b9965365b2b3526052b28121306320321063b952878273b352605221303210528796b7b475b3758573507397537681b481b0818471b7515341403121303210b175817321738073b78154714371827132717031) = box27919_11_gram56_run32 :=
  run_from_eq row27919Orientation.signs 32 16 0x321063b9965321306320321063b9965365b2b3526052b28121306320321063b952878273b352605221303210528796b7b475b3758573507397537681b481b0818471b7515341403121303210b175817321738073b78154714371827132717031 box27919_11_gram56_run0_eq (box27919_11_gram56_run32_eq)

private def box27919_11_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram56_run32 0 0 3 7 (54000318788071) false).map Grid.toRows)
private def box27919_11_gram56_left : Option (Grid 12) := box27919_11_gram56_leftRows.map Grid.ofRows
private theorem box27919_11_gram56_left_eq : splitChild? row27919Orientation.signs box27919_11_gram56_run32 0 0 3 7 (54000318788071) false = box27919_11_gram56_left := by decide +kernel

private def box27919_11_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram56_run32 0 0 3 7 (54000318788071) true).map Grid.toRows)
private def box27919_11_gram56_right : Option (Grid 12) := box27919_11_gram56_rightRows.map Grid.ofRows
private theorem box27919_11_gram56_right_eq : splitChild? row27919Orientation.signs box27919_11_gram56_run32 0 0 3 7 (54000318788071) true = box27919_11_gram56_right := by decide +kernel

private def box27919_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram56_left.bind (run row27919Orientation.signs 32 0xa592a5323271a251213092a532a5a395a574a174a793a593a352a590a740a395a095a543a06260525021a395a295a574a2749073507397539253a543a7914251a5415341a041403132705287a394a1948573827391739753945343717031))).map Grid.toRows)
private def box27919_11_gram57_run0 : Option (Grid 12) := box27919_11_gram57_run0Rows.map Grid.ofRows
private theorem box27919_11_gram57_run0_eq : (box27919_11_gram56_left.bind (run row27919Orientation.signs 32 0xa592a5323271a251213092a532a5a395a574a174a793a593a352a590a740a395a095a543a06260525021a395a295a574a2749073507397539253a543a7914251a5415341a041403132705287a394a1948573827391739753945343717031)) = box27919_11_gram57_run0 := by decide +kernel

private def box27919_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram57_run0.bind (run row27919Orientation.signs 15 0xa592a5323271a251213092a532a5a395a574a174a793a593a352a590a740))).map Grid.toRows)
private def box27919_11_gram57_run32 : Option (Grid 12) := box27919_11_gram57_run32Rows.map Grid.ofRows
private theorem box27919_11_gram57_run32_eq : (box27919_11_gram57_run0.bind (run row27919Orientation.signs 15 0xa592a5323271a251213092a532a5a395a574a174a793a593a352a590a740)) = box27919_11_gram57_run32 := by decide +kernel

private theorem box27919_11_gram57_run : box27919_11_gram56_left.bind (run row27919Orientation.signs 47 0xa592a5323271a251213092a532a5a395a574a174a793a593a352a590a740a395a095a543a06260525021a395a295a574a2749073507397539253a543a7914251a5415341a041403132705287a394a1948573827391739753945343717031) = box27919_11_gram57_run32 :=
  run_from_eq row27919Orientation.signs 32 15 0xa592a5323271a251213092a532a5a395a574a174a793a593a352a590a740a395a095a543a06260525021a395a295a574a2749073507397539253a543a7914251a5415341a041403132705287a394a1948573827391739753945343717031 box27919_11_gram57_run0_eq (box27919_11_gram57_run32_eq)

def box27919_11_gram57 : Tree 12 := .close 47 0xa592a5323271a251213092a532a5a395a574a174a793a593a352a590a740a395a095a543a06260525021a395a295a574a2749073507397539253a543a7914251a5415341a041403132705287a394a1948573827391739753945343717031
private theorem box27919_11_gram57_checked : box27919_11_gram57.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram56_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram57_run (by decide +kernel)

private def box27919_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram56_right.bind (run row27919Orientation.signs 32 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274a174965365b26052a791b281b0818471423140312130632063b95287b785a394a194b0848573827391738173907380735073975396539453b352437132717031))).map Grid.toRows)
private def box27919_11_gram58_run0 : Option (Grid 12) := box27919_11_gram58_run0Rows.map Grid.ofRows
private theorem box27919_11_gram58_run0_eq : (box27919_11_gram56_right.bind (run row27919Orientation.signs 32 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274a174965365b26052a791b281b0818471423140312130632063b95287b785a394a194b0848573827391738173907380735073975396539453b352437132717031)) = box27919_11_gram58_run0 := by decide +kernel

private def box27919_11_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram58_run0.bind (run row27919Orientation.signs 32 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274))).map Grid.toRows)
private def box27919_11_gram58_run32 : Option (Grid 12) := box27919_11_gram58_run32Rows.map Grid.ofRows
private theorem box27919_11_gram58_run32_eq : (box27919_11_gram58_run0.bind (run row27919Orientation.signs 32 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274)) = box27919_11_gram58_run32 := by decide +kernel

private def box27919_11_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram58_run32.bind (run row27919Orientation.signs 3 0x312032a5a395))).map Grid.toRows)
private def box27919_11_gram58_run64 : Option (Grid 12) := box27919_11_gram58_run64Rows.map Grid.ofRows
private theorem box27919_11_gram58_run64_eq : (box27919_11_gram58_run32.bind (run row27919Orientation.signs 3 0x312032a5a395)) = box27919_11_gram58_run64 := by decide +kernel

private theorem box27919_11_gram58_run : box27919_11_gram56_right.bind (run row27919Orientation.signs 67 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274a174965365b26052a791b281b0818471423140312130632063b95287b785a394a194b0848573827391738173907380735073975396539453b352437132717031) = box27919_11_gram58_run64 :=
  run_from_eq row27919Orientation.signs 32 35 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274a174965365b26052a791b281b0818471423140312130632063b95287b785a394a194b0848573827391738173907380735073975396539453b352437132717031 box27919_11_gram58_run0_eq (run_from_eq row27919Orientation.signs 32 3 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274 box27919_11_gram58_run32_eq (box27919_11_gram58_run64_eq))

def box27919_11_gram58 : Tree 12 := .close 67 0x312032a5a395a574a593a352a790a590a740a540a094a062a04150212130321060b9a295b084a574a174967360739253a5437632a79121306320321063b9b475b375a574a274a174965365b26052a791b281b0818471423140312130632063b95287b785a394a194b0848573827391738173907380735073975396539453b352437132717031
private theorem box27919_11_gram58_checked : box27919_11_gram58.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram56_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram58_run (by decide +kernel)

def box27919_11_gram56 : Tree 12 := .split 48 0x321063b9965321306320321063b9965365b2b3526052b28121306320321063b952878273b352605221303210528796b7b475b3758573507397537681b481b0818471b7515341403121303210b175817321738073b78154714371827132717031 3 7 (54000318788071) box27919_11_gram57 box27919_11_gram58
private theorem box27919_11_gram56_checked : box27919_11_gram56.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram55_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram56_run box27919_11_gram56_left_eq box27919_11_gram56_right_eq box27919_11_gram57_checked box27919_11_gram58_checked

private def box27919_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram55_right.bind (run row27919Orientation.signs 3 0x534154714371))).map Grid.toRows)
private def box27919_11_gram59_run0 : Option (Grid 12) := box27919_11_gram59_run0Rows.map Grid.ofRows
private theorem box27919_11_gram59_run0_eq : (box27919_11_gram55_right.bind (run row27919Orientation.signs 3 0x534154714371)) = box27919_11_gram59_run0 := by decide +kernel

private theorem box27919_11_gram59_run : box27919_11_gram55_right.bind (run row27919Orientation.signs 3 0x534154714371) = box27919_11_gram59_run0 :=
  box27919_11_gram59_run0_eq

private def box27919_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram59_run0 0 0 3 7 (54000318788071) false).map Grid.toRows)
private def box27919_11_gram59_left : Option (Grid 12) := box27919_11_gram59_leftRows.map Grid.ofRows
private theorem box27919_11_gram59_left_eq : splitChild? row27919Orientation.signs box27919_11_gram59_run0 0 0 3 7 (54000318788071) false = box27919_11_gram59_left := by decide +kernel

private def box27919_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram59_run0 0 0 3 7 (54000318788071) true).map Grid.toRows)
private def box27919_11_gram59_right : Option (Grid 12) := box27919_11_gram59_rightRows.map Grid.ofRows
private theorem box27919_11_gram59_right_eq : splitChild? row27919Orientation.signs box27919_11_gram59_run0 0 0 3 7 (54000318788071) true = box27919_11_gram59_right := by decide +kernel

private def box27919_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram59_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a753a253a543a3522130a395a574a5939253a352a7915287a574a17485738273a7913270a19491739753945343717031))).map Grid.toRows)
private def box27919_11_gram60_run0 : Option (Grid 12) := box27919_11_gram60_run0Rows.map Grid.ofRows
private theorem box27919_11_gram60_run0_eq : (box27919_11_gram59_left.bind (run row27919Orientation.signs 32 0x321021a992a532a5a395a574a174a793a593a753a253a543a3522130a395a574a5939253a352a7915287a574a17485738273a7913270a19491739753945343717031)) = box27919_11_gram60_run0 := by decide +kernel

private def box27919_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram60_run0.bind (run row27919Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27919_11_gram60_run32 : Option (Grid 12) := box27919_11_gram60_run32Rows.map Grid.ofRows
private theorem box27919_11_gram60_run32_eq : (box27919_11_gram60_run0.bind (run row27919Orientation.signs 1 0x3210)) = box27919_11_gram60_run32 := by decide +kernel

private theorem box27919_11_gram60_run : box27919_11_gram59_left.bind (run row27919Orientation.signs 33 0x321021a992a532a5a395a574a174a793a593a753a253a543a3522130a395a574a5939253a352a7915287a574a17485738273a7913270a19491739753945343717031) = box27919_11_gram60_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x321021a992a532a5a395a574a174a793a593a753a253a543a3522130a395a574a5939253a352a7915287a574a17485738273a7913270a19491739753945343717031 box27919_11_gram60_run0_eq (box27919_11_gram60_run32_eq)

def box27919_11_gram60 : Tree 12 := .close 33 0x321021a992a532a5a395a574a174a793a593a753a253a543a3522130a395a574a5939253a352a7915287a574a17485738273a7913270a19491739753945343717031
private theorem box27919_11_gram60_checked : box27919_11_gram60.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram59_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram60_run (by decide +kernel)

private def box27919_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram59_right.bind (run row27919Orientation.signs 32 0xa1929172a152213092a532a5a395a174a793a593a753a253a543a352a395a574a593a352a791a574a1749253a7915287a174857382739753a79153413270a19491739753945343717031))).map Grid.toRows)
private def box27919_11_gram61_run0 : Option (Grid 12) := box27919_11_gram61_run0Rows.map Grid.ofRows
private theorem box27919_11_gram61_run0_eq : (box27919_11_gram59_right.bind (run row27919Orientation.signs 32 0xa1929172a152213092a532a5a395a174a793a593a753a253a543a352a395a574a593a352a791a574a1749253a7915287a174857382739753a79153413270a19491739753945343717031)) = box27919_11_gram61_run0 := by decide +kernel

private def box27919_11_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram61_run0.bind (run row27919Orientation.signs 5 0xa1929172a152213092a5))).map Grid.toRows)
private def box27919_11_gram61_run32 : Option (Grid 12) := box27919_11_gram61_run32Rows.map Grid.ofRows
private theorem box27919_11_gram61_run32_eq : (box27919_11_gram61_run0.bind (run row27919Orientation.signs 5 0xa1929172a152213092a5)) = box27919_11_gram61_run32 := by decide +kernel

private theorem box27919_11_gram61_run : box27919_11_gram59_right.bind (run row27919Orientation.signs 37 0xa1929172a152213092a532a5a395a174a793a593a753a253a543a352a395a574a593a352a791a574a1749253a7915287a174857382739753a79153413270a19491739753945343717031) = box27919_11_gram61_run32 :=
  run_from_eq row27919Orientation.signs 32 5 0xa1929172a152213092a532a5a395a174a793a593a753a253a543a352a395a574a593a352a791a574a1749253a7915287a174857382739753a79153413270a19491739753945343717031 box27919_11_gram61_run0_eq (box27919_11_gram61_run32_eq)

def box27919_11_gram61 : Tree 12 := .close 37 0xa1929172a152213092a532a5a395a174a793a593a753a253a543a352a395a574a593a352a791a574a1749253a7915287a174857382739753a79153413270a19491739753945343717031
private theorem box27919_11_gram61_checked : box27919_11_gram61.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram61_run (by decide +kernel)

def box27919_11_gram59 : Tree 12 := .split 3 0x534154714371 3 7 (54000318788071) box27919_11_gram60 box27919_11_gram61
private theorem box27919_11_gram59_checked : box27919_11_gram59.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram55_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram59_run box27919_11_gram59_left_eq box27919_11_gram59_right_eq box27919_11_gram60_checked box27919_11_gram61_checked

def box27919_11_gram55 : Tree 12 := .split 3 0x615285418173 1 7 (-103857954392577) box27919_11_gram56 box27919_11_gram59
private theorem box27919_11_gram55_checked : box27919_11_gram55.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram55_run box27919_11_gram55_left_eq box27919_11_gram55_right_eq box27919_11_gram56_checked box27919_11_gram59_checked

private def box27919_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram54_right.bind (run row27919Orientation.signs 10 0x8540502143502130321050212130807332717031))).map Grid.toRows)
private def box27919_11_gram62_run0 : Option (Grid 12) := box27919_11_gram62_run0Rows.map Grid.ofRows
private theorem box27919_11_gram62_run0_eq : (box27919_11_gram54_right.bind (run row27919Orientation.signs 10 0x8540502143502130321050212130807332717031)) = box27919_11_gram62_run0 := by decide +kernel

private theorem box27919_11_gram62_run : box27919_11_gram54_right.bind (run row27919Orientation.signs 10 0x8540502143502130321050212130807332717031) = box27919_11_gram62_run0 :=
  box27919_11_gram62_run0_eq

private def box27919_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram62_run0 0 0 1 7 (-103857954392577) false).map Grid.toRows)
private def box27919_11_gram62_left : Option (Grid 12) := box27919_11_gram62_leftRows.map Grid.ofRows
private theorem box27919_11_gram62_left_eq : splitChild? row27919Orientation.signs box27919_11_gram62_run0 0 0 1 7 (-103857954392577) false = box27919_11_gram62_left := by decide +kernel

private def box27919_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram62_run0 0 0 1 7 (-103857954392577) true).map Grid.toRows)
private def box27919_11_gram62_right : Option (Grid 12) := box27919_11_gram62_rightRows.map Grid.ofRows
private theorem box27919_11_gram62_right_eq : splitChild? row27919Orientation.signs box27919_11_gram62_run0 0 0 1 7 (-103857954392577) true = box27919_11_gram62_right := by decide +kernel

private def box27919_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram62_left.bind (run row27919Orientation.signs 32 0x32108541502121303210968398739870213063203210978370536152605253415021987021303210b17590738073507397536352b781547153714371827132717031))).map Grid.toRows)
private def box27919_11_gram63_run0 : Option (Grid 12) := box27919_11_gram63_run0Rows.map Grid.ofRows
private theorem box27919_11_gram63_run0_eq : (box27919_11_gram62_left.bind (run row27919Orientation.signs 32 0x32108541502121303210968398739870213063203210978370536152605253415021987021303210b17590738073507397536352b781547153714371827132717031)) = box27919_11_gram63_run0 := by decide +kernel

private def box27919_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram63_run0.bind (run row27919Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27919_11_gram63_run32 : Option (Grid 12) := box27919_11_gram63_run32Rows.map Grid.ofRows
private theorem box27919_11_gram63_run32_eq : (box27919_11_gram63_run0.bind (run row27919Orientation.signs 1 0x3210)) = box27919_11_gram63_run32 := by decide +kernel

private theorem box27919_11_gram63_run : box27919_11_gram62_left.bind (run row27919Orientation.signs 33 0x32108541502121303210968398739870213063203210978370536152605253415021987021303210b17590738073507397536352b781547153714371827132717031) = box27919_11_gram63_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0x32108541502121303210968398739870213063203210978370536152605253415021987021303210b17590738073507397536352b781547153714371827132717031 box27919_11_gram63_run0_eq (box27919_11_gram63_run32_eq)

private def box27919_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram63_run32 0 0 3 7 (65402058141261) false).map Grid.toRows)
private def box27919_11_gram63_left : Option (Grid 12) := box27919_11_gram63_leftRows.map Grid.ofRows
private theorem box27919_11_gram63_left_eq : splitChild? row27919Orientation.signs box27919_11_gram63_run32 0 0 3 7 (65402058141261) false = box27919_11_gram63_left := by decide +kernel

private def box27919_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram63_run32 0 0 3 7 (65402058141261) true).map Grid.toRows)
private def box27919_11_gram63_right : Option (Grid 12) := box27919_11_gram63_rightRows.map Grid.ofRows
private theorem box27919_11_gram63_right_eq : splitChild? row27919Orientation.signs box27919_11_gram63_run32 0 0 3 7 (65402058141261) true = box27919_11_gram63_right := by decide +kernel

private def box27919_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram63_left.bind (run row27919Orientation.signs 32 0x7632632063b9967360737632632063b996736073763263b99653632063b9b3875287b785b37585739753965365b260527681b281534163b9b3875287b785b375857382738173507343717031))).map Grid.toRows)
private def box27919_11_gram64_run0 : Option (Grid 12) := box27919_11_gram64_run0Rows.map Grid.ofRows
private theorem box27919_11_gram64_run0_eq : (box27919_11_gram63_left.bind (run row27919Orientation.signs 32 0x7632632063b9967360737632632063b996736073763263b99653632063b9b3875287b785b37585739753965365b260527681b281534163b9b3875287b785b375857382738173507343717031)) = box27919_11_gram64_run0 := by decide +kernel

private def box27919_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram64_run0.bind (run row27919Orientation.signs 6 0x7632632063b9967360737632))).map Grid.toRows)
private def box27919_11_gram64_run32 : Option (Grid 12) := box27919_11_gram64_run32Rows.map Grid.ofRows
private theorem box27919_11_gram64_run32_eq : (box27919_11_gram64_run0.bind (run row27919Orientation.signs 6 0x7632632063b9967360737632)) = box27919_11_gram64_run32 := by decide +kernel

private theorem box27919_11_gram64_run : box27919_11_gram63_left.bind (run row27919Orientation.signs 38 0x7632632063b9967360737632632063b996736073763263b99653632063b9b3875287b785b37585739753965365b260527681b281534163b9b3875287b785b375857382738173507343717031) = box27919_11_gram64_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0x7632632063b9967360737632632063b996736073763263b99653632063b9b3875287b785b37585739753965365b260527681b281534163b9b3875287b785b375857382738173507343717031 box27919_11_gram64_run0_eq (box27919_11_gram64_run32_eq)

private def box27919_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram64_run32 0 0 1 7 (-109455238963111) false).map Grid.toRows)
private def box27919_11_gram64_left : Option (Grid 12) := box27919_11_gram64_leftRows.map Grid.ofRows
private theorem box27919_11_gram64_left_eq : splitChild? row27919Orientation.signs box27919_11_gram64_run32 0 0 1 7 (-109455238963111) false = box27919_11_gram64_left := by decide +kernel

private def box27919_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram64_run32 0 0 1 7 (-109455238963111) true).map Grid.toRows)
private def box27919_11_gram64_right : Option (Grid 12) := box27919_11_gram64_rightRows.map Grid.ofRows
private theorem box27919_11_gram64_right_eq : splitChild? row27919Orientation.signs box27919_11_gram64_run32 0 0 1 7 (-109455238963111) true = box27919_11_gram64_right := by decide +kernel

private def box27919_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram64_left.bind (run row27919Orientation.signs 32 0xa532a5903210a2b6a395a543a562a062ba42a291b28142515341a041403121305287b475b175a394a1948273917381739073607394539253b7815471437182713271))).map Grid.toRows)
private def box27919_11_gram65_run0 : Option (Grid 12) := box27919_11_gram65_run0Rows.map Grid.ofRows
private theorem box27919_11_gram65_run0_eq : (box27919_11_gram64_left.bind (run row27919Orientation.signs 32 0xa532a5903210a2b6a395a543a562a062ba42a291b28142515341a041403121305287b475b175a394a1948273917381739073607394539253b7815471437182713271)) = box27919_11_gram65_run0 := by decide +kernel

private def box27919_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram65_run0.bind (run row27919Orientation.signs 1 0xa532))).map Grid.toRows)
private def box27919_11_gram65_run32 : Option (Grid 12) := box27919_11_gram65_run32Rows.map Grid.ofRows
private theorem box27919_11_gram65_run32_eq : (box27919_11_gram65_run0.bind (run row27919Orientation.signs 1 0xa532)) = box27919_11_gram65_run32 := by decide +kernel

private theorem box27919_11_gram65_run : box27919_11_gram64_left.bind (run row27919Orientation.signs 33 0xa532a5903210a2b6a395a543a562a062ba42a291b28142515341a041403121305287b475b175a394a1948273917381739073607394539253b7815471437182713271) = box27919_11_gram65_run32 :=
  run_from_eq row27919Orientation.signs 32 1 0xa532a5903210a2b6a395a543a562a062ba42a291b28142515341a041403121305287b475b175a394a1948273917381739073607394539253b7815471437182713271 box27919_11_gram65_run0_eq (box27919_11_gram65_run32_eq)

def box27919_11_gram65 : Tree 12 := .close 33 0xa532a5903210a2b6a395a543a562a062ba42a291b28142515341a041403121305287b475b175a394a1948273917381739073607394539253b7815471437182713271
private theorem box27919_11_gram65_checked : box27919_11_gram65.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram65_run (by decide +kernel)

private def box27919_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram64_right.bind (run row27919Orientation.signs 32 0xa953a5439543a592a352954194a0a590528792a5a395a295a09585739173907397539253a543a062a291a5415341a04140315287a394a1948573917360739753945392535471537143717031))).map Grid.toRows)
private def box27919_11_gram66_run0 : Option (Grid 12) := box27919_11_gram66_run0Rows.map Grid.ofRows
private theorem box27919_11_gram66_run0_eq : (box27919_11_gram64_right.bind (run row27919Orientation.signs 32 0xa953a5439543a592a352954194a0a590528792a5a395a295a09585739173907397539253a543a062a291a5415341a04140315287a394a1948573917360739753945392535471537143717031)) = box27919_11_gram66_run0 := by decide +kernel

private def box27919_11_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram66_run0.bind (run row27919Orientation.signs 6 0xa953a5439543a592a3529541))).map Grid.toRows)
private def box27919_11_gram66_run32 : Option (Grid 12) := box27919_11_gram66_run32Rows.map Grid.ofRows
private theorem box27919_11_gram66_run32_eq : (box27919_11_gram66_run0.bind (run row27919Orientation.signs 6 0xa953a5439543a592a3529541)) = box27919_11_gram66_run32 := by decide +kernel

private theorem box27919_11_gram66_run : box27919_11_gram64_right.bind (run row27919Orientation.signs 38 0xa953a5439543a592a352954194a0a590528792a5a395a295a09585739173907397539253a543a062a291a5415341a04140315287a394a1948573917360739753945392535471537143717031) = box27919_11_gram66_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0xa953a5439543a592a352954194a0a590528792a5a395a295a09585739173907397539253a543a062a291a5415341a04140315287a394a1948573917360739753945392535471537143717031 box27919_11_gram66_run0_eq (box27919_11_gram66_run32_eq)

def box27919_11_gram66 : Tree 12 := .close 38 0xa953a5439543a592a352954194a0a590528792a5a395a295a09585739173907397539253a543a062a291a5415341a04140315287a394a1948573917360739753945392535471537143717031
private theorem box27919_11_gram66_checked : box27919_11_gram66.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram66_run (by decide +kernel)

def box27919_11_gram64 : Tree 12 := .split 38 0x7632632063b9967360737632632063b996736073763263b99653632063b9b3875287b785b37585739753965365b260527681b281534163b9b3875287b785b375857382738173507343717031 1 7 (-109455238963111) box27919_11_gram65 box27919_11_gram66
private theorem box27919_11_gram64_checked : box27919_11_gram64.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram64_run box27919_11_gram64_left_eq box27919_11_gram64_right_eq box27919_11_gram65_checked box27919_11_gram66_checked

private def box27919_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram63_right.bind (run row27919Orientation.signs 32 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b32153215021967021306320321063b9b3875287b785b17585738273b781b281b3215321213032109173b15260527681b28121305287978385738273817390735073975332717031))).map Grid.toRows)
private def box27919_11_gram67_run0 : Option (Grid 12) := box27919_11_gram67_run0Rows.map Grid.ofRows
private theorem box27919_11_gram67_run0_eq : (box27919_11_gram63_right.bind (run row27919Orientation.signs 32 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b32153215021967021306320321063b9b3875287b785b17585738273b781b281b3215321213032109173b15260527681b28121305287978385738273817390735073975332717031)) = box27919_11_gram67_run0 := by decide +kernel

private def box27919_11_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram67_run0.bind (run row27919Orientation.signs 32 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b321532150219670))).map Grid.toRows)
private def box27919_11_gram67_run32 : Option (Grid 12) := box27919_11_gram67_run32Rows.map Grid.ofRows
private theorem box27919_11_gram67_run32_eq : (box27919_11_gram67_run0.bind (run row27919Orientation.signs 32 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b321532150219670)) = box27919_11_gram67_run32 := by decide +kernel

private def box27919_11_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram67_run32.bind (run row27919Orientation.signs 20 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b95287))).map Grid.toRows)
private def box27919_11_gram67_run64 : Option (Grid 12) := box27919_11_gram67_run64Rows.map Grid.ofRows
private theorem box27919_11_gram67_run64_eq : (box27919_11_gram67_run32.bind (run row27919Orientation.signs 20 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b95287)) = box27919_11_gram67_run64 := by decide +kernel

private theorem box27919_11_gram67_run : box27919_11_gram63_right.bind (run row27919Orientation.signs 84 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b32153215021967021306320321063b9b3875287b785b17585738273b781b281b3215321213032109173b15260527681b28121305287978385738273817390735073975332717031) = box27919_11_gram67_run64 :=
  run_from_eq row27919Orientation.signs 32 52 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b32153215021967021306320321063b9b3875287b785b17585738273b781b281b3215321213032109173b15260527681b28121305287978385738273817390735073975332717031 box27919_11_gram67_run0_eq (run_from_eq row27919Orientation.signs 32 20 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b321532150219670 box27919_11_gram67_run32_eq (box27919_11_gram67_run64_eq))

private def box27919_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram67_run64 0 0 1 7 (-109455238963111) false).map Grid.toRows)
private def box27919_11_gram67_left : Option (Grid 12) := box27919_11_gram67_leftRows.map Grid.ofRows
private theorem box27919_11_gram67_left_eq : splitChild? row27919Orientation.signs box27919_11_gram67_run64 0 0 1 7 (-109455238963111) false = box27919_11_gram67_left := by decide +kernel

private def box27919_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram67_run64 0 0 1 7 (-109455238963111) true).map Grid.toRows)
private def box27919_11_gram67_right : Option (Grid 12) := box27919_11_gram67_rightRows.map Grid.ofRows
private theorem box27919_11_gram67_right_eq : splitChild? row27919Orientation.signs box27919_11_gram67_run64 0 0 1 7 (-109455238963111) true = box27919_11_gram67_right := by decide +kernel

private def box27919_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram67_left.bind (run row27919Orientation.signs 32 0xa653a543a5b265b24372ba62a562a3626352ba42b281425153212130321063b9b3875287a395a295b785b17592839673827381732173a54365b2b152b781b28185715471437182713271b321))).map Grid.toRows)
private def box27919_11_gram68_run0 : Option (Grid 12) := box27919_11_gram68_run0Rows.map Grid.ofRows
private theorem box27919_11_gram68_run0_eq : (box27919_11_gram67_left.bind (run row27919Orientation.signs 32 0xa653a543a5b265b24372ba62a562a3626352ba42b281425153212130321063b9b3875287a395a295b785b17592839673827381732173a54365b2b152b781b28185715471437182713271b321)) = box27919_11_gram68_run0 := by decide +kernel

private def box27919_11_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram68_run0.bind (run row27919Orientation.signs 6 0xa653a543a5b265b24372ba62))).map Grid.toRows)
private def box27919_11_gram68_run32 : Option (Grid 12) := box27919_11_gram68_run32Rows.map Grid.ofRows
private theorem box27919_11_gram68_run32_eq : (box27919_11_gram68_run0.bind (run row27919Orientation.signs 6 0xa653a543a5b265b24372ba62)) = box27919_11_gram68_run32 := by decide +kernel

private theorem box27919_11_gram68_run : box27919_11_gram67_left.bind (run row27919Orientation.signs 38 0xa653a543a5b265b24372ba62a562a3626352ba42b281425153212130321063b9b3875287a395a295b785b17592839673827381732173a54365b2b152b781b28185715471437182713271b321) = box27919_11_gram68_run32 :=
  run_from_eq row27919Orientation.signs 32 6 0xa653a543a5b265b24372ba62a562a3626352ba42b281425153212130321063b9b3875287a395a295b785b17592839673827381732173a54365b2b152b781b28185715471437182713271b321 box27919_11_gram68_run0_eq (box27919_11_gram68_run32_eq)

def box27919_11_gram68 : Tree 12 := .close 38 0xa653a543a5b265b24372ba62a562a3626352ba42b281425153212130321063b9b3875287a395a295b785b17592839673827381732173a54365b2b152b781b28185715471437182713271b321
private theorem box27919_11_gram68_checked : box27919_11_gram68.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram68_run (by decide +kernel)

private def box27919_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram67_right.bind (run row27919Orientation.signs 19 0x32a663a5a395a29565a3a563a54365b2a352b28153415287a39585738173a543547153714371))).map Grid.toRows)
private def box27919_11_gram69_run0 : Option (Grid 12) := box27919_11_gram69_run0Rows.map Grid.ofRows
private theorem box27919_11_gram69_run0_eq : (box27919_11_gram67_right.bind (run row27919Orientation.signs 19 0x32a663a5a395a29565a3a563a54365b2a352b28153415287a39585738173a543547153714371)) = box27919_11_gram69_run0 := by decide +kernel

private theorem box27919_11_gram69_run : box27919_11_gram67_right.bind (run row27919Orientation.signs 19 0x32a663a5a395a29565a3a563a54365b2a352b28153415287a39585738173a543547153714371) = box27919_11_gram69_run0 :=
  box27919_11_gram69_run0_eq

def box27919_11_gram69 : Tree 12 := .close 19 0x32a663a5a395a29565a3a563a54365b2a352b28153415287a39585738173a543547153714371
private theorem box27919_11_gram69_checked : box27919_11_gram69.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram69_run (by decide +kernel)

def box27919_11_gram67 : Tree 12 := .split 84 0x63203210a3b9b175a57482736073ba42a7427632a291b781b2814251b32153212130321063b9528792b6b475b175a194967385739253b15291527632b781b281532194502130321063b9b78596738573827390735073975392537053b152b281b32153215021967021306320321063b9b3875287b785b17585738273b781b281b3215321213032109173b15260527681b28121305287978385738273817390735073975332717031 1 7 (-109455238963111) box27919_11_gram68 box27919_11_gram69
private theorem box27919_11_gram67_checked : box27919_11_gram67.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram63_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram67_run box27919_11_gram67_left_eq box27919_11_gram67_right_eq box27919_11_gram68_checked box27919_11_gram69_checked

def box27919_11_gram63 : Tree 12 := .split 33 0x32108541502121303210968398739870213063203210978370536152605253415021987021303210b17590738073507397536352b781547153714371827132717031 3 7 (65402058141261) box27919_11_gram64 box27919_11_gram67
private theorem box27919_11_gram63_checked : box27919_11_gram63.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram63_run box27919_11_gram63_left_eq box27919_11_gram63_right_eq box27919_11_gram64_checked box27919_11_gram67_checked

private def box27919_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram62_right.bind (run row27919Orientation.signs 6 0x987090739753547153717031))).map Grid.toRows)
private def box27919_11_gram70_run0 : Option (Grid 12) := box27919_11_gram70_run0Rows.map Grid.ofRows
private theorem box27919_11_gram70_run0_eq : (box27919_11_gram62_right.bind (run row27919Orientation.signs 6 0x987090739753547153717031)) = box27919_11_gram70_run0 := by decide +kernel

private theorem box27919_11_gram70_run : box27919_11_gram62_right.bind (run row27919Orientation.signs 6 0x987090739753547153717031) = box27919_11_gram70_run0 :=
  box27919_11_gram70_run0_eq

private def box27919_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram70_run0 0 0 3 7 (65402058141261) false).map Grid.toRows)
private def box27919_11_gram70_left : Option (Grid 12) := box27919_11_gram70_leftRows.map Grid.ofRows
private theorem box27919_11_gram70_left_eq : splitChild? row27919Orientation.signs box27919_11_gram70_run0 0 0 3 7 (65402058141261) false = box27919_11_gram70_left := by decide +kernel

private def box27919_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram70_run0 0 0 3 7 (65402058141261) true).map Grid.toRows)
private def box27919_11_gram70_right : Option (Grid 12) := box27919_11_gram70_rightRows.map Grid.ofRows
private theorem box27919_11_gram70_right_eq : splitChild? row27919Orientation.signs box27919_11_gram70_run0 0 0 3 7 (65402058141261) true = box27919_11_gram70_right := by decide +kernel

private def box27919_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram70_left.bind (run row27919Orientation.signs 2 0x53414371))).map Grid.toRows)
private def box27919_11_gram71_run0 : Option (Grid 12) := box27919_11_gram71_run0Rows.map Grid.ofRows
private theorem box27919_11_gram71_run0_eq : (box27919_11_gram70_left.bind (run row27919Orientation.signs 2 0x53414371)) = box27919_11_gram71_run0 := by decide +kernel

private theorem box27919_11_gram71_run : box27919_11_gram70_left.bind (run row27919Orientation.signs 2 0x53414371) = box27919_11_gram71_run0 :=
  box27919_11_gram71_run0_eq

private def box27919_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram71_run0 0 0 1 7 (-98260669822043) false).map Grid.toRows)
private def box27919_11_gram71_left : Option (Grid 12) := box27919_11_gram71_leftRows.map Grid.ofRows
private theorem box27919_11_gram71_left_eq : splitChild? row27919Orientation.signs box27919_11_gram71_run0 0 0 1 7 (-98260669822043) false = box27919_11_gram71_left := by decide +kernel

private def box27919_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram71_run0 0 0 1 7 (-98260669822043) true).map Grid.toRows)
private def box27919_11_gram71_right : Option (Grid 12) := box27919_11_gram71_rightRows.map Grid.ofRows
private theorem box27919_11_gram71_right_eq : splitChild? row27919Orientation.signs box27919_11_gram71_run0 0 0 1 7 (-98260669822043) true = box27919_11_gram71_right := by decide +kernel

private def box27919_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram71_left.bind (run row27919Orientation.signs 23 0x52a992a5a593a2539253a543a3525287a39585738273a543a54153413270a394a194917394535471437182717031))).map Grid.toRows)
private def box27919_11_gram72_run0 : Option (Grid 12) := box27919_11_gram72_run0Rows.map Grid.ofRows
private theorem box27919_11_gram72_run0_eq : (box27919_11_gram71_left.bind (run row27919Orientation.signs 23 0x52a992a5a593a2539253a543a3525287a39585738273a543a54153413270a394a194917394535471437182717031)) = box27919_11_gram72_run0 := by decide +kernel

private theorem box27919_11_gram72_run : box27919_11_gram71_left.bind (run row27919Orientation.signs 23 0x52a992a5a593a2539253a543a3525287a39585738273a543a54153413270a394a194917394535471437182717031) = box27919_11_gram72_run0 :=
  box27919_11_gram72_run0_eq

def box27919_11_gram72 : Tree 12 := .close 23 0x52a992a5a593a2539253a543a3525287a39585738273a543a54153413270a394a194917394535471437182717031
private theorem box27919_11_gram72_checked : box27919_11_gram72.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram72_run (by decide +kernel)

private def box27919_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram71_right.bind (run row27919Orientation.signs 21 0x32a5a395a593a543a3525287a395a394a574a79182703270a19485739173975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram73_run0 : Option (Grid 12) := box27919_11_gram73_run0Rows.map Grid.ofRows
private theorem box27919_11_gram73_run0_eq : (box27919_11_gram71_right.bind (run row27919Orientation.signs 21 0x32a5a395a593a543a3525287a395a394a574a79182703270a19485739173975394535471537143717031)) = box27919_11_gram73_run0 := by decide +kernel

private theorem box27919_11_gram73_run : box27919_11_gram71_right.bind (run row27919Orientation.signs 21 0x32a5a395a593a543a3525287a395a394a574a79182703270a19485739173975394535471537143717031) = box27919_11_gram73_run0 :=
  box27919_11_gram73_run0_eq

def box27919_11_gram73 : Tree 12 := .close 21 0x32a5a395a593a543a3525287a395a394a574a79182703270a19485739173975394535471537143717031
private theorem box27919_11_gram73_checked : box27919_11_gram73.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram73_run (by decide +kernel)

def box27919_11_gram71 : Tree 12 := .split 2 0x53414371 1 7 (-98260669822043) box27919_11_gram72 box27919_11_gram73
private theorem box27919_11_gram71_checked : box27919_11_gram71.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram71_run box27919_11_gram71_left_eq box27919_11_gram71_right_eq box27919_11_gram72_checked box27919_11_gram73_checked

private def box27919_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram70_right.bind (run row27919Orientation.signs 13 0x3210213032102130321052878573534121309783827343713271))).map Grid.toRows)
private def box27919_11_gram74_run0 : Option (Grid 12) := box27919_11_gram74_run0Rows.map Grid.ofRows
private theorem box27919_11_gram74_run0_eq : (box27919_11_gram70_right.bind (run row27919Orientation.signs 13 0x3210213032102130321052878573534121309783827343713271)) = box27919_11_gram74_run0 := by decide +kernel

private theorem box27919_11_gram74_run : box27919_11_gram70_right.bind (run row27919Orientation.signs 13 0x3210213032102130321052878573534121309783827343713271) = box27919_11_gram74_run0 :=
  box27919_11_gram74_run0_eq

private def box27919_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram74_run0 0 0 1 7 (-98260669822043) false).map Grid.toRows)
private def box27919_11_gram74_left : Option (Grid 12) := box27919_11_gram74_leftRows.map Grid.ofRows
private theorem box27919_11_gram74_left_eq : splitChild? row27919Orientation.signs box27919_11_gram74_run0 0 0 1 7 (-98260669822043) false = box27919_11_gram74_left := by decide +kernel

private def box27919_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_11_gram74_run0 0 0 1 7 (-98260669822043) true).map Grid.toRows)
private def box27919_11_gram74_right : Option (Grid 12) := box27919_11_gram74_rightRows.map Grid.ofRows
private theorem box27919_11_gram74_right_eq : splitChild? row27919Orientation.signs box27919_11_gram74_run0 0 0 1 7 (-98260669822043) true = box27919_11_gram74_right := by decide +kernel

private def box27919_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram74_left.bind (run row27919Orientation.signs 32 0x52a992a5a5939253a543a352a59032105287a395a0958573827390739753a543a0626052a2915341a0414031502121305287a394a194a57491735073975394539253547153714371827132717031))).map Grid.toRows)
private def box27919_11_gram75_run0 : Option (Grid 12) := box27919_11_gram75_run0Rows.map Grid.ofRows
private theorem box27919_11_gram75_run0_eq : (box27919_11_gram74_left.bind (run row27919Orientation.signs 32 0x52a992a5a5939253a543a352a59032105287a395a0958573827390739753a543a0626052a2915341a0414031502121305287a394a194a57491735073975394539253547153714371827132717031)) = box27919_11_gram75_run0 := by decide +kernel

private def box27919_11_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram75_run0.bind (run row27919Orientation.signs 7 0x52a992a5a5939253a543a352a590))).map Grid.toRows)
private def box27919_11_gram75_run32 : Option (Grid 12) := box27919_11_gram75_run32Rows.map Grid.ofRows
private theorem box27919_11_gram75_run32_eq : (box27919_11_gram75_run0.bind (run row27919Orientation.signs 7 0x52a992a5a5939253a543a352a590)) = box27919_11_gram75_run32 := by decide +kernel

private theorem box27919_11_gram75_run : box27919_11_gram74_left.bind (run row27919Orientation.signs 39 0x52a992a5a5939253a543a352a59032105287a395a0958573827390739753a543a0626052a2915341a0414031502121305287a394a194a57491735073975394539253547153714371827132717031) = box27919_11_gram75_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x52a992a5a5939253a543a352a59032105287a395a0958573827390739753a543a0626052a2915341a0414031502121305287a394a194a57491735073975394539253547153714371827132717031 box27919_11_gram75_run0_eq (box27919_11_gram75_run32_eq)

def box27919_11_gram75 : Tree 12 := .close 39 0x52a992a5a5939253a543a352a59032105287a395a0958573827390739753a543a0626052a2915341a0414031502121305287a394a194a57491735073975394539253547153714371827132717031
private theorem box27919_11_gram75_checked : box27919_11_gram75.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box27919_11_gram75_run (by decide +kernel)

private def box27919_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_11_gram74_right.bind (run row27919Orientation.signs 25 0x52a9a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a1949173975394535471537143717031))).map Grid.toRows)
private def box27919_11_gram76_run0 : Option (Grid 12) := box27919_11_gram76_run0Rows.map Grid.ofRows
private theorem box27919_11_gram76_run0_eq : (box27919_11_gram74_right.bind (run row27919Orientation.signs 25 0x52a9a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a1949173975394535471537143717031)) = box27919_11_gram76_run0 := by decide +kernel

private theorem box27919_11_gram76_run : box27919_11_gram74_right.bind (run row27919Orientation.signs 25 0x52a9a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a1949173975394535471537143717031) = box27919_11_gram76_run0 :=
  box27919_11_gram76_run0_eq

def box27919_11_gram76 : Tree 12 := .close 25 0x52a9a593a2539253a543a3525287a395a57485738273a543a791a54153413270a394a1949173975394535471537143717031
private theorem box27919_11_gram76_checked : box27919_11_gram76.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box27919_11_gram76_run (by decide +kernel)

def box27919_11_gram74 : Tree 12 := .split 13 0x3210213032102130321052878573534121309783827343713271 1 7 (-98260669822043) box27919_11_gram75 box27919_11_gram76
private theorem box27919_11_gram74_checked : box27919_11_gram74.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram74_run box27919_11_gram74_left_eq box27919_11_gram74_right_eq box27919_11_gram75_checked box27919_11_gram76_checked

def box27919_11_gram70 : Tree 12 := .split 6 0x987090739753547153717031 3 7 (65402058141261) box27919_11_gram71 box27919_11_gram74
private theorem box27919_11_gram70_checked : box27919_11_gram70.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram62_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram70_run box27919_11_gram70_left_eq box27919_11_gram70_right_eq box27919_11_gram71_checked box27919_11_gram74_checked

def box27919_11_gram62 : Tree 12 := .split 10 0x8540502143502130321050212130807332717031 1 7 (-103857954392577) box27919_11_gram63 box27919_11_gram70
private theorem box27919_11_gram62_checked : box27919_11_gram62.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram54_right = true :=
  Tree.checkToFrom_split_eq box27919_11_gram62_run box27919_11_gram62_left_eq box27919_11_gram62_right_eq box27919_11_gram63_checked box27919_11_gram70_checked

def box27919_11_gram54 : Tree 12 := .split 4 0x4375547153718271 3 7 (59701188464666) box27919_11_gram55 box27919_11_gram62
theorem box27919_11_gram54_checked : box27919_11_gram54.checkToFrom row27919Orientation.signs (fun _ => false) box27919_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box27919_11_gram54_run box27919_11_gram54_left_eq box27919_11_gram54_right_eq box27919_11_gram55_checked box27919_11_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

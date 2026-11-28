module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram36_left.bind (run row27679Orientation.signs 3 0x754154314031))).map Grid.toRows)
private def box27679_7_gram37_run0 : Option (Grid 12) := box27679_7_gram37_run0Rows.map Grid.ofRows
private theorem box27679_7_gram37_run0_eq : (box27679_7_gram36_left.bind (run row27679Orientation.signs 3 0x754154314031)) = box27679_7_gram37_run0 := by decide +kernel

private theorem box27679_7_gram37_run : box27679_7_gram36_left.bind (run row27679Orientation.signs 3 0x754154314031) = box27679_7_gram37_run0 :=
  box27679_7_gram37_run0_eq

private def box27679_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram37_run0 0 0 1 7 (-119654310919030) false).map Grid.toRows)
private def box27679_7_gram37_left : Option (Grid 12) := box27679_7_gram37_leftRows.map Grid.ofRows
private theorem box27679_7_gram37_left_eq : splitChild? row27679Orientation.signs box27679_7_gram37_run0 0 0 1 7 (-119654310919030) false = box27679_7_gram37_left := by decide +kernel

private def box27679_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram37_run0 0 0 1 7 (-119654310919030) true).map Grid.toRows)
private def box27679_7_gram37_right : Option (Grid 12) := box27679_7_gram37_rightRows.map Grid.ofRows
private theorem box27679_7_gram37_right_eq : splitChild? row27679Orientation.signs box27679_7_gram37_run0 0 0 1 7 (-119654310919030) true = box27679_7_gram37_right := by decide +kernel

private def box27679_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram37_left.bind (run row27679Orientation.signs 10 0xa821213032109740213054713271754173417041))).map Grid.toRows)
private def box27679_7_gram38_run0 : Option (Grid 12) := box27679_7_gram38_run0Rows.map Grid.ofRows
private theorem box27679_7_gram38_run0_eq : (box27679_7_gram37_left.bind (run row27679Orientation.signs 10 0xa821213032109740213054713271754173417041)) = box27679_7_gram38_run0 := by decide +kernel

private theorem box27679_7_gram38_run : box27679_7_gram37_left.bind (run row27679Orientation.signs 10 0xa821213032109740213054713271754173417041) = box27679_7_gram38_run0 :=
  box27679_7_gram38_run0_eq

private def box27679_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram38_run0 0 0 3 4 (136424638172670) false).map Grid.toRows)
private def box27679_7_gram38_left : Option (Grid 12) := box27679_7_gram38_leftRows.map Grid.ofRows
private theorem box27679_7_gram38_left_eq : splitChild? row27679Orientation.signs box27679_7_gram38_run0 0 0 3 4 (136424638172670) false = box27679_7_gram38_left := by decide +kernel

private def box27679_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram38_run0 0 0 3 4 (136424638172670) true).map Grid.toRows)
private def box27679_7_gram38_right : Option (Grid 12) := box27679_7_gram38_rightRows.map Grid.ofRows
private theorem box27679_7_gram38_right_eq : splitChild? row27679Orientation.signs box27679_7_gram38_run0 0 0 3 4 (136424638172670) true = box27679_7_gram38_right := by decide +kernel

private def box27679_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram38_left.bind (run row27679Orientation.signs 17 0x53a7a38773a5a37575a3a821a3212130a397a387a175756332717541734153415431))).map Grid.toRows)
private def box27679_7_gram39_run0 : Option (Grid 12) := box27679_7_gram39_run0Rows.map Grid.ofRows
private theorem box27679_7_gram39_run0_eq : (box27679_7_gram38_left.bind (run row27679Orientation.signs 17 0x53a7a38773a5a37575a3a821a3212130a397a387a175756332717541734153415431)) = box27679_7_gram39_run0 := by decide +kernel

private theorem box27679_7_gram39_run : box27679_7_gram38_left.bind (run row27679Orientation.signs 17 0x53a7a38773a5a37575a3a821a3212130a397a387a175756332717541734153415431) = box27679_7_gram39_run0 :=
  box27679_7_gram39_run0_eq

def box27679_7_gram39 : Tree 12 := .close 17 0x53a7a38773a5a37575a3a821a3212130a397a387a175756332717541734153415431
private theorem box27679_7_gram39_checked : box27679_7_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram39_run (by decide +kernel)

private def box27679_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram38_right.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a054705475a3b793b083a073a453b543a4715471a051b5a7b3a753a7a387b7a5a375a175a1745074a85475a3a453b543a47154715341a387a375a17575a3a821a3212130321085a7a387a175a1725471a8212130321075baa397b793b543a17297402130b384904380433271734170414031))).map Grid.toRows)
private def box27679_7_gram40_run0 : Option (Grid 12) := box27679_7_gram40_run0Rows.map Grid.ofRows
private theorem box27679_7_gram40_run0_eq : (box27679_7_gram38_right.bind (run row27679Orientation.signs 32 0xb097b7a5b0a4b054a054705475a3b793b083a073a453b543a4715471a051b5a7b3a753a7a387b7a5a375a175a1745074a85475a3a453b543a47154715341a387a375a17575a3a821a3212130321085a7a387a175a1725471a8212130321075baa397b793b543a17297402130b384904380433271734170414031)) = box27679_7_gram40_run0 := by decide +kernel

private def box27679_7_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram40_run0.bind (run row27679Orientation.signs 29 0xb097b7a5b0a4b054a054705475a3b793b083a073a453b543a4715471a051b5a7b3a753a7a387b7a5a375a175a1745074a85475a3a453b543a471))).map Grid.toRows)
private def box27679_7_gram40_run32 : Option (Grid 12) := box27679_7_gram40_run32Rows.map Grid.ofRows
private theorem box27679_7_gram40_run32_eq : (box27679_7_gram40_run0.bind (run row27679Orientation.signs 29 0xb097b7a5b0a4b054a054705475a3b793b083a073a453b543a4715471a051b5a7b3a753a7a387b7a5a375a175a1745074a85475a3a453b543a471)) = box27679_7_gram40_run32 := by decide +kernel

private theorem box27679_7_gram40_run : box27679_7_gram38_right.bind (run row27679Orientation.signs 61 0xb097b7a5b0a4b054a054705475a3b793b083a073a453b543a4715471a051b5a7b3a753a7a387b7a5a375a175a1745074a85475a3a453b543a47154715341a387a375a17575a3a821a3212130321085a7a387a175a1725471a8212130321075baa397b793b543a17297402130b384904380433271734170414031) = box27679_7_gram40_run32 :=
  run_from_eq row27679Orientation.signs 32 29 0xb097b7a5b0a4b054a054705475a3b793b083a073a453b543a4715471a051b5a7b3a753a7a387b7a5a375a175a1745074a85475a3a453b543a47154715341a387a375a17575a3a821a3212130321085a7a387a175a1725471a8212130321075baa397b793b543a17297402130b384904380433271734170414031 box27679_7_gram40_run0_eq (box27679_7_gram40_run32_eq)

def box27679_7_gram40 : Tree 12 := .close 61 0xb097b7a5b0a4b054a054705475a3b793b083a073a453b543a4715471a051b5a7b3a753a7a387b7a5a375a175a1745074a85475a3a453b543a47154715341a387a375a17575a3a821a3212130321085a7a387a175a1725471a8212130321075baa397b793b543a17297402130b384904380433271734170414031
private theorem box27679_7_gram40_checked : box27679_7_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram40_run (by decide +kernel)

def box27679_7_gram38 : Tree 12 := .split 10 0xa821213032109740213054713271754173417041 3 4 (136424638172670) box27679_7_gram39 box27679_7_gram40
private theorem box27679_7_gram38_checked : box27679_7_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram38_run box27679_7_gram38_left_eq box27679_7_gram38_right_eq box27679_7_gram39_checked box27679_7_gram40_checked

private theorem box27679_7_gram41_run : box27679_7_gram37_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram37_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram37_right

private def box27679_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram37_right 0 0 3 4 (136424638172670) false).map Grid.toRows)
private def box27679_7_gram41_left : Option (Grid 12) := box27679_7_gram41_leftRows.map Grid.ofRows
private theorem box27679_7_gram41_left_eq : splitChild? row27679Orientation.signs box27679_7_gram37_right 0 0 3 4 (136424638172670) false = box27679_7_gram41_left := by decide +kernel

private def box27679_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram37_right 0 0 3 4 (136424638172670) true).map Grid.toRows)
private def box27679_7_gram41_right : Option (Grid 12) := box27679_7_gram41_rightRows.map Grid.ofRows
private theorem box27679_7_gram41_right_eq : splitChild? row27679Orientation.signs box27679_7_gram37_right 0 0 3 4 (136424638172670) true = box27679_7_gram41_right := by decide +kernel

private def box27679_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram41_left.bind (run row27679Orientation.signs 13 0xa387a89798409740807391439043804375417341704154314031))).map Grid.toRows)
private def box27679_7_gram42_run0 : Option (Grid 12) := box27679_7_gram42_run0Rows.map Grid.ofRows
private theorem box27679_7_gram42_run0_eq : (box27679_7_gram41_left.bind (run row27679Orientation.signs 13 0xa387a89798409740807391439043804375417341704154314031)) = box27679_7_gram42_run0 := by decide +kernel

private theorem box27679_7_gram42_run : box27679_7_gram41_left.bind (run row27679Orientation.signs 13 0xa387a89798409740807391439043804375417341704154314031) = box27679_7_gram42_run0 :=
  box27679_7_gram42_run0_eq

private def box27679_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram42_run0 0 0 1 7 (-109803539974405) false).map Grid.toRows)
private def box27679_7_gram42_left : Option (Grid 12) := box27679_7_gram42_leftRows.map Grid.ofRows
private theorem box27679_7_gram42_left_eq : splitChild? row27679Orientation.signs box27679_7_gram42_run0 0 0 1 7 (-109803539974405) false = box27679_7_gram42_left := by decide +kernel

private def box27679_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram42_run0 0 0 1 7 (-109803539974405) true).map Grid.toRows)
private def box27679_7_gram42_right : Option (Grid 12) := box27679_7_gram42_rightRows.map Grid.ofRows
private theorem box27679_7_gram42_right_eq : splitChild? row27679Orientation.signs box27679_7_gram42_run0 0 0 1 7 (-109803539974405) true = box27679_7_gram42_right := by decide +kernel

private def box27679_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram42_left.bind (run row27679Orientation.signs 13 0x73a5a375a35475a3a4715471a397a387a1757563974175417341))).map Grid.toRows)
private def box27679_7_gram43_run0 : Option (Grid 12) := box27679_7_gram43_run0Rows.map Grid.ofRows
private theorem box27679_7_gram43_run0_eq : (box27679_7_gram42_left.bind (run row27679Orientation.signs 13 0x73a5a375a35475a3a4715471a397a387a1757563974175417341)) = box27679_7_gram43_run0 := by decide +kernel

private theorem box27679_7_gram43_run : box27679_7_gram42_left.bind (run row27679Orientation.signs 13 0x73a5a375a35475a3a4715471a397a387a1757563974175417341) = box27679_7_gram43_run0 :=
  box27679_7_gram43_run0_eq

def box27679_7_gram43 : Tree 12 := .close 13 0x73a5a375a35475a3a4715471a397a387a1757563974175417341
private theorem box27679_7_gram43_checked : box27679_7_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram43_run (by decide +kernel)

private def box27679_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram42_right.bind (run row27679Orientation.signs 32 0xa75475a354a3a453548153818571a471a371a34185a7a387a187a17575a3819398438471a8515341853185a7a897a387a8b4a174819398737563a453547153419840a397a387a47380737563547197417341))).map Grid.toRows)
private def box27679_7_gram44_run0 : Option (Grid 12) := box27679_7_gram44_run0Rows.map Grid.ofRows
private theorem box27679_7_gram44_run0_eq : (box27679_7_gram42_right.bind (run row27679Orientation.signs 32 0xa75475a354a3a453548153818571a471a371a34185a7a387a187a17575a3819398438471a8515341853185a7a897a387a8b4a174819398737563a453547153419840a397a387a47380737563547197417341)) = box27679_7_gram44_run0 := by decide +kernel

private def box27679_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram44_run0.bind (run row27679Orientation.signs 9 0xa75475a354a3a453548153818571a471a371))).map Grid.toRows)
private def box27679_7_gram44_run32 : Option (Grid 12) := box27679_7_gram44_run32Rows.map Grid.ofRows
private theorem box27679_7_gram44_run32_eq : (box27679_7_gram44_run0.bind (run row27679Orientation.signs 9 0xa75475a354a3a453548153818571a471a371)) = box27679_7_gram44_run32 := by decide +kernel

private theorem box27679_7_gram44_run : box27679_7_gram42_right.bind (run row27679Orientation.signs 41 0xa75475a354a3a453548153818571a471a371a34185a7a387a187a17575a3819398438471a8515341853185a7a897a387a8b4a174819398737563a453547153419840a397a387a47380737563547197417341) = box27679_7_gram44_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa75475a354a3a453548153818571a471a371a34185a7a387a187a17575a3819398438471a8515341853185a7a897a387a8b4a174819398737563a453547153419840a397a387a47380737563547197417341 box27679_7_gram44_run0_eq (box27679_7_gram44_run32_eq)

def box27679_7_gram44 : Tree 12 := .close 41 0xa75475a354a3a453548153818571a471a371a34185a7a387a187a17575a3819398438471a8515341853185a7a897a387a8b4a174819398737563a453547153419840a397a387a47380737563547197417341
private theorem box27679_7_gram44_checked : box27679_7_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram44_run (by decide +kernel)

def box27679_7_gram42 : Tree 12 := .split 13 0xa387a89798409740807391439043804375417341704154314031 1 7 (-109803539974405) box27679_7_gram43 box27679_7_gram44
private theorem box27679_7_gram42_checked : box27679_7_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram42_run box27679_7_gram42_left_eq box27679_7_gram42_right_eq box27679_7_gram43_checked box27679_7_gram44_checked

private def box27679_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram41_right.bind (run row27679Orientation.signs 10 0x709198409740b384807391439043734170414031))).map Grid.toRows)
private def box27679_7_gram45_run0 : Option (Grid 12) := box27679_7_gram45_run0Rows.map Grid.ofRows
private theorem box27679_7_gram45_run0_eq : (box27679_7_gram41_right.bind (run row27679Orientation.signs 10 0x709198409740b384807391439043734170414031)) = box27679_7_gram45_run0 := by decide +kernel

private theorem box27679_7_gram45_run : box27679_7_gram41_right.bind (run row27679Orientation.signs 10 0x709198409740b384807391439043734170414031) = box27679_7_gram45_run0 :=
  box27679_7_gram45_run0_eq

private def box27679_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram45_run0 0 0 1 7 (-109803539974405) false).map Grid.toRows)
private def box27679_7_gram45_left : Option (Grid 12) := box27679_7_gram45_leftRows.map Grid.ofRows
private theorem box27679_7_gram45_left_eq : splitChild? row27679Orientation.signs box27679_7_gram45_run0 0 0 1 7 (-109803539974405) false = box27679_7_gram45_left := by decide +kernel

private def box27679_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram45_run0 0 0 1 7 (-109803539974405) true).map Grid.toRows)
private def box27679_7_gram45_right : Option (Grid 12) := box27679_7_gram45_rightRows.map Grid.ofRows
private theorem box27679_7_gram45_right_eq : splitChild? row27679Orientation.signs box27679_7_gram45_run0 0 0 1 7 (-109803539974405) true = box27679_7_gram45_right := by decide +kernel

private def box27679_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram45_left.bind (run row27679Orientation.signs 32 0x75a353a7a387a37575a3a821a32121303210a17575a3827353412130321075baa397a387b793b5435471534197402130a89775635471827132719741754173417041))).map Grid.toRows)
private def box27679_7_gram46_run0 : Option (Grid 12) := box27679_7_gram46_run0Rows.map Grid.ofRows
private theorem box27679_7_gram46_run0_eq : (box27679_7_gram45_left.bind (run row27679Orientation.signs 32 0x75a353a7a387a37575a3a821a32121303210a17575a3827353412130321075baa397a387b793b5435471534197402130a89775635471827132719741754173417041)) = box27679_7_gram46_run0 := by decide +kernel

private def box27679_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram46_run0.bind (run row27679Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box27679_7_gram46_run32 : Option (Grid 12) := box27679_7_gram46_run32Rows.map Grid.ofRows
private theorem box27679_7_gram46_run32_eq : (box27679_7_gram46_run0.bind (run row27679Orientation.signs 1 0x75a3)) = box27679_7_gram46_run32 := by decide +kernel

private theorem box27679_7_gram46_run : box27679_7_gram45_left.bind (run row27679Orientation.signs 33 0x75a353a7a387a37575a3a821a32121303210a17575a3827353412130321075baa397a387b793b5435471534197402130a89775635471827132719741754173417041) = box27679_7_gram46_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x75a353a7a387a37575a3a821a32121303210a17575a3827353412130321075baa397a387b793b5435471534197402130a89775635471827132719741754173417041 box27679_7_gram46_run0_eq (box27679_7_gram46_run32_eq)

def box27679_7_gram46 : Tree 12 := .close 33 0x75a353a7a387a37575a3a821a32121303210a17575a3827353412130321075baa397a387b793b5435471534197402130a89775635471827132719741754173417041
private theorem box27679_7_gram46_checked : box27679_7_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram46_run (by decide +kernel)

private def box27679_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram45_right.bind (run row27679Orientation.signs 9 0xa387a897a397327098408073547173417041))).map Grid.toRows)
private def box27679_7_gram47_run0 : Option (Grid 12) := box27679_7_gram47_run0Rows.map Grid.ofRows
private theorem box27679_7_gram47_run0_eq : (box27679_7_gram45_right.bind (run row27679Orientation.signs 9 0xa387a897a397327098408073547173417041)) = box27679_7_gram47_run0 := by decide +kernel

private theorem box27679_7_gram47_run : box27679_7_gram45_right.bind (run row27679Orientation.signs 9 0xa387a897a397327098408073547173417041) = box27679_7_gram47_run0 :=
  box27679_7_gram47_run0_eq

private def box27679_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram47_run0 0 0 3 4 (141447404759906) false).map Grid.toRows)
private def box27679_7_gram47_left : Option (Grid 12) := box27679_7_gram47_leftRows.map Grid.ofRows
private theorem box27679_7_gram47_left_eq : splitChild? row27679Orientation.signs box27679_7_gram47_run0 0 0 3 4 (141447404759906) false = box27679_7_gram47_left := by decide +kernel

private def box27679_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram47_run0 0 0 3 4 (141447404759906) true).map Grid.toRows)
private def box27679_7_gram47_right : Option (Grid 12) := box27679_7_gram47_rightRows.map Grid.ofRows
private theorem box27679_7_gram47_right_eq : splitChild? row27679Orientation.signs box27679_7_gram47_run0 0 0 3 4 (141447404759906) true = box27679_7_gram47_right := by decide +kernel

private def box27679_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram47_left.bind (run row27679Orientation.signs 23 0x53a7a387a375a35475a3a4715471a821a3213270a387a17575a38273817321737563754173415341704154314031))).map Grid.toRows)
private def box27679_7_gram48_run0 : Option (Grid 12) := box27679_7_gram48_run0Rows.map Grid.ofRows
private theorem box27679_7_gram48_run0_eq : (box27679_7_gram47_left.bind (run row27679Orientation.signs 23 0x53a7a387a375a35475a3a4715471a821a3213270a387a17575a38273817321737563754173415341704154314031)) = box27679_7_gram48_run0 := by decide +kernel

private theorem box27679_7_gram48_run : box27679_7_gram47_left.bind (run row27679Orientation.signs 23 0x53a7a387a375a35475a3a4715471a821a3213270a387a17575a38273817321737563754173415341704154314031) = box27679_7_gram48_run0 :=
  box27679_7_gram48_run0_eq

def box27679_7_gram48 : Tree 12 := .close 23 0x53a7a387a375a35475a3a4715471a821a3213270a387a17575a38273817321737563754173415341704154314031
private theorem box27679_7_gram48_checked : box27679_7_gram48.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram48_run (by decide +kernel)

private def box27679_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram47_right.bind (run row27679Orientation.signs 25 0x53a7a38773a5a37575a3a371a85185a7a387a187a854a3548571a47184715471a821a175a17475a3a4738173217375637341))).map Grid.toRows)
private def box27679_7_gram49_run0 : Option (Grid 12) := box27679_7_gram49_run0Rows.map Grid.ofRows
private theorem box27679_7_gram49_run0_eq : (box27679_7_gram47_right.bind (run row27679Orientation.signs 25 0x53a7a38773a5a37575a3a371a85185a7a387a187a854a3548571a47184715471a821a175a17475a3a4738173217375637341)) = box27679_7_gram49_run0 := by decide +kernel

private theorem box27679_7_gram49_run : box27679_7_gram47_right.bind (run row27679Orientation.signs 25 0x53a7a38773a5a37575a3a371a85185a7a387a187a854a3548571a47184715471a821a175a17475a3a4738173217375637341) = box27679_7_gram49_run0 :=
  box27679_7_gram49_run0_eq

def box27679_7_gram49 : Tree 12 := .close 25 0x53a7a38773a5a37575a3a371a85185a7a387a187a854a3548571a47184715471a821a175a17475a3a4738173217375637341
private theorem box27679_7_gram49_checked : box27679_7_gram49.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram49_run (by decide +kernel)

def box27679_7_gram47 : Tree 12 := .split 9 0xa387a897a397327098408073547173417041 3 4 (141447404759906) box27679_7_gram48 box27679_7_gram49
private theorem box27679_7_gram47_checked : box27679_7_gram47.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram47_run box27679_7_gram47_left_eq box27679_7_gram47_right_eq box27679_7_gram48_checked box27679_7_gram49_checked

def box27679_7_gram45 : Tree 12 := .split 10 0x709198409740b384807391439043734170414031 1 7 (-109803539974405) box27679_7_gram46 box27679_7_gram47
private theorem box27679_7_gram45_checked : box27679_7_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram45_run box27679_7_gram45_left_eq box27679_7_gram45_right_eq box27679_7_gram46_checked box27679_7_gram47_checked

def box27679_7_gram41 : Tree 12 := .split 0 0x0 3 4 (136424638172670) box27679_7_gram42 box27679_7_gram45
private theorem box27679_7_gram41_checked : box27679_7_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram37_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram41_run box27679_7_gram41_left_eq box27679_7_gram41_right_eq box27679_7_gram42_checked box27679_7_gram45_checked

def box27679_7_gram37 : Tree 12 := .split 3 0x754154314031 1 7 (-119654310919030) box27679_7_gram38 box27679_7_gram41
theorem box27679_7_gram37_checked : box27679_7_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram37_run box27679_7_gram37_left_eq box27679_7_gram37_right_eq box27679_7_gram38_checked box27679_7_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box14.Bounds

/-! # Gram checks for row 18909 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_14_gram85_run : box18909_14_gram59_right.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram59_right :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram59_right

private def box18909_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram59_right 0 0 1 9 (57458644422568) false).map Grid.toRows)
private def box18909_14_gram85_left : Option (Grid 12) := box18909_14_gram85_leftRows.map Grid.ofRows
private theorem box18909_14_gram85_left_eq : splitChild? row18909Orientation.signs box18909_14_gram59_right 0 0 1 9 (57458644422568) false = box18909_14_gram85_left := by decide +kernel

private def box18909_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram59_right 0 0 1 9 (57458644422568) true).map Grid.toRows)
private def box18909_14_gram85_right : Option (Grid 12) := box18909_14_gram85_rightRows.map Grid.ofRows
private theorem box18909_14_gram85_right_eq : splitChild? row18909Orientation.signs box18909_14_gram59_right 0 0 1 9 (57458644422568) true = box18909_14_gram85_right := by decide +kernel

private def box18909_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram85_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_14_gram86_run0 : Option (Grid 12) := box18909_14_gram86_run0Rows.map Grid.ofRows
private theorem box18909_14_gram86_run0_eq : (box18909_14_gram85_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_14_gram86_run0 := by decide +kernel

private theorem box18909_14_gram86_run : box18909_14_gram85_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_14_gram86_run0 :=
  box18909_14_gram86_run0_eq

private def box18909_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram86_run0 0 0 3 9 (-83739135860529) false).map Grid.toRows)
private def box18909_14_gram86_left : Option (Grid 12) := box18909_14_gram86_leftRows.map Grid.ofRows
private theorem box18909_14_gram86_left_eq : splitChild? row18909Orientation.signs box18909_14_gram86_run0 0 0 3 9 (-83739135860529) false = box18909_14_gram86_left := by decide +kernel

private def box18909_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram86_run0 0 0 3 9 (-83739135860529) true).map Grid.toRows)
private def box18909_14_gram86_right : Option (Grid 12) := box18909_14_gram86_rightRows.map Grid.ofRows
private theorem box18909_14_gram86_right_eq : splitChild? row18909Orientation.signs box18909_14_gram86_run0 0 0 3 9 (-83739135860529) true = box18909_14_gram86_right := by decide +kernel

private def box18909_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram86_left.bind (run row18909Orientation.signs 8 0x63956152653265936390639771939031))).map Grid.toRows)
private def box18909_14_gram87_run0 : Option (Grid 12) := box18909_14_gram87_run0Rows.map Grid.ofRows
private theorem box18909_14_gram87_run0_eq : (box18909_14_gram86_left.bind (run row18909Orientation.signs 8 0x63956152653265936390639771939031)) = box18909_14_gram87_run0 := by decide +kernel

private theorem box18909_14_gram87_run : box18909_14_gram86_left.bind (run row18909Orientation.signs 8 0x63956152653265936390639771939031) = box18909_14_gram87_run0 :=
  box18909_14_gram87_run0_eq

private def box18909_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram87_run0 0 0 5 9 (54390830865356) false).map Grid.toRows)
private def box18909_14_gram87_left : Option (Grid 12) := box18909_14_gram87_leftRows.map Grid.ofRows
private theorem box18909_14_gram87_left_eq : splitChild? row18909Orientation.signs box18909_14_gram87_run0 0 0 5 9 (54390830865356) false = box18909_14_gram87_left := by decide +kernel

private def box18909_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram87_run0 0 0 5 9 (54390830865356) true).map Grid.toRows)
private def box18909_14_gram87_right : Option (Grid 12) := box18909_14_gram87_rightRows.map Grid.ofRows
private theorem box18909_14_gram87_right_eq : splitChild? row18909Orientation.signs box18909_14_gram87_run0 0 0 5 9 (54390830865356) true = box18909_14_gram87_right := by decide +kernel

private def box18909_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram87_left.bind (run row18909Orientation.signs 6 0x32106395a175759321535391))).map Grid.toRows)
private def box18909_14_gram88_run0 : Option (Grid 12) := box18909_14_gram88_run0Rows.map Grid.ofRows
private theorem box18909_14_gram88_run0_eq : (box18909_14_gram87_left.bind (run row18909Orientation.signs 6 0x32106395a175759321535391)) = box18909_14_gram88_run0 := by decide +kernel

private theorem box18909_14_gram88_run : box18909_14_gram87_left.bind (run row18909Orientation.signs 6 0x32106395a175759321535391) = box18909_14_gram88_run0 :=
  box18909_14_gram88_run0_eq

private def box18909_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram88_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram88_left : Option (Grid 12) := box18909_14_gram88_leftRows.map Grid.ofRows
private theorem box18909_14_gram88_left_eq : splitChild? row18909Orientation.signs box18909_14_gram88_run0 0 0 1 9 (43118503340639) false = box18909_14_gram88_left := by decide +kernel

private def box18909_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram88_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram88_right : Option (Grid 12) := box18909_14_gram88_rightRows.map Grid.ofRows
private theorem box18909_14_gram88_right_eq : splitChild? row18909Orientation.signs box18909_14_gram88_run0 0 0 1 9 (43118503340639) true = box18909_14_gram88_right := by decide +kernel

private def box18909_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram88_left.bind (run row18909Orientation.signs 32 0x21303210a1952153a971a195a97121303210a1952153a971a195a971854121303210a19521538143a971438021303210a195a97140515031502121303210619471932153549153914391))).map Grid.toRows)
private def box18909_14_gram89_run0 : Option (Grid 12) := box18909_14_gram89_run0Rows.map Grid.ofRows
private theorem box18909_14_gram89_run0_eq : (box18909_14_gram88_left.bind (run row18909Orientation.signs 32 0x21303210a1952153a971a195a97121303210a1952153a971a195a971854121303210a19521538143a971438021303210a195a97140515031502121303210619471932153549153914391)) = box18909_14_gram89_run0 := by decide +kernel

private def box18909_14_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram89_run0.bind (run row18909Orientation.signs 5 0x21303210a1952153a971))).map Grid.toRows)
private def box18909_14_gram89_run32 : Option (Grid 12) := box18909_14_gram89_run32Rows.map Grid.ofRows
private theorem box18909_14_gram89_run32_eq : (box18909_14_gram89_run0.bind (run row18909Orientation.signs 5 0x21303210a1952153a971)) = box18909_14_gram89_run32 := by decide +kernel

private theorem box18909_14_gram89_run : box18909_14_gram88_left.bind (run row18909Orientation.signs 37 0x21303210a1952153a971a195a97121303210a1952153a971a195a971854121303210a19521538143a971438021303210a195a97140515031502121303210619471932153549153914391) = box18909_14_gram89_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x21303210a1952153a971a195a97121303210a1952153a971a195a971854121303210a19521538143a971438021303210a195a97140515031502121303210619471932153549153914391 box18909_14_gram89_run0_eq (box18909_14_gram89_run32_eq)

private def box18909_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram89_run32 0 0 3 9 (-92899264794165) false).map Grid.toRows)
private def box18909_14_gram89_left : Option (Grid 12) := box18909_14_gram89_leftRows.map Grid.ofRows
private theorem box18909_14_gram89_left_eq : splitChild? row18909Orientation.signs box18909_14_gram89_run32 0 0 3 9 (-92899264794165) false = box18909_14_gram89_left := by decide +kernel

private def box18909_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram89_run32 0 0 3 9 (-92899264794165) true).map Grid.toRows)
private def box18909_14_gram89_right : Option (Grid 12) := box18909_14_gram89_rightRows.map Grid.ofRows
private theorem box18909_14_gram89_right_eq : splitChild? row18909Orientation.signs box18909_14_gram89_run32 0 0 3 9 (-92899264794165) true = box18909_14_gram89_right := by decide +kernel

private def box18909_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram89_left.bind (run row18909Orientation.signs 30 0xa198a8b698658653a69186ba85a9a8b686956395a19561956532a891a691a971a6718541984032106397619571939853215381436532539143919031))).map Grid.toRows)
private def box18909_14_gram90_run0 : Option (Grid 12) := box18909_14_gram90_run0Rows.map Grid.ofRows
private theorem box18909_14_gram90_run0_eq : (box18909_14_gram89_left.bind (run row18909Orientation.signs 30 0xa198a8b698658653a69186ba85a9a8b686956395a19561956532a891a691a971a6718541984032106397619571939853215381436532539143919031)) = box18909_14_gram90_run0 := by decide +kernel

private theorem box18909_14_gram90_run : box18909_14_gram89_left.bind (run row18909Orientation.signs 30 0xa198a8b698658653a69186ba85a9a8b686956395a19561956532a891a691a971a6718541984032106397619571939853215381436532539143919031) = box18909_14_gram90_run0 :=
  box18909_14_gram90_run0_eq

def box18909_14_gram90 : Tree 12 := .close 30 0xa198a8b698658653a69186ba85a9a8b686956395a19561956532a891a691a971a6718541984032106397619571939853215381436532539143919031
private theorem box18909_14_gram90_checked : box18909_14_gram90.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram90_run (by decide +kernel)

private def box18909_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram89_right.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b6a89598656093a073865365326032a691a391a971a671a071905150212130321086ba85a9a8b66395a195619598657093865321536532a891a691a97190515021984021303210639561957193a09398532153a0526532a391539190519031502121303210))).map Grid.toRows)
private def box18909_14_gram91_run0 : Option (Grid 12) := box18909_14_gram91_run0Rows.map Grid.ofRows
private theorem box18909_14_gram91_run0_eq : (box18909_14_gram89_right.bind (run row18909Orientation.signs 32 0xa680a86086baa6b8a8b6a89598656093a073865365326032a691a391a971a671a071905150212130321086ba85a9a8b66395a195619598657093865321536532a891a691a97190515021984021303210639561957193a09398532153a0526532a391539190519031502121303210)) = box18909_14_gram91_run0 := by decide +kernel

private def box18909_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram91_run0.bind (run row18909Orientation.signs 23 0xa680a86086baa6b8a8b6a89598656093a073865365326032a691a391a971a671a071905150212130321086ba85a9))).map Grid.toRows)
private def box18909_14_gram91_run32 : Option (Grid 12) := box18909_14_gram91_run32Rows.map Grid.ofRows
private theorem box18909_14_gram91_run32_eq : (box18909_14_gram91_run0.bind (run row18909Orientation.signs 23 0xa680a86086baa6b8a8b6a89598656093a073865365326032a691a391a971a671a071905150212130321086ba85a9)) = box18909_14_gram91_run32 := by decide +kernel

private theorem box18909_14_gram91_run : box18909_14_gram89_right.bind (run row18909Orientation.signs 55 0xa680a86086baa6b8a8b6a89598656093a073865365326032a691a391a971a671a071905150212130321086ba85a9a8b66395a195619598657093865321536532a891a691a97190515021984021303210639561957193a09398532153a0526532a391539190519031502121303210) = box18909_14_gram91_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0xa680a86086baa6b8a8b6a89598656093a073865365326032a691a391a971a671a071905150212130321086ba85a9a8b66395a195619598657093865321536532a891a691a97190515021984021303210639561957193a09398532153a0526532a391539190519031502121303210 box18909_14_gram91_run0_eq (box18909_14_gram91_run32_eq)

def box18909_14_gram91 : Tree 12 := .close 55 0xa680a86086baa6b8a8b6a89598656093a073865365326032a691a391a971a671a071905150212130321086ba85a9a8b66395a195619598657093865321536532a891a691a97190515021984021303210639561957193a09398532153a0526532a391539190519031502121303210
private theorem box18909_14_gram91_checked : box18909_14_gram91.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram91_run (by decide +kernel)

def box18909_14_gram89 : Tree 12 := .split 37 0x21303210a1952153a971a195a97121303210a1952153a971a195a971854121303210a19521538143a971438021303210a195a97140515031502121303210619471932153549153914391 3 9 (-92899264794165) box18909_14_gram90 box18909_14_gram91
private theorem box18909_14_gram89_checked : box18909_14_gram89.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram89_run box18909_14_gram89_left_eq box18909_14_gram89_right_eq box18909_14_gram90_checked box18909_14_gram91_checked

private def box18909_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram88_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391))).map Grid.toRows)
private def box18909_14_gram92_run0 : Option (Grid 12) := box18909_14_gram92_run0Rows.map Grid.ofRows
private theorem box18909_14_gram92_run0_eq : (box18909_14_gram88_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391)) = box18909_14_gram92_run0 := by decide +kernel

private theorem box18909_14_gram92_run : box18909_14_gram88_right.bind (run row18909Orientation.signs 10 0x3120219661956194645392536532549153914391) = box18909_14_gram92_run0 :=
  box18909_14_gram92_run0_eq

def box18909_14_gram92 : Tree 12 := .close 10 0x3120219661956194645392536532549153914391
private theorem box18909_14_gram92_checked : box18909_14_gram92.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram92_run (by decide +kernel)

def box18909_14_gram88 : Tree 12 := .split 6 0x32106395a175759321535391 1 9 (43118503340639) box18909_14_gram89 box18909_14_gram92
private theorem box18909_14_gram88_checked : box18909_14_gram88.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram88_run box18909_14_gram88_left_eq box18909_14_gram88_right_eq box18909_14_gram89_checked box18909_14_gram92_checked

private def box18909_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram87_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a195a971a195a971a195))).map Grid.toRows)
private def box18909_14_gram93_run0 : Option (Grid 12) := box18909_14_gram93_run0Rows.map Grid.ofRows
private theorem box18909_14_gram93_run0_eq : (box18909_14_gram87_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a195a971a195a971a195)) = box18909_14_gram93_run0 := by decide +kernel

private theorem box18909_14_gram93_run : box18909_14_gram87_right.bind (run row18909Orientation.signs 9 0xa195a971a195a971a195a971a195a971a195) = box18909_14_gram93_run0 :=
  box18909_14_gram93_run0_eq

private def box18909_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram93_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram93_left : Option (Grid 12) := box18909_14_gram93_leftRows.map Grid.ofRows
private theorem box18909_14_gram93_left_eq : splitChild? row18909Orientation.signs box18909_14_gram93_run0 0 0 1 9 (43118503340639) false = box18909_14_gram93_left := by decide +kernel

private def box18909_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram93_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram93_right : Option (Grid 12) := box18909_14_gram93_rightRows.map Grid.ofRows
private theorem box18909_14_gram93_right_eq : splitChild? row18909Orientation.signs box18909_14_gram93_run0 0 0 1 9 (43118503340639) true = box18909_14_gram93_right := by decide +kernel

private def box18909_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram93_left.bind (run row18909Orientation.signs 32 0xa1954296649592536472653272a17691a291a9714231213032104296a19561957293925321536472653272a17691a291a971925142312130321042966395a195729392532153814364917291a9719251438021303210a1956195215365327491405150312130321071932153549153914391))).map Grid.toRows)
private def box18909_14_gram94_run0 : Option (Grid 12) := box18909_14_gram94_run0Rows.map Grid.ofRows
private theorem box18909_14_gram94_run0_eq : (box18909_14_gram93_left.bind (run row18909Orientation.signs 32 0xa1954296649592536472653272a17691a291a9714231213032104296a19561957293925321536472653272a17691a291a971925142312130321042966395a195729392532153814364917291a9719251438021303210a1956195215365327491405150312130321071932153549153914391)) = box18909_14_gram94_run0 := by decide +kernel

private def box18909_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram94_run0.bind (run row18909Orientation.signs 25 0xa1954296649592536472653272a17691a291a9714231213032104296a19561957293925321536472653272a17691a291a971))).map Grid.toRows)
private def box18909_14_gram94_run32 : Option (Grid 12) := box18909_14_gram94_run32Rows.map Grid.ofRows
private theorem box18909_14_gram94_run32_eq : (box18909_14_gram94_run0.bind (run row18909Orientation.signs 25 0xa1954296649592536472653272a17691a291a9714231213032104296a19561957293925321536472653272a17691a291a971)) = box18909_14_gram94_run32 := by decide +kernel

private theorem box18909_14_gram94_run : box18909_14_gram93_left.bind (run row18909Orientation.signs 57 0xa1954296649592536472653272a17691a291a9714231213032104296a19561957293925321536472653272a17691a291a971925142312130321042966395a195729392532153814364917291a9719251438021303210a1956195215365327491405150312130321071932153549153914391) = box18909_14_gram94_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0xa1954296649592536472653272a17691a291a9714231213032104296a19561957293925321536472653272a17691a291a971925142312130321042966395a195729392532153814364917291a9719251438021303210a1956195215365327491405150312130321071932153549153914391 box18909_14_gram94_run0_eq (box18909_14_gram94_run32_eq)

private def box18909_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram94_run32 0 0 3 9 (-92899264794165) false).map Grid.toRows)
private def box18909_14_gram94_left : Option (Grid 12) := box18909_14_gram94_leftRows.map Grid.ofRows
private theorem box18909_14_gram94_left_eq : splitChild? row18909Orientation.signs box18909_14_gram94_run32 0 0 3 9 (-92899264794165) false = box18909_14_gram94_left := by decide +kernel

private def box18909_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram94_run32 0 0 3 9 (-92899264794165) true).map Grid.toRows)
private def box18909_14_gram94_right : Option (Grid 12) := box18909_14_gram94_rightRows.map Grid.ofRows
private theorem box18909_14_gram94_right_eq : splitChild? row18909Orientation.signs box18909_14_gram94_run32 0 0 3 9 (-92899264794165) true = box18909_14_gram94_right := by decide +kernel

private def box18909_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram94_left.bind (run row18909Orientation.signs 32 0x958385639853986292518231213086ba85a9a8b682b66395b2658653925321536532a891a691a971854132106397b5a66395619571939853215381436532a691539143918541))).map Grid.toRows)
private def box18909_14_gram95_run0 : Option (Grid 12) := box18909_14_gram95_run0Rows.map Grid.ofRows
private theorem box18909_14_gram95_run0_eq : (box18909_14_gram94_left.bind (run row18909Orientation.signs 32 0x958385639853986292518231213086ba85a9a8b682b66395b2658653925321536532a891a691a971854132106397b5a66395619571939853215381436532a691539143918541)) = box18909_14_gram95_run0 := by decide +kernel

private def box18909_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram95_run0.bind (run row18909Orientation.signs 3 0x958385639853))).map Grid.toRows)
private def box18909_14_gram95_run32 : Option (Grid 12) := box18909_14_gram95_run32Rows.map Grid.ofRows
private theorem box18909_14_gram95_run32_eq : (box18909_14_gram95_run0.bind (run row18909Orientation.signs 3 0x958385639853)) = box18909_14_gram95_run32 := by decide +kernel

private theorem box18909_14_gram95_run : box18909_14_gram94_left.bind (run row18909Orientation.signs 35 0x958385639853986292518231213086ba85a9a8b682b66395b2658653925321536532a891a691a971854132106397b5a66395619571939853215381436532a691539143918541) = box18909_14_gram95_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x958385639853986292518231213086ba85a9a8b682b66395b2658653925321536532a891a691a971854132106397b5a66395619571939853215381436532a691539143918541 box18909_14_gram95_run0_eq (box18909_14_gram95_run32_eq)

def box18909_14_gram95 : Tree 12 := .close 35 0x958385639853986292518231213086ba85a9a8b682b66395b2658653925321536532a891a691a971854132106397b5a66395619571939853215381436532a691539143918541
private theorem box18909_14_gram95_checked : box18909_14_gram95.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram94_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram95_run (by decide +kernel)

private def box18909_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram94_right.bind (run row18909Orientation.signs 32 0x958385638653639298626532925185419231823153212130321086ba85a9a8b682b6b265219398538653814363926532a891a691a9719251854192314321984021303210719321939853814361925391925190518541923190314321502121303210))).map Grid.toRows)
private def box18909_14_gram96_run0 : Option (Grid 12) := box18909_14_gram96_run0Rows.map Grid.ofRows
private theorem box18909_14_gram96_run0_eq : (box18909_14_gram94_right.bind (run row18909Orientation.signs 32 0x958385638653639298626532925185419231823153212130321086ba85a9a8b682b6b265219398538653814363926532a891a691a9719251854192314321984021303210719321939853814361925391925190518541923190314321502121303210)) = box18909_14_gram96_run0 := by decide +kernel

private def box18909_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram96_run0.bind (run row18909Orientation.signs 17 0x958385638653639298626532925185419231823153212130321086ba85a9a8b682b6))).map Grid.toRows)
private def box18909_14_gram96_run32 : Option (Grid 12) := box18909_14_gram96_run32Rows.map Grid.ofRows
private theorem box18909_14_gram96_run32_eq : (box18909_14_gram96_run0.bind (run row18909Orientation.signs 17 0x958385638653639298626532925185419231823153212130321086ba85a9a8b682b6)) = box18909_14_gram96_run32 := by decide +kernel

private theorem box18909_14_gram96_run : box18909_14_gram94_right.bind (run row18909Orientation.signs 49 0x958385638653639298626532925185419231823153212130321086ba85a9a8b682b6b265219398538653814363926532a891a691a9719251854192314321984021303210719321939853814361925391925190518541923190314321502121303210) = box18909_14_gram96_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x958385638653639298626532925185419231823153212130321086ba85a9a8b682b6b265219398538653814363926532a891a691a9719251854192314321984021303210719321939853814361925391925190518541923190314321502121303210 box18909_14_gram96_run0_eq (box18909_14_gram96_run32_eq)

def box18909_14_gram96 : Tree 12 := .close 49 0x958385638653639298626532925185419231823153212130321086ba85a9a8b682b6b265219398538653814363926532a891a691a9719251854192314321984021303210719321939853814361925391925190518541923190314321502121303210
private theorem box18909_14_gram96_checked : box18909_14_gram96.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram94_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram96_run (by decide +kernel)

def box18909_14_gram94 : Tree 12 := .split 57 0xa1954296649592536472653272a17691a291a9714231213032104296a19561957293925321536472653272a17691a291a971925142312130321042966395a195729392532153814364917291a9719251438021303210a1956195215365327491405150312130321071932153549153914391 3 9 (-92899264794165) box18909_14_gram95 box18909_14_gram96
private theorem box18909_14_gram94_checked : box18909_14_gram94.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram94_run box18909_14_gram94_left_eq box18909_14_gram94_right_eq box18909_14_gram95_checked box18909_14_gram96_checked

private def box18909_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram93_right.bind (run row18909Orientation.signs 32 0x926192512130321021966195619492536472653272a17691749163917291a2519251425121303210429621966395a195619561947193645392536532549153914391a9719251))).map Grid.toRows)
private def box18909_14_gram97_run0 : Option (Grid 12) := box18909_14_gram97_run0Rows.map Grid.ofRows
private theorem box18909_14_gram97_run0_eq : (box18909_14_gram93_right.bind (run row18909Orientation.signs 32 0x926192512130321021966195619492536472653272a17691749163917291a2519251425121303210429621966395a195619561947193645392536532549153914391a9719251)) = box18909_14_gram97_run0 := by decide +kernel

private def box18909_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram97_run0.bind (run row18909Orientation.signs 3 0x926192512130))).map Grid.toRows)
private def box18909_14_gram97_run32 : Option (Grid 12) := box18909_14_gram97_run32Rows.map Grid.ofRows
private theorem box18909_14_gram97_run32_eq : (box18909_14_gram97_run0.bind (run row18909Orientation.signs 3 0x926192512130)) = box18909_14_gram97_run32 := by decide +kernel

private theorem box18909_14_gram97_run : box18909_14_gram93_right.bind (run row18909Orientation.signs 35 0x926192512130321021966195619492536472653272a17691749163917291a2519251425121303210429621966395a195619561947193645392536532549153914391a9719251) = box18909_14_gram97_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0x926192512130321021966195619492536472653272a17691749163917291a2519251425121303210429621966395a195619561947193645392536532549153914391a9719251 box18909_14_gram97_run0_eq (box18909_14_gram97_run32_eq)

def box18909_14_gram97 : Tree 12 := .close 35 0x926192512130321021966195619492536472653272a17691749163917291a2519251425121303210429621966395a195619561947193645392536532549153914391a9719251
private theorem box18909_14_gram97_checked : box18909_14_gram97.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram97_run (by decide +kernel)

def box18909_14_gram93 : Tree 12 := .split 9 0xa195a971a195a971a195a971a195a971a195 1 9 (43118503340639) box18909_14_gram94 box18909_14_gram97
private theorem box18909_14_gram93_checked : box18909_14_gram93.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram87_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram93_run box18909_14_gram93_left_eq box18909_14_gram93_right_eq box18909_14_gram94_checked box18909_14_gram97_checked

def box18909_14_gram87 : Tree 12 := .split 8 0x63956152653265936390639771939031 5 9 (54390830865356) box18909_14_gram88 box18909_14_gram93
private theorem box18909_14_gram87_checked : box18909_14_gram87.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram87_run box18909_14_gram87_left_eq box18909_14_gram87_right_eq box18909_14_gram88_checked box18909_14_gram93_checked

private def box18909_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram86_right.bind (run row18909Orientation.signs 4 0x9253215353919031))).map Grid.toRows)
private def box18909_14_gram98_run0 : Option (Grid 12) := box18909_14_gram98_run0Rows.map Grid.ofRows
private theorem box18909_14_gram98_run0_eq : (box18909_14_gram86_right.bind (run row18909Orientation.signs 4 0x9253215353919031)) = box18909_14_gram98_run0 := by decide +kernel

private theorem box18909_14_gram98_run : box18909_14_gram86_right.bind (run row18909Orientation.signs 4 0x9253215353919031) = box18909_14_gram98_run0 :=
  box18909_14_gram98_run0_eq

private def box18909_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram98_run0 0 0 5 9 (54390830865356) false).map Grid.toRows)
private def box18909_14_gram98_left : Option (Grid 12) := box18909_14_gram98_leftRows.map Grid.ofRows
private theorem box18909_14_gram98_left_eq : splitChild? row18909Orientation.signs box18909_14_gram98_run0 0 0 5 9 (54390830865356) false = box18909_14_gram98_left := by decide +kernel

private def box18909_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram98_run0 0 0 5 9 (54390830865356) true).map Grid.toRows)
private def box18909_14_gram98_right : Option (Grid 12) := box18909_14_gram98_rightRows.map Grid.ofRows
private theorem box18909_14_gram98_right_eq : splitChild? row18909Orientation.signs box18909_14_gram98_run0 0 0 5 9 (54390830865356) true = box18909_14_gram98_right := by decide +kernel

private def box18909_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram98_left.bind (run row18909Orientation.signs 15 0x615265322130321065936392639092532153605253919051502121303210))).map Grid.toRows)
private def box18909_14_gram99_run0 : Option (Grid 12) := box18909_14_gram99_run0Rows.map Grid.ofRows
private theorem box18909_14_gram99_run0_eq : (box18909_14_gram98_left.bind (run row18909Orientation.signs 15 0x615265322130321065936392639092532153605253919051502121303210)) = box18909_14_gram99_run0 := by decide +kernel

private theorem box18909_14_gram99_run : box18909_14_gram98_left.bind (run row18909Orientation.signs 15 0x615265322130321065936392639092532153605253919051502121303210) = box18909_14_gram99_run0 :=
  box18909_14_gram99_run0_eq

private def box18909_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram99_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram99_left : Option (Grid 12) := box18909_14_gram99_leftRows.map Grid.ofRows
private theorem box18909_14_gram99_left_eq : splitChild? row18909Orientation.signs box18909_14_gram99_run0 0 0 1 9 (43118503340639) false = box18909_14_gram99_left := by decide +kernel

private def box18909_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram99_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram99_right : Option (Grid 12) := box18909_14_gram99_rightRows.map Grid.ofRows
private theorem box18909_14_gram99_right_eq : splitChild? row18909Orientation.signs box18909_14_gram99_run0 0 0 1 9 (43118503340639) true = box18909_14_gram99_right := by decide +kernel

private def box18909_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram99_left.bind (run row18909Orientation.signs 32 0x928686958295859392839853986285328541923182315421428021303210829642969286985386532153853281329231823121303210829686532153814363926472653276917291925142519231438098408540213032107293985321539051405185419231503150212130321061947193215381437491549153914391))).map Grid.toRows)
private def box18909_14_gram100_run0 : Option (Grid 12) := box18909_14_gram100_run0Rows.map Grid.ofRows
private theorem box18909_14_gram100_run0_eq : (box18909_14_gram99_left.bind (run row18909Orientation.signs 32 0x928686958295859392839853986285328541923182315421428021303210829642969286985386532153853281329231823121303210829686532153814363926472653276917291925142519231438098408540213032107293985321539051405185419231503150212130321061947193215381437491549153914391)) = box18909_14_gram100_run0 := by decide +kernel

private def box18909_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram100_run0.bind (run row18909Orientation.signs 31 0x9286869582958593928398539862853285419231823154214280213032108296429692869853865321538532813292318231213032108296865321538143))).map Grid.toRows)
private def box18909_14_gram100_run32 : Option (Grid 12) := box18909_14_gram100_run32Rows.map Grid.ofRows
private theorem box18909_14_gram100_run32_eq : (box18909_14_gram100_run0.bind (run row18909Orientation.signs 31 0x9286869582958593928398539862853285419231823154214280213032108296429692869853865321538532813292318231213032108296865321538143)) = box18909_14_gram100_run32 := by decide +kernel

private theorem box18909_14_gram100_run : box18909_14_gram99_left.bind (run row18909Orientation.signs 63 0x928686958295859392839853986285328541923182315421428021303210829642969286985386532153853281329231823121303210829686532153814363926472653276917291925142519231438098408540213032107293985321539051405185419231503150212130321061947193215381437491549153914391) = box18909_14_gram100_run32 :=
  run_from_eq row18909Orientation.signs 32 31 0x928686958295859392839853986285328541923182315421428021303210829642969286985386532153853281329231823121303210829686532153814363926472653276917291925142519231438098408540213032107293985321539051405185419231503150212130321061947193215381437491549153914391 box18909_14_gram100_run0_eq (box18909_14_gram100_run32_eq)

def box18909_14_gram100 : Tree 12 := .close 63 0x928686958295859392839853986285328541923182315421428021303210829642969286985386532153853281329231823121303210829686532153814363926472653276917291925142519231438098408540213032107293985321539051405185419231503150212130321061947193215381437491549153914391
private theorem box18909_14_gram100_checked : box18909_14_gram100.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram99_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram100_run (by decide +kernel)

private def box18909_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram99_right.bind (run row18909Orientation.signs 20 0x21966194645392536152653221303210219663954395619561946453925365325491539143913210))).map Grid.toRows)
private def box18909_14_gram101_run0 : Option (Grid 12) := box18909_14_gram101_run0Rows.map Grid.ofRows
private theorem box18909_14_gram101_run0_eq : (box18909_14_gram99_right.bind (run row18909Orientation.signs 20 0x21966194645392536152653221303210219663954395619561946453925365325491539143913210)) = box18909_14_gram101_run0 := by decide +kernel

private theorem box18909_14_gram101_run : box18909_14_gram99_right.bind (run row18909Orientation.signs 20 0x21966194645392536152653221303210219663954395619561946453925365325491539143913210) = box18909_14_gram101_run0 :=
  box18909_14_gram101_run0_eq

def box18909_14_gram101 : Tree 12 := .close 20 0x21966194645392536152653221303210219663954395619561946453925365325491539143913210
private theorem box18909_14_gram101_checked : box18909_14_gram101.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram101_run (by decide +kernel)

def box18909_14_gram99 : Tree 12 := .split 15 0x615265322130321065936392639092532153605253919051502121303210 1 9 (43118503340639) box18909_14_gram100 box18909_14_gram101
private theorem box18909_14_gram99_checked : box18909_14_gram99.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram99_run box18909_14_gram99_left_eq box18909_14_gram99_right_eq box18909_14_gram100_checked box18909_14_gram101_checked

private def box18909_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram98_right.bind (run row18909Orientation.signs 32 0x729392532153925132106195215365322130321021532130321021533210213032102153438021303210769321536392615265329251213032106395659392532153539172919251639021303210))).map Grid.toRows)
private def box18909_14_gram102_run0 : Option (Grid 12) := box18909_14_gram102_run0Rows.map Grid.ofRows
private theorem box18909_14_gram102_run0_eq : (box18909_14_gram98_right.bind (run row18909Orientation.signs 32 0x729392532153925132106195215365322130321021532130321021533210213032102153438021303210769321536392615265329251213032106395659392532153539172919251639021303210)) = box18909_14_gram102_run0 := by decide +kernel

private def box18909_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram102_run0.bind (run row18909Orientation.signs 7 0x7293925321539251321061952153))).map Grid.toRows)
private def box18909_14_gram102_run32 : Option (Grid 12) := box18909_14_gram102_run32Rows.map Grid.ofRows
private theorem box18909_14_gram102_run32_eq : (box18909_14_gram102_run0.bind (run row18909Orientation.signs 7 0x7293925321539251321061952153)) = box18909_14_gram102_run32 := by decide +kernel

private theorem box18909_14_gram102_run : box18909_14_gram98_right.bind (run row18909Orientation.signs 39 0x729392532153925132106195215365322130321021532130321021533210213032102153438021303210769321536392615265329251213032106395659392532153539172919251639021303210) = box18909_14_gram102_run32 :=
  run_from_eq row18909Orientation.signs 32 7 0x729392532153925132106195215365322130321021532130321021533210213032102153438021303210769321536392615265329251213032106395659392532153539172919251639021303210 box18909_14_gram102_run0_eq (box18909_14_gram102_run32_eq)

private def box18909_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram102_run32 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram102_left : Option (Grid 12) := box18909_14_gram102_leftRows.map Grid.ofRows
private theorem box18909_14_gram102_left_eq : splitChild? row18909Orientation.signs box18909_14_gram102_run32 0 0 1 9 (43118503340639) false = box18909_14_gram102_left := by decide +kernel

private def box18909_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram102_run32 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram102_right : Option (Grid 12) := box18909_14_gram102_rightRows.map Grid.ofRows
private theorem box18909_14_gram102_right_eq : splitChild? row18909Orientation.signs box18909_14_gram102_run32 0 0 1 9 (43118503340639) true = box18909_14_gram102_right := by decide +kernel

private def box18909_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram102_left.bind (run row18909Orientation.signs 32 0x865385926392986295328532653253913291925186319231823163215321213032108296219561949853865385438143619264726372853291327691749172913291925142519231532143218230213032104296649371932193639254915391329192519231))).map Grid.toRows)
private def box18909_14_gram103_run0 : Option (Grid 12) := box18909_14_gram103_run0Rows.map Grid.ofRows
private theorem box18909_14_gram103_run0_eq : (box18909_14_gram102_left.bind (run row18909Orientation.signs 32 0x865385926392986295328532653253913291925186319231823163215321213032108296219561949853865385438143619264726372853291327691749172913291925142519231532143218230213032104296649371932193639254915391329192519231)) = box18909_14_gram103_run0 := by decide +kernel

private def box18909_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram103_run0.bind (run row18909Orientation.signs 19 0x8653859263929862953285326532539132919251863192318231632153212130321082962195))).map Grid.toRows)
private def box18909_14_gram103_run32 : Option (Grid 12) := box18909_14_gram103_run32Rows.map Grid.ofRows
private theorem box18909_14_gram103_run32_eq : (box18909_14_gram103_run0.bind (run row18909Orientation.signs 19 0x8653859263929862953285326532539132919251863192318231632153212130321082962195)) = box18909_14_gram103_run32 := by decide +kernel

private theorem box18909_14_gram103_run : box18909_14_gram102_left.bind (run row18909Orientation.signs 51 0x865385926392986295328532653253913291925186319231823163215321213032108296219561949853865385438143619264726372853291327691749172913291925142519231532143218230213032104296649371932193639254915391329192519231) = box18909_14_gram103_run32 :=
  run_from_eq row18909Orientation.signs 32 19 0x865385926392986295328532653253913291925186319231823163215321213032108296219561949853865385438143619264726372853291327691749172913291925142519231532143218230213032104296649371932193639254915391329192519231 box18909_14_gram103_run0_eq (box18909_14_gram103_run32_eq)

def box18909_14_gram103 : Tree 12 := .close 51 0x865385926392986295328532653253913291925186319231823163215321213032108296219561949853865385438143619264726372853291327691749172913291925142519231532143218230213032104296649371932193639254915391329192519231
private theorem box18909_14_gram103_checked : box18909_14_gram103.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram103_run (by decide +kernel)

private def box18909_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram102_right.bind (run row18909Orientation.signs 19 0x9162913292619231213032102196619464536392619261726532769154915391439192512130))).map Grid.toRows)
private def box18909_14_gram104_run0 : Option (Grid 12) := box18909_14_gram104_run0Rows.map Grid.ofRows
private theorem box18909_14_gram104_run0_eq : (box18909_14_gram102_right.bind (run row18909Orientation.signs 19 0x9162913292619231213032102196619464536392619261726532769154915391439192512130)) = box18909_14_gram104_run0 := by decide +kernel

private theorem box18909_14_gram104_run : box18909_14_gram102_right.bind (run row18909Orientation.signs 19 0x9162913292619231213032102196619464536392619261726532769154915391439192512130) = box18909_14_gram104_run0 :=
  box18909_14_gram104_run0_eq

def box18909_14_gram104 : Tree 12 := .close 19 0x9162913292619231213032102196619464536392619261726532769154915391439192512130
private theorem box18909_14_gram104_checked : box18909_14_gram104.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram104_run (by decide +kernel)

def box18909_14_gram102 : Tree 12 := .split 39 0x729392532153925132106195215365322130321021532130321021533210213032102153438021303210769321536392615265329251213032106395659392532153539172919251639021303210 1 9 (43118503340639) box18909_14_gram103 box18909_14_gram104
private theorem box18909_14_gram102_checked : box18909_14_gram102.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram102_run box18909_14_gram102_left_eq box18909_14_gram102_right_eq box18909_14_gram103_checked box18909_14_gram104_checked

def box18909_14_gram98 : Tree 12 := .split 4 0x9253215353919031 5 9 (54390830865356) box18909_14_gram99 box18909_14_gram102
private theorem box18909_14_gram98_checked : box18909_14_gram98.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram98_run box18909_14_gram98_left_eq box18909_14_gram98_right_eq box18909_14_gram99_checked box18909_14_gram102_checked

def box18909_14_gram86 : Tree 12 := .split 1 0x9051 3 9 (-83739135860529) box18909_14_gram87 box18909_14_gram98
private theorem box18909_14_gram86_checked : box18909_14_gram86.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram86_run box18909_14_gram86_left_eq box18909_14_gram86_right_eq box18909_14_gram87_checked box18909_14_gram98_checked

private def box18909_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram85_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_14_gram105_run0 : Option (Grid 12) := box18909_14_gram105_run0Rows.map Grid.ofRows
private theorem box18909_14_gram105_run0_eq : (box18909_14_gram85_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_14_gram105_run0 := by decide +kernel

private theorem box18909_14_gram105_run : box18909_14_gram85_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_14_gram105_run0 :=
  box18909_14_gram105_run0_eq

private def box18909_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram105_run0 0 0 3 9 (-83739135860529) false).map Grid.toRows)
private def box18909_14_gram105_left : Option (Grid 12) := box18909_14_gram105_leftRows.map Grid.ofRows
private theorem box18909_14_gram105_left_eq : splitChild? row18909Orientation.signs box18909_14_gram105_run0 0 0 3 9 (-83739135860529) false = box18909_14_gram105_left := by decide +kernel

private def box18909_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram105_run0 0 0 3 9 (-83739135860529) true).map Grid.toRows)
private def box18909_14_gram105_right : Option (Grid 12) := box18909_14_gram105_rightRows.map Grid.ofRows
private theorem box18909_14_gram105_right_eq : splitChild? row18909Orientation.signs box18909_14_gram105_run0 0 0 3 9 (-83739135860529) true = box18909_14_gram105_right := by decide +kernel

private def box18909_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram105_left.bind (run row18909Orientation.signs 31 0x6532659163212130321021966395619561946453925361526532639121303210639561946453215365326390213032106397659321535391439190316390))).map Grid.toRows)
private def box18909_14_gram106_run0 : Option (Grid 12) := box18909_14_gram106_run0Rows.map Grid.ofRows
private theorem box18909_14_gram106_run0_eq : (box18909_14_gram105_left.bind (run row18909Orientation.signs 31 0x6532659163212130321021966395619561946453925361526532639121303210639561946453215365326390213032106397659321535391439190316390)) = box18909_14_gram106_run0 := by decide +kernel

private theorem box18909_14_gram106_run : box18909_14_gram105_left.bind (run row18909Orientation.signs 31 0x6532659163212130321021966395619561946453925361526532639121303210639561946453215365326390213032106397659321535391439190316390) = box18909_14_gram106_run0 :=
  box18909_14_gram106_run0_eq

def box18909_14_gram106 : Tree 12 := .close 31 0x6532659163212130321021966395619561946453925361526532639121303210639561946453215365326390213032106397659321535391439190316390
private theorem box18909_14_gram106_checked : box18909_14_gram106.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram106_run (by decide +kernel)

private def box18909_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram105_right.bind (run row18909Orientation.signs 3 0x215353914391))).map Grid.toRows)
private def box18909_14_gram107_run0 : Option (Grid 12) := box18909_14_gram107_run0Rows.map Grid.ofRows
private theorem box18909_14_gram107_run0_eq : (box18909_14_gram105_right.bind (run row18909Orientation.signs 3 0x215353914391)) = box18909_14_gram107_run0 := by decide +kernel

private theorem box18909_14_gram107_run : box18909_14_gram105_right.bind (run row18909Orientation.signs 3 0x215353914391) = box18909_14_gram107_run0 :=
  box18909_14_gram107_run0_eq

private def box18909_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram107_run0 0 0 5 9 (54390830865356) false).map Grid.toRows)
private def box18909_14_gram107_left : Option (Grid 12) := box18909_14_gram107_leftRows.map Grid.ofRows
private theorem box18909_14_gram107_left_eq : splitChild? row18909Orientation.signs box18909_14_gram107_run0 0 0 5 9 (54390830865356) false = box18909_14_gram107_left := by decide +kernel

private def box18909_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram107_run0 0 0 5 9 (54390830865356) true).map Grid.toRows)
private def box18909_14_gram107_right : Option (Grid 12) := box18909_14_gram107_rightRows.map Grid.ofRows
private theorem box18909_14_gram107_right_eq : splitChild? row18909Orientation.signs box18909_14_gram107_run0 0 0 5 9 (54390830865356) true = box18909_14_gram107_right := by decide +kernel

private def box18909_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram107_left.bind (run row18909Orientation.signs 24 0x926192312130321021966195619464536152653263916194649363926390925360525031321065932153549153916390))).map Grid.toRows)
private def box18909_14_gram108_run0 : Option (Grid 12) := box18909_14_gram108_run0Rows.map Grid.ofRows
private theorem box18909_14_gram108_run0_eq : (box18909_14_gram107_left.bind (run row18909Orientation.signs 24 0x926192312130321021966195619464536152653263916194649363926390925360525031321065932153549153916390)) = box18909_14_gram108_run0 := by decide +kernel

private theorem box18909_14_gram108_run : box18909_14_gram107_left.bind (run row18909Orientation.signs 24 0x926192312130321021966195619464536152653263916194649363926390925360525031321065932153549153916390) = box18909_14_gram108_run0 :=
  box18909_14_gram108_run0_eq

def box18909_14_gram108 : Tree 12 := .close 24 0x926192312130321021966195619464536152653263916194649363926390925360525031321065932153549153916390
private theorem box18909_14_gram108_checked : box18909_14_gram108.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram108_run (by decide +kernel)

private def box18909_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram107_right.bind (run row18909Orientation.signs 5 0x60525021639021303210))).map Grid.toRows)
private def box18909_14_gram109_run0 : Option (Grid 12) := box18909_14_gram109_run0Rows.map Grid.ofRows
private theorem box18909_14_gram109_run0_eq : (box18909_14_gram107_right.bind (run row18909Orientation.signs 5 0x60525021639021303210)) = box18909_14_gram109_run0 := by decide +kernel

private theorem box18909_14_gram109_run : box18909_14_gram107_right.bind (run row18909Orientation.signs 5 0x60525021639021303210) = box18909_14_gram109_run0 :=
  box18909_14_gram109_run0_eq

private def box18909_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram109_run0 0 0 1 9 (71798785504497) false).map Grid.toRows)
private def box18909_14_gram109_left : Option (Grid 12) := box18909_14_gram109_leftRows.map Grid.ofRows
private theorem box18909_14_gram109_left_eq : splitChild? row18909Orientation.signs box18909_14_gram109_run0 0 0 1 9 (71798785504497) false = box18909_14_gram109_left := by decide +kernel

private def box18909_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram109_run0 0 0 1 9 (71798785504497) true).map Grid.toRows)
private def box18909_14_gram109_right : Option (Grid 12) := box18909_14_gram109_rightRows.map Grid.ofRows
private theorem box18909_14_gram109_right_eq : splitChild? row18909Orientation.signs box18909_14_gram109_run0 0 0 1 9 (71798785504497) true = box18909_14_gram109_right := by decide +kernel

private def box18909_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram109_left.bind (run row18909Orientation.signs 30 0x926192512130321021966195619464539253615265326391639032906194649392536052905150316390213032106593215354915391439190519031))).map Grid.toRows)
private def box18909_14_gram110_run0 : Option (Grid 12) := box18909_14_gram110_run0Rows.map Grid.ofRows
private theorem box18909_14_gram110_run0_eq : (box18909_14_gram109_left.bind (run row18909Orientation.signs 30 0x926192512130321021966195619464539253615265326391639032906194649392536052905150316390213032106593215354915391439190519031)) = box18909_14_gram110_run0 := by decide +kernel

private theorem box18909_14_gram110_run : box18909_14_gram109_left.bind (run row18909Orientation.signs 30 0x926192512130321021966195619464539253615265326391639032906194649392536052905150316390213032106593215354915391439190519031) = box18909_14_gram110_run0 :=
  box18909_14_gram110_run0_eq

def box18909_14_gram110 : Tree 12 := .close 30 0x926192512130321021966195619464539253615265326391639032906194649392536052905150316390213032106593215354915391439190519031
private theorem box18909_14_gram110_checked : box18909_14_gram110.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram109_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram110_run (by decide +kernel)

private def box18909_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram109_right.bind (run row18909Orientation.signs 18 0x916561946453615265326391619464536532639032106395659321535491539143919051))).map Grid.toRows)
private def box18909_14_gram111_run0 : Option (Grid 12) := box18909_14_gram111_run0Rows.map Grid.ofRows
private theorem box18909_14_gram111_run0_eq : (box18909_14_gram109_right.bind (run row18909Orientation.signs 18 0x916561946453615265326391619464536532639032106395659321535491539143919051)) = box18909_14_gram111_run0 := by decide +kernel

private theorem box18909_14_gram111_run : box18909_14_gram109_right.bind (run row18909Orientation.signs 18 0x916561946453615265326391619464536532639032106395659321535491539143919051) = box18909_14_gram111_run0 :=
  box18909_14_gram111_run0_eq

def box18909_14_gram111 : Tree 12 := .close 18 0x916561946453615265326391619464536532639032106395659321535491539143919051
private theorem box18909_14_gram111_checked : box18909_14_gram111.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram111_run (by decide +kernel)

def box18909_14_gram109 : Tree 12 := .split 5 0x60525021639021303210 1 9 (71798785504497) box18909_14_gram110 box18909_14_gram111
private theorem box18909_14_gram109_checked : box18909_14_gram109.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram107_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram109_run box18909_14_gram109_left_eq box18909_14_gram109_right_eq box18909_14_gram110_checked box18909_14_gram111_checked

def box18909_14_gram107 : Tree 12 := .split 3 0x215353914391 5 9 (54390830865356) box18909_14_gram108 box18909_14_gram109
private theorem box18909_14_gram107_checked : box18909_14_gram107.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram107_run box18909_14_gram107_left_eq box18909_14_gram107_right_eq box18909_14_gram108_checked box18909_14_gram109_checked

def box18909_14_gram105 : Tree 12 := .split 3 0x435154919051 3 9 (-83739135860529) box18909_14_gram106 box18909_14_gram107
private theorem box18909_14_gram105_checked : box18909_14_gram105.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram105_run box18909_14_gram105_left_eq box18909_14_gram105_right_eq box18909_14_gram106_checked box18909_14_gram107_checked

def box18909_14_gram85 : Tree 12 := .split 0 0x0 1 9 (57458644422568) box18909_14_gram86 box18909_14_gram105
theorem box18909_14_gram85_checked : box18909_14_gram85.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram85_run box18909_14_gram85_left_eq box18909_14_gram85_right_eq box18909_14_gram86_checked box18909_14_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

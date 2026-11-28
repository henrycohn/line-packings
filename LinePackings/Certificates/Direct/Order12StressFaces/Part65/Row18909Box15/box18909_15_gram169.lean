module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram65_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
private def box18909_15_gram169_run0 : Option (Grid 12) := box18909_15_gram169_run0Rows.map Grid.ofRows
private theorem box18909_15_gram169_run0_eq : (box18909_15_gram65_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_15_gram169_run0 := by decide +kernel

private theorem box18909_15_gram169_run : box18909_15_gram65_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_15_gram169_run0 :=
  box18909_15_gram169_run0_eq

private def box18909_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram169_run0 0 0 5 9 (39706025656170) false).map Grid.toRows)
private def box18909_15_gram169_left : Option (Grid 12) := box18909_15_gram169_leftRows.map Grid.ofRows
private theorem box18909_15_gram169_left_eq : splitChild? row18909Orientation.signs box18909_15_gram169_run0 0 0 5 9 (39706025656170) false = box18909_15_gram169_left := by decide +kernel

private def box18909_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram169_run0 0 0 5 9 (39706025656170) true).map Grid.toRows)
private def box18909_15_gram169_right : Option (Grid 12) := box18909_15_gram169_rightRows.map Grid.ofRows
private theorem box18909_15_gram169_right_eq : splitChild? row18909Orientation.signs box18909_15_gram169_run0 0 0 5 9 (39706025656170) true = box18909_15_gram169_right := by decide +kernel

private def box18909_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram169_left.bind (run row18909Orientation.signs 32 0x916565946194645363526152653263912130321065946194659321536471213032106194769364936193215363929263925354916391917561946493639275915391547143714351639021303210749571959175925321536092759154915391213032109175905492532153759150314031213032102153549153915471437143519051903121303210719591752153759154915391917575919351))).map Grid.toRows)
private def box18909_15_gram170_run0 : Option (Grid 12) := box18909_15_gram170_run0Rows.map Grid.ofRows
private theorem box18909_15_gram170_run0_eq : (box18909_15_gram169_left.bind (run row18909Orientation.signs 32 0x916565946194645363526152653263912130321065946194659321536471213032106194769364936193215363929263925354916391917561946493639275915391547143714351639021303210749571959175925321536092759154915391213032109175905492532153759150314031213032102153549153915471437143519051903121303210719591752153759154915391917575919351)) = box18909_15_gram170_run0 := by decide +kernel

private def box18909_15_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram170_run0.bind (run row18909Orientation.signs 32 0x9165659461946453635261526532639121303210659461946593215364712130321061947693649361932153639292639253549163919175619464936392759153915471437143516390213032107495719591759253215360927591))).map Grid.toRows)
private def box18909_15_gram170_run32 : Option (Grid 12) := box18909_15_gram170_run32Rows.map Grid.ofRows
private theorem box18909_15_gram170_run32_eq : (box18909_15_gram170_run0.bind (run row18909Orientation.signs 32 0x9165659461946453635261526532639121303210659461946593215364712130321061947693649361932153639292639253549163919175619464936392759153915471437143516390213032107495719591759253215360927591)) = box18909_15_gram170_run32 := by decide +kernel

private def box18909_15_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram170_run32.bind (run row18909Orientation.signs 14 0x91656594619464536352615265326391213032106594619465932153))).map Grid.toRows)
private def box18909_15_gram170_run64 : Option (Grid 12) := box18909_15_gram170_run64Rows.map Grid.ofRows
private theorem box18909_15_gram170_run64_eq : (box18909_15_gram170_run32.bind (run row18909Orientation.signs 14 0x91656594619464536352615265326391213032106594619465932153)) = box18909_15_gram170_run64 := by decide +kernel

private theorem box18909_15_gram170_run : box18909_15_gram169_left.bind (run row18909Orientation.signs 78 0x916565946194645363526152653263912130321065946194659321536471213032106194769364936193215363929263925354916391917561946493639275915391547143714351639021303210749571959175925321536092759154915391213032109175905492532153759150314031213032102153549153915471437143519051903121303210719591752153759154915391917575919351) = box18909_15_gram170_run64 :=
  run_from_eq row18909Orientation.signs 32 46 0x916565946194645363526152653263912130321065946194659321536471213032106194769364936193215363929263925354916391917561946493639275915391547143714351639021303210749571959175925321536092759154915391213032109175905492532153759150314031213032102153549153915471437143519051903121303210719591752153759154915391917575919351 box18909_15_gram170_run0_eq (run_from_eq row18909Orientation.signs 32 14 0x9165659461946453635261526532639121303210659461946593215364712130321061947693649361932153639292639253549163919175619464936392759153915471437143516390213032107495719591759253215360927591 box18909_15_gram170_run32_eq (box18909_15_gram170_run64_eq))

def box18909_15_gram170 : Tree 12 := .close 78 0x916565946194645363526152653263912130321065946194659321536471213032106194769364936193215363929263925354916391917561946493639275915391547143714351639021303210749571959175925321536092759154915391213032109175905492532153759150314031213032102153549153915471437143519051903121303210719591752153759154915391917575919351
private theorem box18909_15_gram170_checked : box18909_15_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram169_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram170_run (by decide +kernel)

private def box18909_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram169_right.bind (run row18909Orientation.signs 4 0x9174749575915491))).map Grid.toRows)
private def box18909_15_gram171_run0 : Option (Grid 12) := box18909_15_gram171_run0Rows.map Grid.ofRows
private theorem box18909_15_gram171_run0_eq : (box18909_15_gram169_right.bind (run row18909Orientation.signs 4 0x9174749575915491)) = box18909_15_gram171_run0 := by decide +kernel

private theorem box18909_15_gram171_run : box18909_15_gram169_right.bind (run row18909Orientation.signs 4 0x9174749575915491) = box18909_15_gram171_run0 :=
  box18909_15_gram171_run0_eq

private def box18909_15_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram171_run0 0 0 3 9 (-56811223289076) false).map Grid.toRows)
private def box18909_15_gram171_left : Option (Grid 12) := box18909_15_gram171_leftRows.map Grid.ofRows
private theorem box18909_15_gram171_left_eq : splitChild? row18909Orientation.signs box18909_15_gram171_run0 0 0 3 9 (-56811223289076) false = box18909_15_gram171_left := by decide +kernel

private def box18909_15_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram171_run0 0 0 3 9 (-56811223289076) true).map Grid.toRows)
private def box18909_15_gram171_right : Option (Grid 12) := box18909_15_gram171_rightRows.map Grid.ofRows
private theorem box18909_15_gram171_right_eq : splitChild? row18909Orientation.signs box18909_15_gram171_run0 0 0 3 9 (-56811223289076) true = box18909_15_gram171_right := by decide +kernel

private def box18909_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram171_left.bind (run row18909Orientation.signs 16 0x2153605265939051903163909174605253919351905150317495759154915391))).map Grid.toRows)
private def box18909_15_gram172_run0 : Option (Grid 12) := box18909_15_gram172_run0Rows.map Grid.ofRows
private theorem box18909_15_gram172_run0_eq : (box18909_15_gram171_left.bind (run row18909Orientation.signs 16 0x2153605265939051903163909174605253919351905150317495759154915391)) = box18909_15_gram172_run0 := by decide +kernel

private theorem box18909_15_gram172_run : box18909_15_gram171_left.bind (run row18909Orientation.signs 16 0x2153605265939051903163909174605253919351905150317495759154915391) = box18909_15_gram172_run0 :=
  box18909_15_gram172_run0_eq

private def box18909_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram172_run0 0 0 1 9 (109077748167751) false).map Grid.toRows)
private def box18909_15_gram172_left : Option (Grid 12) := box18909_15_gram172_leftRows.map Grid.ofRows
private theorem box18909_15_gram172_left_eq : splitChild? row18909Orientation.signs box18909_15_gram172_run0 0 0 1 9 (109077748167751) false = box18909_15_gram172_left := by decide +kernel

private def box18909_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram172_run0 0 0 1 9 (109077748167751) true).map Grid.toRows)
private def box18909_15_gram172_right : Option (Grid 12) := box18909_15_gram172_rightRows.map Grid.ofRows
private theorem box18909_15_gram172_right_eq : splitChild? row18909Orientation.signs box18909_15_gram172_run0 0 0 1 9 (109077748167751) true = box18909_15_gram172_right := by decide +kernel

private def box18909_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram172_left.bind (run row18909Orientation.signs 32 0x916565946194645361526532639161946453653263913210619465936493215363902130321021536052935143515431213032106593215354915391439190519031639021303210))).map Grid.toRows)
private def box18909_15_gram173_run0 : Option (Grid 12) := box18909_15_gram173_run0Rows.map Grid.ofRows
private theorem box18909_15_gram173_run0_eq : (box18909_15_gram172_left.bind (run row18909Orientation.signs 32 0x916565946194645361526532639161946453653263913210619465936493215363902130321021536052935143515431213032106593215354915391439190519031639021303210)) = box18909_15_gram173_run0 := by decide +kernel

private def box18909_15_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram173_run0.bind (run row18909Orientation.signs 4 0x9165659461946453))).map Grid.toRows)
private def box18909_15_gram173_run32 : Option (Grid 12) := box18909_15_gram173_run32Rows.map Grid.ofRows
private theorem box18909_15_gram173_run32_eq : (box18909_15_gram173_run0.bind (run row18909Orientation.signs 4 0x9165659461946453)) = box18909_15_gram173_run32 := by decide +kernel

private theorem box18909_15_gram173_run : box18909_15_gram172_left.bind (run row18909Orientation.signs 36 0x916565946194645361526532639161946453653263913210619465936493215363902130321021536052935143515431213032106593215354915391439190519031639021303210) = box18909_15_gram173_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x916565946194645361526532639161946453653263913210619465936493215363902130321021536052935143515431213032106593215354915391439190519031639021303210 box18909_15_gram173_run0_eq (box18909_15_gram173_run32_eq)

def box18909_15_gram173 : Tree 12 := .close 36 0x916565946194645361526532639161946453653263913210619465936493215363902130321021536052935143515431213032106593215354915391439190519031639021303210
private theorem box18909_15_gram173_checked : box18909_15_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram172_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram173_run (by decide +kernel)

private def box18909_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram172_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_15_gram174_run0 : Option (Grid 12) := box18909_15_gram174_run0Rows.map Grid.ofRows
private theorem box18909_15_gram174_run0_eq : (box18909_15_gram172_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_15_gram174_run0 := by decide +kernel

private theorem box18909_15_gram174_run : box18909_15_gram172_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_15_gram174_run0 :=
  box18909_15_gram174_run0_eq

def box18909_15_gram174 : Tree 12 := .close 1 0x9531
private theorem box18909_15_gram174_checked : box18909_15_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram174_run (by decide +kernel)

def box18909_15_gram172 : Tree 12 := .split 16 0x2153605265939051903163909174605253919351905150317495759154915391 1 9 (109077748167751) box18909_15_gram173 box18909_15_gram174
private theorem box18909_15_gram172_checked : box18909_15_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram171_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram172_run box18909_15_gram172_left_eq box18909_15_gram172_right_eq box18909_15_gram173_checked box18909_15_gram174_checked

private def box18909_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram171_right.bind (run row18909Orientation.signs 1 0x4395))).map Grid.toRows)
private def box18909_15_gram175_run0 : Option (Grid 12) := box18909_15_gram175_run0Rows.map Grid.ofRows
private theorem box18909_15_gram175_run0_eq : (box18909_15_gram171_right.bind (run row18909Orientation.signs 1 0x4395)) = box18909_15_gram175_run0 := by decide +kernel

private theorem box18909_15_gram175_run : box18909_15_gram171_right.bind (run row18909Orientation.signs 1 0x4395) = box18909_15_gram175_run0 :=
  box18909_15_gram175_run0_eq

private def box18909_15_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram175_run0 0 0 1 9 (109077748167751) false).map Grid.toRows)
private def box18909_15_gram175_left : Option (Grid 12) := box18909_15_gram175_leftRows.map Grid.ofRows
private theorem box18909_15_gram175_left_eq : splitChild? row18909Orientation.signs box18909_15_gram175_run0 0 0 1 9 (109077748167751) false = box18909_15_gram175_left := by decide +kernel

private def box18909_15_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram175_run0 0 0 1 9 (109077748167751) true).map Grid.toRows)
private def box18909_15_gram175_right : Option (Grid 12) := box18909_15_gram175_rightRows.map Grid.ofRows
private theorem box18909_15_gram175_right_eq : splitChild? row18909Orientation.signs box18909_15_gram175_run0 0 0 1 9 (109077748167751) true = box18909_15_gram175_right := by decide +kernel

private def box18909_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram175_left.bind (run row18909Orientation.signs 3 0x215353914391))).map Grid.toRows)
private def box18909_15_gram176_run0 : Option (Grid 12) := box18909_15_gram176_run0Rows.map Grid.ofRows
private theorem box18909_15_gram176_run0_eq : (box18909_15_gram175_left.bind (run row18909Orientation.signs 3 0x215353914391)) = box18909_15_gram176_run0 := by decide +kernel

private theorem box18909_15_gram176_run : box18909_15_gram175_left.bind (run row18909Orientation.signs 3 0x215353914391) = box18909_15_gram176_run0 :=
  box18909_15_gram176_run0_eq

private def box18909_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram176_run0 0 0 5 9 (56195342058047) false).map Grid.toRows)
private def box18909_15_gram176_left : Option (Grid 12) := box18909_15_gram176_leftRows.map Grid.ofRows
private theorem box18909_15_gram176_left_eq : splitChild? row18909Orientation.signs box18909_15_gram176_run0 0 0 5 9 (56195342058047) false = box18909_15_gram176_left := by decide +kernel

private def box18909_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram176_run0 0 0 5 9 (56195342058047) true).map Grid.toRows)
private def box18909_15_gram176_right : Option (Grid 12) := box18909_15_gram176_rightRows.map Grid.ofRows
private theorem box18909_15_gram176_right_eq : splitChild? row18909Orientation.signs box18909_15_gram176_run0 0 0 5 9 (56195342058047) true = box18909_15_gram176_right := by decide +kernel

private def box18909_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram176_left.bind (run row18909Orientation.signs 29 0x91656594619464536152653265916391321061946593649361932153639263902130321043952153609254719051719592535491539121303210))).map Grid.toRows)
private def box18909_15_gram177_run0 : Option (Grid 12) := box18909_15_gram177_run0Rows.map Grid.ofRows
private theorem box18909_15_gram177_run0_eq : (box18909_15_gram176_left.bind (run row18909Orientation.signs 29 0x91656594619464536152653265916391321061946593649361932153639263902130321043952153609254719051719592535491539121303210)) = box18909_15_gram177_run0 := by decide +kernel

private theorem box18909_15_gram177_run : box18909_15_gram176_left.bind (run row18909Orientation.signs 29 0x91656594619464536152653265916391321061946593649361932153639263902130321043952153609254719051719592535491539121303210) = box18909_15_gram177_run0 :=
  box18909_15_gram177_run0_eq

def box18909_15_gram177 : Tree 12 := .close 29 0x91656594619464536152653265916391321061946593649361932153639263902130321043952153609254719051719592535491539121303210
private theorem box18909_15_gram177_checked : box18909_15_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram176_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram177_run (by decide +kernel)

private def box18909_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram176_right.bind (run row18909Orientation.signs 32 0x31202196619565946194926364536152653263916395619464536532639161946453653263916194659364936392639032106092925321535491905121303210))).map Grid.toRows)
private def box18909_15_gram178_run0 : Option (Grid 12) := box18909_15_gram178_run0Rows.map Grid.ofRows
private theorem box18909_15_gram178_run0_eq : (box18909_15_gram176_right.bind (run row18909Orientation.signs 32 0x31202196619565946194926364536152653263916395619464536532639161946453653263916194659364936392639032106092925321535491905121303210)) = box18909_15_gram178_run0 := by decide +kernel

private theorem box18909_15_gram178_run : box18909_15_gram176_right.bind (run row18909Orientation.signs 32 0x31202196619565946194926364536152653263916395619464536532639161946453653263916194659364936392639032106092925321535491905121303210) = box18909_15_gram178_run0 :=
  box18909_15_gram178_run0_eq

def box18909_15_gram178 : Tree 12 := .close 32 0x31202196619565946194926364536152653263916395619464536532639161946453653263916194659364936392639032106092925321535491905121303210
private theorem box18909_15_gram178_checked : box18909_15_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram176_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram178_run (by decide +kernel)

def box18909_15_gram176 : Tree 12 := .split 3 0x215353914391 5 9 (56195342058047) box18909_15_gram177 box18909_15_gram178
private theorem box18909_15_gram176_checked : box18909_15_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram175_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram176_run box18909_15_gram176_left_eq box18909_15_gram176_right_eq box18909_15_gram177_checked box18909_15_gram178_checked

private def box18909_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram175_right.bind (run row18909Orientation.signs 25 0x9541542042966493925363924031639032109253215360924371435190515031213032107194925321535491539193519531))).map Grid.toRows)
private def box18909_15_gram179_run0 : Option (Grid 12) := box18909_15_gram179_run0Rows.map Grid.ofRows
private theorem box18909_15_gram179_run0_eq : (box18909_15_gram175_right.bind (run row18909Orientation.signs 25 0x9541542042966493925363924031639032109253215360924371435190515031213032107194925321535491539193519531)) = box18909_15_gram179_run0 := by decide +kernel

private theorem box18909_15_gram179_run : box18909_15_gram175_right.bind (run row18909Orientation.signs 25 0x9541542042966493925363924031639032109253215360924371435190515031213032107194925321535491539193519531) = box18909_15_gram179_run0 :=
  box18909_15_gram179_run0_eq

def box18909_15_gram179 : Tree 12 := .close 25 0x9541542042966493925363924031639032109253215360924371435190515031213032107194925321535491539193519531
private theorem box18909_15_gram179_checked : box18909_15_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram175_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram179_run (by decide +kernel)

def box18909_15_gram175 : Tree 12 := .split 1 0x4395 1 9 (109077748167751) box18909_15_gram176 box18909_15_gram179
private theorem box18909_15_gram175_checked : box18909_15_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram171_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram175_run box18909_15_gram175_left_eq box18909_15_gram175_right_eq box18909_15_gram176_checked box18909_15_gram179_checked

def box18909_15_gram171 : Tree 12 := .split 4 0x9174749575915491 3 9 (-56811223289076) box18909_15_gram172 box18909_15_gram175
private theorem box18909_15_gram171_checked : box18909_15_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram169_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram171_run box18909_15_gram171_left_eq box18909_15_gram171_right_eq box18909_15_gram172_checked box18909_15_gram175_checked

def box18909_15_gram169 : Tree 12 := .split 1 0x9174 5 9 (39706025656170) box18909_15_gram170 box18909_15_gram171
theorem box18909_15_gram169_checked : box18909_15_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram169_run box18909_15_gram169_left_eq box18909_15_gram169_right_eq box18909_15_gram170_checked box18909_15_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

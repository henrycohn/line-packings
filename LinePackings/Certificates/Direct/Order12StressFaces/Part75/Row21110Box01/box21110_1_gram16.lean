module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box01.Bounds

/-! # Gram checks for row 21110 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_1_gram16_run : box21110_1_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_1_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_1_gram4_right

private def box21110_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram4_right 0 0 1 2 (77388515797861) false).map Grid.toRows)
private def box21110_1_gram16_left : Option (Grid 12) := box21110_1_gram16_leftRows.map Grid.ofRows
private theorem box21110_1_gram16_left_eq : splitChild? row21110Orientation.signs box21110_1_gram4_right 0 0 1 2 (77388515797861) false = box21110_1_gram16_left := by decide +kernel

private def box21110_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram4_right 0 0 1 2 (77388515797861) true).map Grid.toRows)
private def box21110_1_gram16_right : Option (Grid 12) := box21110_1_gram16_rightRows.map Grid.ofRows
private theorem box21110_1_gram16_right_eq : splitChild? row21110Orientation.signs box21110_1_gram4_right 0 0 1 2 (77388515797861) true = box21110_1_gram16_right := by decide +kernel

private def box21110_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram16_left.bind (run row21110Orientation.signs 6 0x541032102153532150213210))).map Grid.toRows)
private def box21110_1_gram17_run0 : Option (Grid 12) := box21110_1_gram17_run0Rows.map Grid.ofRows
private theorem box21110_1_gram17_run0_eq : (box21110_1_gram16_left.bind (run row21110Orientation.signs 6 0x541032102153532150213210)) = box21110_1_gram17_run0 := by decide +kernel

private theorem box21110_1_gram17_run : box21110_1_gram16_left.bind (run row21110Orientation.signs 6 0x541032102153532150213210) = box21110_1_gram17_run0 :=
  box21110_1_gram17_run0_eq

private def box21110_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram17_run0 0 0 0 7 (184529683882247) false).map Grid.toRows)
private def box21110_1_gram17_left : Option (Grid 12) := box21110_1_gram17_leftRows.map Grid.ofRows
private theorem box21110_1_gram17_left_eq : splitChild? row21110Orientation.signs box21110_1_gram17_run0 0 0 0 7 (184529683882247) false = box21110_1_gram17_left := by decide +kernel

private def box21110_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram17_run0 0 0 0 7 (184529683882247) true).map Grid.toRows)
private def box21110_1_gram17_right : Option (Grid 12) := box21110_1_gram17_rightRows.map Grid.ofRows
private theorem box21110_1_gram17_right_eq : splitChild? row21110Orientation.signs box21110_1_gram17_run0 0 0 0 7 (184529683882247) true = box21110_1_gram17_right := by decide +kernel

private def box21110_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram17_left.bind (run row21110Orientation.signs 3 0x614060526543))).map Grid.toRows)
private def box21110_1_gram18_run0 : Option (Grid 12) := box21110_1_gram18_run0Rows.map Grid.ofRows
private theorem box21110_1_gram18_run0_eq : (box21110_1_gram17_left.bind (run row21110Orientation.signs 3 0x614060526543)) = box21110_1_gram18_run0 := by decide +kernel

private theorem box21110_1_gram18_run : box21110_1_gram17_left.bind (run row21110Orientation.signs 3 0x614060526543) = box21110_1_gram18_run0 :=
  box21110_1_gram18_run0_eq

private def box21110_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram18_run0 0 0 1 2 (61636226967628) false).map Grid.toRows)
private def box21110_1_gram18_left : Option (Grid 12) := box21110_1_gram18_leftRows.map Grid.ofRows
private theorem box21110_1_gram18_left_eq : splitChild? row21110Orientation.signs box21110_1_gram18_run0 0 0 1 2 (61636226967628) false = box21110_1_gram18_left := by decide +kernel

private def box21110_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram18_run0 0 0 1 2 (61636226967628) true).map Grid.toRows)
private def box21110_1_gram18_right : Option (Grid 12) := box21110_1_gram18_rightRows.map Grid.ofRows
private theorem box21110_1_gram18_right_eq : splitChild? row21110Orientation.signs box21110_1_gram18_run0 0 0 1 2 (61636226967628) true = box21110_1_gram18_right := by decide +kernel

private def box21110_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram18_left.bind (run row21110Orientation.signs 32 0x8162813286b1867182712150614071203210b1a5b175b765b584a15484532153654363526052654285327532813282714231762173215321502121507520712054103210b486845342532153853281328671827132517621532150217120))).map Grid.toRows)
private def box21110_1_gram19_run0 : Option (Grid 12) := box21110_1_gram19_run0Rows.map Grid.ofRows
private theorem box21110_1_gram19_run0_eq : (box21110_1_gram18_left.bind (run row21110Orientation.signs 32 0x8162813286b1867182712150614071203210b1a5b175b765b584a15484532153654363526052654285327532813282714231762173215321502121507520712054103210b486845342532153853281328671827132517621532150217120)) = box21110_1_gram19_run0 := by decide +kernel

private def box21110_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram19_run0.bind (run row21110Orientation.signs 15 0x8162813286b1867182712150614071203210b1a5b175b765b584a1548453))).map Grid.toRows)
private def box21110_1_gram19_run32 : Option (Grid 12) := box21110_1_gram19_run32Rows.map Grid.ofRows
private theorem box21110_1_gram19_run32_eq : (box21110_1_gram19_run0.bind (run row21110Orientation.signs 15 0x8162813286b1867182712150614071203210b1a5b175b765b584a1548453)) = box21110_1_gram19_run32 := by decide +kernel

private theorem box21110_1_gram19_run : box21110_1_gram18_left.bind (run row21110Orientation.signs 47 0x8162813286b1867182712150614071203210b1a5b175b765b584a15484532153654363526052654285327532813282714231762173215321502121507520712054103210b486845342532153853281328671827132517621532150217120) = box21110_1_gram19_run32 :=
  run_from_eq row21110Orientation.signs 32 15 0x8162813286b1867182712150614071203210b1a5b175b765b584a15484532153654363526052654285327532813282714231762173215321502121507520712054103210b486845342532153853281328671827132517621532150217120 box21110_1_gram19_run0_eq (box21110_1_gram19_run32_eq)

def box21110_1_gram19 : Tree 12 := .close 47 0x8162813286b1867182712150614071203210b1a5b175b765b584a15484532153654363526052654285327532813282714231762173215321502121507520712054103210b486845342532153853281328671827132517621532150217120
private theorem box21110_1_gram19_checked : box21110_1_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram19_run (by decide +kernel)

private def box21110_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram18_right.bind (run row21110Orientation.signs 28 0x9076964090766052964090766543a0517621964063406140a154a0546052a451541090876543983280328271532150219240712042103210))).map Grid.toRows)
private def box21110_1_gram20_run0 : Option (Grid 12) := box21110_1_gram20_run0Rows.map Grid.ofRows
private theorem box21110_1_gram20_run0_eq : (box21110_1_gram18_right.bind (run row21110Orientation.signs 28 0x9076964090766052964090766543a0517621964063406140a154a0546052a451541090876543983280328271532150219240712042103210)) = box21110_1_gram20_run0 := by decide +kernel

private theorem box21110_1_gram20_run : box21110_1_gram18_right.bind (run row21110Orientation.signs 28 0x9076964090766052964090766543a0517621964063406140a154a0546052a451541090876543983280328271532150219240712042103210) = box21110_1_gram20_run0 :=
  box21110_1_gram20_run0_eq

private def box21110_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram20_run0 0 0 0 7 (174531148347181) false).map Grid.toRows)
private def box21110_1_gram20_left : Option (Grid 12) := box21110_1_gram20_leftRows.map Grid.ofRows
private theorem box21110_1_gram20_left_eq : splitChild? row21110Orientation.signs box21110_1_gram20_run0 0 0 0 7 (174531148347181) false = box21110_1_gram20_left := by decide +kernel

private def box21110_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram20_run0 0 0 0 7 (174531148347181) true).map Grid.toRows)
private def box21110_1_gram20_right : Option (Grid 12) := box21110_1_gram20_rightRows.map Grid.ofRows
private theorem box21110_1_gram20_right_eq : splitChild? row21110Orientation.signs box21110_1_gram20_run0 0 0 0 7 (174531148347181) true = box21110_1_gram20_right := by decide +kernel

private def box21110_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram20_left.bind (run row21110Orientation.signs 22 0x8462826186baa6b8a8b6a8548453a690a49096409076a054853286718271a490964090767621964061407120))).map Grid.toRows)
private def box21110_1_gram21_run0 : Option (Grid 12) := box21110_1_gram21_run0Rows.map Grid.ofRows
private theorem box21110_1_gram21_run0_eq : (box21110_1_gram20_left.bind (run row21110Orientation.signs 22 0x8462826186baa6b8a8b6a8548453a690a49096409076a054853286718271a490964090767621964061407120)) = box21110_1_gram21_run0 := by decide +kernel

private theorem box21110_1_gram21_run : box21110_1_gram20_left.bind (run row21110Orientation.signs 22 0x8462826186baa6b8a8b6a8548453a690a49096409076a054853286718271a490964090767621964061407120) = box21110_1_gram21_run0 :=
  box21110_1_gram21_run0_eq

def box21110_1_gram21 : Tree 12 := .close 22 0x8462826186baa6b8a8b6a8548453a690a49096409076a054853286718271a490964090767621964061407120
private theorem box21110_1_gram21_checked : box21110_1_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram21_run (by decide +kernel)

private def box21110_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram20_right.bind (run row21110Orientation.signs 32 0x32a8a8b6a854a354a254a2538532867182717621a690a490a3509640a2406140a6b89076a854a354a054845360528532813286718271a4909640907665438132827176219640634061407120))).map Grid.toRows)
private def box21110_1_gram22_run0 : Option (Grid 12) := box21110_1_gram22_run0Rows.map Grid.ofRows
private theorem box21110_1_gram22_run0_eq : (box21110_1_gram20_right.bind (run row21110Orientation.signs 32 0x32a8a8b6a854a354a254a2538532867182717621a690a490a3509640a2406140a6b89076a854a354a054845360528532813286718271a4909640907665438132827176219640634061407120)) = box21110_1_gram22_run0 := by decide +kernel

private def box21110_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram22_run0.bind (run row21110Orientation.signs 6 0x32a8a8b6a854a354a254a253))).map Grid.toRows)
private def box21110_1_gram22_run32 : Option (Grid 12) := box21110_1_gram22_run32Rows.map Grid.ofRows
private theorem box21110_1_gram22_run32_eq : (box21110_1_gram22_run0.bind (run row21110Orientation.signs 6 0x32a8a8b6a854a354a254a253)) = box21110_1_gram22_run32 := by decide +kernel

private theorem box21110_1_gram22_run : box21110_1_gram20_right.bind (run row21110Orientation.signs 38 0x32a8a8b6a854a354a254a2538532867182717621a690a490a3509640a2406140a6b89076a854a354a054845360528532813286718271a4909640907665438132827176219640634061407120) = box21110_1_gram22_run32 :=
  run_from_eq row21110Orientation.signs 32 6 0x32a8a8b6a854a354a254a2538532867182717621a690a490a3509640a2406140a6b89076a854a354a054845360528532813286718271a4909640907665438132827176219640634061407120 box21110_1_gram22_run0_eq (box21110_1_gram22_run32_eq)

def box21110_1_gram22 : Tree 12 := .close 38 0x32a8a8b6a854a354a254a2538532867182717621a690a490a3509640a2406140a6b89076a854a354a054845360528532813286718271a4909640907665438132827176219640634061407120
private theorem box21110_1_gram22_checked : box21110_1_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box21110_1_gram22_run (by decide +kernel)

def box21110_1_gram20 : Tree 12 := .split 28 0x9076964090766052964090766543a0517621964063406140a154a0546052a451541090876543983280328271532150219240712042103210 0 7 (174531148347181) box21110_1_gram21 box21110_1_gram22
private theorem box21110_1_gram20_checked : box21110_1_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram20_run box21110_1_gram20_left_eq box21110_1_gram20_right_eq box21110_1_gram21_checked box21110_1_gram22_checked

def box21110_1_gram18 : Tree 12 := .split 3 0x614060526543 1 2 (61636226967628) box21110_1_gram19 box21110_1_gram20
private theorem box21110_1_gram18_checked : box21110_1_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box21110_1_gram18_run box21110_1_gram18_left_eq box21110_1_gram18_right_eq box21110_1_gram19_checked box21110_1_gram20_checked

private def box21110_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram17_right.bind (run row21110Orientation.signs 12 0x813282716140813282716052813282716543813282717120))).map Grid.toRows)
private def box21110_1_gram23_run0 : Option (Grid 12) := box21110_1_gram23_run0Rows.map Grid.ofRows
private theorem box21110_1_gram23_run0_eq : (box21110_1_gram17_right.bind (run row21110Orientation.signs 12 0x813282716140813282716052813282716543813282717120)) = box21110_1_gram23_run0 := by decide +kernel

private theorem box21110_1_gram23_run : box21110_1_gram17_right.bind (run row21110Orientation.signs 12 0x813282716140813282716052813282716543813282717120) = box21110_1_gram23_run0 :=
  box21110_1_gram23_run0_eq

private def box21110_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram23_run0 0 0 1 2 (61636226967628) false).map Grid.toRows)
private def box21110_1_gram23_left : Option (Grid 12) := box21110_1_gram23_leftRows.map Grid.ofRows
private theorem box21110_1_gram23_left_eq : splitChild? row21110Orientation.signs box21110_1_gram23_run0 0 0 1 2 (61636226967628) false = box21110_1_gram23_left := by decide +kernel

private def box21110_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram23_run0 0 0 1 2 (61636226967628) true).map Grid.toRows)
private def box21110_1_gram23_right : Option (Grid 12) := box21110_1_gram23_rightRows.map Grid.ofRows
private theorem box21110_1_gram23_right_eq : splitChild? row21110Orientation.signs box21110_1_gram23_run0 0 0 1 2 (61636226967628) true = box21110_1_gram23_right := by decide +kernel

private def box21110_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram23_left.bind (run row21110Orientation.signs 11 0x84b6b485845385328671827132515431762153217120))).map Grid.toRows)
private def box21110_1_gram24_run0 : Option (Grid 12) := box21110_1_gram24_run0Rows.map Grid.ofRows
private theorem box21110_1_gram24_run0_eq : (box21110_1_gram23_left.bind (run row21110Orientation.signs 11 0x84b6b485845385328671827132515431762153217120)) = box21110_1_gram24_run0 := by decide +kernel

private theorem box21110_1_gram24_run : box21110_1_gram23_left.bind (run row21110Orientation.signs 11 0x84b6b485845385328671827132515431762153217120) = box21110_1_gram24_run0 :=
  box21110_1_gram24_run0_eq

def box21110_1_gram24 : Tree 12 := .close 11 0x84b6b485845385328671827132515431762153217120
private theorem box21110_1_gram24_checked : box21110_1_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram24_run (by decide +kernel)

private def box21110_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram23_right.bind (run row21110Orientation.signs 28 0xb1a5b58485328271b486843281328671827176216140a154605281328271a451541065437532813282714231732153215021712042103210))).map Grid.toRows)
private def box21110_1_gram25_run0 : Option (Grid 12) := box21110_1_gram25_run0Rows.map Grid.ofRows
private theorem box21110_1_gram25_run0_eq : (box21110_1_gram23_right.bind (run row21110Orientation.signs 28 0xb1a5b58485328271b486843281328671827176216140a154605281328271a451541065437532813282714231732153215021712042103210)) = box21110_1_gram25_run0 := by decide +kernel

private theorem box21110_1_gram25_run : box21110_1_gram23_right.bind (run row21110Orientation.signs 28 0xb1a5b58485328271b486843281328671827176216140a154605281328271a451541065437532813282714231732153215021712042103210) = box21110_1_gram25_run0 :=
  box21110_1_gram25_run0_eq

private def box21110_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram25_run0 0 0 0 7 (194528219417313) false).map Grid.toRows)
private def box21110_1_gram25_left : Option (Grid 12) := box21110_1_gram25_leftRows.map Grid.ofRows
private theorem box21110_1_gram25_left_eq : splitChild? row21110Orientation.signs box21110_1_gram25_run0 0 0 0 7 (194528219417313) false = box21110_1_gram25_left := by decide +kernel

private def box21110_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram25_run0 0 0 0 7 (194528219417313) true).map Grid.toRows)
private def box21110_1_gram25_right : Option (Grid 12) := box21110_1_gram25_rightRows.map Grid.ofRows
private theorem box21110_1_gram25_right_eq : splitChild? row21110Orientation.signs box21110_1_gram25_run0 0 0 0 7 (194528219417313) true = box21110_1_gram25_right := by decide +kernel

private def box21110_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram25_left.bind (run row21110Orientation.signs 32 0x40b6b076b48585b46072b4628462b052853286b176b1b781b2818271b761b26176216140b576b176b175b584605285328132b7818271b486b17565438132b78186718271b761762163407120))).map Grid.toRows)
private def box21110_1_gram26_run0 : Option (Grid 12) := box21110_1_gram26_run0Rows.map Grid.ofRows
private theorem box21110_1_gram26_run0_eq : (box21110_1_gram25_left.bind (run row21110Orientation.signs 32 0x40b6b076b48585b46072b4628462b052853286b176b1b781b2818271b761b26176216140b576b176b175b584605285328132b7818271b486b17565438132b78186718271b761762163407120)) = box21110_1_gram26_run0 := by decide +kernel

private def box21110_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram26_run0.bind (run row21110Orientation.signs 6 0x40b6b076b48585b46072b462))).map Grid.toRows)
private def box21110_1_gram26_run32 : Option (Grid 12) := box21110_1_gram26_run32Rows.map Grid.ofRows
private theorem box21110_1_gram26_run32_eq : (box21110_1_gram26_run0.bind (run row21110Orientation.signs 6 0x40b6b076b48585b46072b462)) = box21110_1_gram26_run32 := by decide +kernel

private theorem box21110_1_gram26_run : box21110_1_gram25_left.bind (run row21110Orientation.signs 38 0x40b6b076b48585b46072b4628462b052853286b176b1b781b2818271b761b26176216140b576b176b175b584605285328132b7818271b486b17565438132b78186718271b761762163407120) = box21110_1_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 6 0x40b6b076b48585b46072b4628462b052853286b176b1b781b2818271b761b26176216140b576b176b175b584605285328132b7818271b486b17565438132b78186718271b761762163407120 box21110_1_gram26_run0_eq (box21110_1_gram26_run32_eq)

def box21110_1_gram26 : Tree 12 := .close 38 0x40b6b076b48585b46072b4628462b052853286b176b1b781b2818271b761b26176216140b576b176b175b584605285328132b7818271b486b17565438132b78186718271b761762163407120
private theorem box21110_1_gram26_checked : box21110_1_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram26_run (by decide +kernel)

private def box21110_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram25_right.bind (run row21110Orientation.signs 23 0x86b1864161b884b6b176b485b175853284328132b78186718271b175b58485327532843281328271762173217120))).map Grid.toRows)
private def box21110_1_gram27_run0 : Option (Grid 12) := box21110_1_gram27_run0Rows.map Grid.ofRows
private theorem box21110_1_gram27_run0_eq : (box21110_1_gram25_right.bind (run row21110Orientation.signs 23 0x86b1864161b884b6b176b485b175853284328132b78186718271b175b58485327532843281328271762173217120)) = box21110_1_gram27_run0 := by decide +kernel

private theorem box21110_1_gram27_run : box21110_1_gram25_right.bind (run row21110Orientation.signs 23 0x86b1864161b884b6b176b485b175853284328132b78186718271b175b58485327532843281328271762173217120) = box21110_1_gram27_run0 :=
  box21110_1_gram27_run0_eq

def box21110_1_gram27 : Tree 12 := .close 23 0x86b1864161b884b6b176b485b175853284328132b78186718271b175b58485327532843281328271762173217120
private theorem box21110_1_gram27_checked : box21110_1_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box21110_1_gram27_run (by decide +kernel)

def box21110_1_gram25 : Tree 12 := .split 28 0xb1a5b58485328271b486843281328671827176216140a154605281328271a451541065437532813282714231732153215021712042103210 0 7 (194528219417313) box21110_1_gram26 box21110_1_gram27
private theorem box21110_1_gram25_checked : box21110_1_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram25_run box21110_1_gram25_left_eq box21110_1_gram25_right_eq box21110_1_gram26_checked box21110_1_gram27_checked

def box21110_1_gram23 : Tree 12 := .split 12 0x813282716140813282716052813282716543813282717120 1 2 (61636226967628) box21110_1_gram24 box21110_1_gram25
private theorem box21110_1_gram23_checked : box21110_1_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram23_run box21110_1_gram23_left_eq box21110_1_gram23_right_eq box21110_1_gram24_checked box21110_1_gram25_checked

def box21110_1_gram17 : Tree 12 := .split 6 0x541032102153532150213210 0 7 (184529683882247) box21110_1_gram18 box21110_1_gram23
private theorem box21110_1_gram17_checked : box21110_1_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box21110_1_gram17_run box21110_1_gram17_left_eq box21110_1_gram17_right_eq box21110_1_gram18_checked box21110_1_gram23_checked

private def box21110_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram16_right.bind (run row21110Orientation.signs 9 0x321021306510541032109253502121303210))).map Grid.toRows)
private def box21110_1_gram28_run0 : Option (Grid 12) := box21110_1_gram28_run0Rows.map Grid.ofRows
private theorem box21110_1_gram28_run0_eq : (box21110_1_gram16_right.bind (run row21110Orientation.signs 9 0x321021306510541032109253502121303210)) = box21110_1_gram28_run0 := by decide +kernel

private theorem box21110_1_gram28_run : box21110_1_gram16_right.bind (run row21110Orientation.signs 9 0x321021306510541032109253502121303210) = box21110_1_gram28_run0 :=
  box21110_1_gram28_run0_eq

private def box21110_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram28_run0 0 0 0 7 (184529683882247) false).map Grid.toRows)
private def box21110_1_gram28_left : Option (Grid 12) := box21110_1_gram28_leftRows.map Grid.ofRows
private theorem box21110_1_gram28_left_eq : splitChild? row21110Orientation.signs box21110_1_gram28_run0 0 0 0 7 (184529683882247) false = box21110_1_gram28_left := by decide +kernel

private def box21110_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram28_run0 0 0 0 7 (184529683882247) true).map Grid.toRows)
private def box21110_1_gram28_right : Option (Grid 12) := box21110_1_gram28_rightRows.map Grid.ofRows
private theorem box21110_1_gram28_right_eq : splitChild? row21110Orientation.signs box21110_1_gram28_run0 0 0 0 7 (184529683882247) true = box21110_1_gram28_right := by decide +kernel

private def box21110_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram28_left.bind (run row21110Orientation.signs 11 0x90419640908798329132803282719273732173207120))).map Grid.toRows)
private def box21110_1_gram29_run0 : Option (Grid 12) := box21110_1_gram29_run0Rows.map Grid.ofRows
private theorem box21110_1_gram29_run0_eq : (box21110_1_gram28_left.bind (run row21110Orientation.signs 11 0x90419640908798329132803282719273732173207120)) = box21110_1_gram29_run0 := by decide +kernel

private theorem box21110_1_gram29_run : box21110_1_gram28_left.bind (run row21110Orientation.signs 11 0x90419640908798329132803282719273732173207120) = box21110_1_gram29_run0 :=
  box21110_1_gram29_run0_eq

private def box21110_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram29_run0 0 0 1 2 (87725499348041) false).map Grid.toRows)
private def box21110_1_gram29_left : Option (Grid 12) := box21110_1_gram29_leftRows.map Grid.ofRows
private theorem box21110_1_gram29_left_eq : splitChild? row21110Orientation.signs box21110_1_gram29_run0 0 0 1 2 (87725499348041) false = box21110_1_gram29_left := by decide +kernel

private def box21110_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram29_run0 0 0 1 2 (87725499348041) true).map Grid.toRows)
private def box21110_1_gram29_right : Option (Grid 12) := box21110_1_gram29_rightRows.map Grid.ofRows
private theorem box21110_1_gram29_right_eq : splitChild? row21110Orientation.signs box21110_1_gram29_run0 0 0 1 2 (87725499348041) true = box21110_1_gram29_right := by decide +kernel

private def box21110_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram29_left.bind (run row21110Orientation.signs 32 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a49565436052953284328132803286718271a0517621964095406340614054109076a1549273654363526052654281328271543142317621732153215021712042103210))).map Grid.toRows)
private def box21110_1_gram30_run0 : Option (Grid 12) := box21110_1_gram30_run0Rows.map Grid.ofRows
private theorem box21110_1_gram30_run0_eq : (box21110_1_gram29_left.bind (run row21110Orientation.signs 32 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a49565436052953284328132803286718271a0517621964095406340614054109076a1549273654363526052654281328271543142317621732153215021712042103210)) = box21110_1_gram30_run0 := by decide +kernel

private def box21110_1_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram30_run0.bind (run row21110Orientation.signs 32 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a4956543))).map Grid.toRows)
private def box21110_1_gram30_run32 : Option (Grid 12) := box21110_1_gram30_run32Rows.map Grid.ofRows
private theorem box21110_1_gram30_run32_eq : (box21110_1_gram30_run0.bind (run row21110Orientation.signs 32 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a4956543)) = box21110_1_gram30_run32 := by decide +kernel

private def box21110_1_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram30_run32.bind (run row21110Orientation.signs 8 0xb0a6b086b084a084b0648064a0546072))).map Grid.toRows)
private def box21110_1_gram30_run64 : Option (Grid 12) := box21110_1_gram30_run64Rows.map Grid.ofRows
private theorem box21110_1_gram30_run64_eq : (box21110_1_gram30_run32.bind (run row21110Orientation.signs 8 0xb0a6b086b084a084b0648064a0546072)) = box21110_1_gram30_run64 := by decide +kernel

private theorem box21110_1_gram30_run : box21110_1_gram29_left.bind (run row21110Orientation.signs 72 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a49565436052953284328132803286718271a0517621964095406340614054109076a1549273654363526052654281328271543142317621732153215021712042103210) = box21110_1_gram30_run64 :=
  run_from_eq row21110Orientation.signs 32 40 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a49565436052953284328132803286718271a0517621964095406340614054109076a1549273654363526052654281328271543142317621732153215021712042103210 box21110_1_gram30_run0_eq (run_from_eq row21110Orientation.signs 32 8 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a4956543 box21110_1_gram30_run32_eq (box21110_1_gram30_run64_eq))

def box21110_1_gram30 : Tree 12 := .close 72 0xb0a6b086b084a084b0648064a05460727681a690a4908460964086baa6b8a8b6b4869076b4a5b584a854a05486717621a690a490964086406140b4869076a05460528532a490964086409076a49565436052953284328132803286718271a0517621964095406340614054109076a1549273654363526052654281328271543142317621732153215021712042103210
private theorem box21110_1_gram30_checked : box21110_1_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram29_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram30_run (by decide +kernel)

private def box21110_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram29_right.bind (run row21110Orientation.signs 32 0xb9a0b96096409076b084b064a05460528432827142317621652180215021a490964061402130712054103210b4869076a05460528432813286718271a05142317621652150219640864061402130712054103210a495a15495736052654295327532843281328271543142317321532180215021213071203210))).map Grid.toRows)
private def box21110_1_gram31_run0 : Option (Grid 12) := box21110_1_gram31_run0Rows.map Grid.ofRows
private theorem box21110_1_gram31_run0_eq : (box21110_1_gram29_right.bind (run row21110Orientation.signs 32 0xb9a0b96096409076b084b064a05460528432827142317621652180215021a490964061402130712054103210b4869076a05460528432813286718271a05142317621652150219640864061402130712054103210a495a15495736052654295327532843281328271543142317321532180215021213071203210)) = box21110_1_gram31_run0 := by decide +kernel

private def box21110_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram31_run0.bind (run row21110Orientation.signs 29 0xb9a0b96096409076b084b064a05460528432827142317621652180215021a490964061402130712054103210b4869076a0546052843281328671))).map Grid.toRows)
private def box21110_1_gram31_run32 : Option (Grid 12) := box21110_1_gram31_run32Rows.map Grid.ofRows
private theorem box21110_1_gram31_run32_eq : (box21110_1_gram31_run0.bind (run row21110Orientation.signs 29 0xb9a0b96096409076b084b064a05460528432827142317621652180215021a490964061402130712054103210b4869076a0546052843281328671)) = box21110_1_gram31_run32 := by decide +kernel

private theorem box21110_1_gram31_run : box21110_1_gram29_right.bind (run row21110Orientation.signs 61 0xb9a0b96096409076b084b064a05460528432827142317621652180215021a490964061402130712054103210b4869076a05460528432813286718271a05142317621652150219640864061402130712054103210a495a15495736052654295327532843281328271543142317321532180215021213071203210) = box21110_1_gram31_run32 :=
  run_from_eq row21110Orientation.signs 32 29 0xb9a0b96096409076b084b064a05460528432827142317621652180215021a490964061402130712054103210b4869076a05460528432813286718271a05142317621652150219640864061402130712054103210a495a15495736052654295327532843281328271543142317321532180215021213071203210 box21110_1_gram31_run0_eq (box21110_1_gram31_run32_eq)

def box21110_1_gram31 : Tree 12 := .close 61 0xb9a0b96096409076b084b064a05460528432827142317621652180215021a490964061402130712054103210b4869076a05460528432813286718271a05142317621652150219640864061402130712054103210a495a15495736052654295327532843281328271543142317321532180215021213071203210
private theorem box21110_1_gram31_checked : box21110_1_gram31.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram29_right = true :=
  Tree.checkToFrom_close_eq box21110_1_gram31_run (by decide +kernel)

def box21110_1_gram29 : Tree 12 := .split 11 0x90419640908798329132803282719273732173207120 1 2 (87725499348041) box21110_1_gram30 box21110_1_gram31
private theorem box21110_1_gram29_checked : box21110_1_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box21110_1_gram29_run box21110_1_gram29_left_eq box21110_1_gram29_right_eq box21110_1_gram30_checked box21110_1_gram31_checked

private def box21110_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram28_right.bind (run row21110Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21110_1_gram32_run0 : Option (Grid 12) := box21110_1_gram32_run0Rows.map Grid.ofRows
private theorem box21110_1_gram32_run0_eq : (box21110_1_gram28_right.bind (run row21110Orientation.signs 1 0x7320)) = box21110_1_gram32_run0 := by decide +kernel

private theorem box21110_1_gram32_run : box21110_1_gram28_right.bind (run row21110Orientation.signs 1 0x7320) = box21110_1_gram32_run0 :=
  box21110_1_gram32_run0_eq

private def box21110_1_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram32_run0 0 0 1 2 (87725499348041) false).map Grid.toRows)
private def box21110_1_gram32_left : Option (Grid 12) := box21110_1_gram32_leftRows.map Grid.ofRows
private theorem box21110_1_gram32_left_eq : splitChild? row21110Orientation.signs box21110_1_gram32_run0 0 0 1 2 (87725499348041) false = box21110_1_gram32_left := by decide +kernel

private def box21110_1_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram32_run0 0 0 1 2 (87725499348041) true).map Grid.toRows)
private def box21110_1_gram32_right : Option (Grid 12) := box21110_1_gram32_rightRows.map Grid.ofRows
private theorem box21110_1_gram32_right_eq : splitChild? row21110Orientation.signs box21110_1_gram32_run0 0 0 1 2 (87725499348041) true = box21110_1_gram32_right := by decide +kernel

private def box21110_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram32_left.bind (run row21110Orientation.signs 32 0x5041549095ba9076b9a5b584b960b4609640954095ba9087b9a5b584b084b064605298329532853284328032827198419140b4869176907692739253654384328132867182717621802196409540634061405410908760526542983281328032827154314231732153215021712042103210))).map Grid.toRows)
private def box21110_1_gram33_run0 : Option (Grid 12) := box21110_1_gram33_run0Rows.map Grid.ofRows
private theorem box21110_1_gram33_run0_eq : (box21110_1_gram32_left.bind (run row21110Orientation.signs 32 0x5041549095ba9076b9a5b584b960b4609640954095ba9087b9a5b584b084b064605298329532853284328032827198419140b4869176907692739253654384328132867182717621802196409540634061405410908760526542983281328032827154314231732153215021712042103210)) = box21110_1_gram33_run0 := by decide +kernel

private def box21110_1_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram33_run0.bind (run row21110Orientation.signs 25 0x5041549095ba9076b9a5b584b960b4609640954095ba9087b9a5b584b084b064605298329532853284328032827198419140))).map Grid.toRows)
private def box21110_1_gram33_run32 : Option (Grid 12) := box21110_1_gram33_run32Rows.map Grid.ofRows
private theorem box21110_1_gram33_run32_eq : (box21110_1_gram33_run0.bind (run row21110Orientation.signs 25 0x5041549095ba9076b9a5b584b960b4609640954095ba9087b9a5b584b084b064605298329532853284328032827198419140)) = box21110_1_gram33_run32 := by decide +kernel

private theorem box21110_1_gram33_run : box21110_1_gram32_left.bind (run row21110Orientation.signs 57 0x5041549095ba9076b9a5b584b960b4609640954095ba9087b9a5b584b084b064605298329532853284328032827198419140b4869176907692739253654384328132867182717621802196409540634061405410908760526542983281328032827154314231732153215021712042103210) = box21110_1_gram33_run32 :=
  run_from_eq row21110Orientation.signs 32 25 0x5041549095ba9076b9a5b584b960b4609640954095ba9087b9a5b584b084b064605298329532853284328032827198419140b4869176907692739253654384328132867182717621802196409540634061405410908760526542983281328032827154314231732153215021712042103210 box21110_1_gram33_run0_eq (box21110_1_gram33_run32_eq)

def box21110_1_gram33 : Tree 12 := .close 57 0x5041549095ba9076b9a5b584b960b4609640954095ba9087b9a5b584b084b064605298329532853284328032827198419140b4869176907692739253654384328132867182717621802196409540634061405410908760526542983281328032827154314231732153215021712042103210
private theorem box21110_1_gram33_checked : box21110_1_gram33.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram32_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram33_run (by decide +kernel)

private def box21110_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram32_right.bind (run row21110Orientation.signs 32 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b084927380436052853284328132867182717621652173215321502161402130712054103210b486967474536052654284328132867182715431423176215321502121307420712042103210))).map Grid.toRows)
private def box21110_1_gram34_run0 : Option (Grid 12) := box21110_1_gram34_run0Rows.map Grid.ofRows
private theorem box21110_1_gram34_run0_eq : (box21110_1_gram32_right.bind (run row21110Orientation.signs 32 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b084927380436052853284328132867182717621652173215321502161402130712054103210b486967474536052654284328132867182715431423176215321502121307420712042103210)) = box21110_1_gram34_run0 := by decide +kernel

private def box21110_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram34_run0.bind (run row21110Orientation.signs 32 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b08492738043605285328432))).map Grid.toRows)
private def box21110_1_gram34_run32 : Option (Grid 12) := box21110_1_gram34_run32Rows.map Grid.ofRows
private theorem box21110_1_gram34_run32_eq : (box21110_1_gram34_run0.bind (run row21110Orientation.signs 32 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b08492738043605285328432)) = box21110_1_gram34_run32 := by decide +kernel

private def box21110_1_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram34_run32.bind (run row21110Orientation.signs 6 0xb9a5b584b960b460964095ba))).map Grid.toRows)
private def box21110_1_gram34_run64 : Option (Grid 12) := box21110_1_gram34_run64Rows.map Grid.ofRows
private theorem box21110_1_gram34_run64_eq : (box21110_1_gram34_run32.bind (run row21110Orientation.signs 6 0xb9a5b584b960b460964095ba)) = box21110_1_gram34_run64 := by decide +kernel

private theorem box21110_1_gram34_run : box21110_1_gram32_right.bind (run row21110Orientation.signs 70 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b084927380436052853284328132867182717621652173215321502161402130712054103210b486967474536052654284328132867182715431423176215321502121307420712042103210) = box21110_1_gram34_run64 :=
  run_from_eq row21110Orientation.signs 32 38 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b084927380436052853284328132867182717621652173215321502161402130712054103210b486967474536052654284328132867182715431423176215321502121307420712042103210 box21110_1_gram34_run0_eq (run_from_eq row21110Orientation.signs 32 6 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b08492738043605285328432 box21110_1_gram34_run32_eq (box21110_1_gram34_run64_eq))

def box21110_1_gram34 : Tree 12 := .close 70 0xb9a5b584b960b460964095ba9076b9a5b065b584b084b054b083605295328532843280328271423176216521964061402130712054103210b4869076b584b384b084927380436052853284328132867182717621652173215321502161402130712054103210b486967474536052654284328132867182715431423176215321502121307420712042103210
private theorem box21110_1_gram34_checked : box21110_1_gram34.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram32_right = true :=
  Tree.checkToFrom_close_eq box21110_1_gram34_run (by decide +kernel)

def box21110_1_gram32 : Tree 12 := .split 1 0x7320 1 2 (87725499348041) box21110_1_gram33 box21110_1_gram34
private theorem box21110_1_gram32_checked : box21110_1_gram32.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram28_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram32_run box21110_1_gram32_left_eq box21110_1_gram32_right_eq box21110_1_gram33_checked box21110_1_gram34_checked

def box21110_1_gram28 : Tree 12 := .split 9 0x321021306510541032109253502121303210 0 7 (184529683882247) box21110_1_gram29 box21110_1_gram32
private theorem box21110_1_gram28_checked : box21110_1_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram28_run box21110_1_gram28_left_eq box21110_1_gram28_right_eq box21110_1_gram29_checked box21110_1_gram32_checked

def box21110_1_gram16 : Tree 12 := .split 0 0x0 1 2 (77388515797861) box21110_1_gram17 box21110_1_gram28
theorem box21110_1_gram16_checked : box21110_1_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram16_run box21110_1_gram16_left_eq box21110_1_gram16_right_eq box21110_1_gram17_checked box21110_1_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

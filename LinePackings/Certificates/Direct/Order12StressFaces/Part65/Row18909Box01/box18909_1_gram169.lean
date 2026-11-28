module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram168_left.bind (run row18909Orientation.signs 2 0x92539532))).map Grid.toRows)
private def box18909_1_gram169_run0 : Option (Grid 12) := box18909_1_gram169_run0Rows.map Grid.ofRows
private theorem box18909_1_gram169_run0_eq : (box18909_1_gram168_left.bind (run row18909Orientation.signs 2 0x92539532)) = box18909_1_gram169_run0 := by decide +kernel

private theorem box18909_1_gram169_run : box18909_1_gram168_left.bind (run row18909Orientation.signs 2 0x92539532) = box18909_1_gram169_run0 :=
  box18909_1_gram169_run0_eq

private def box18909_1_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram169_run0 0 0 5 9 (163581947867854) false).map Grid.toRows)
private def box18909_1_gram169_left : Option (Grid 12) := box18909_1_gram169_leftRows.map Grid.ofRows
private theorem box18909_1_gram169_left_eq : splitChild? row18909Orientation.signs box18909_1_gram169_run0 0 0 5 9 (163581947867854) false = box18909_1_gram169_left := by decide +kernel

private def box18909_1_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram169_run0 0 0 5 9 (163581947867854) true).map Grid.toRows)
private def box18909_1_gram169_right : Option (Grid 12) := box18909_1_gram169_rightRows.map Grid.ofRows
private theorem box18909_1_gram169_right_eq : splitChild? row18909Orientation.signs box18909_1_gram169_run0 0 0 5 9 (163581947867854) true = box18909_1_gram169_right := by decide +kernel

private def box18909_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram169_left.bind (run row18909Orientation.signs 4 0x4251a19570939051))).map Grid.toRows)
private def box18909_1_gram170_run0 : Option (Grid 12) := box18909_1_gram170_run0Rows.map Grid.ofRows
private theorem box18909_1_gram170_run0_eq : (box18909_1_gram169_left.bind (run row18909Orientation.signs 4 0x4251a19570939051)) = box18909_1_gram170_run0 := by decide +kernel

private theorem box18909_1_gram170_run : box18909_1_gram169_left.bind (run row18909Orientation.signs 4 0x4251a19570939051) = box18909_1_gram170_run0 :=
  box18909_1_gram170_run0_eq

private def box18909_1_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram170_run0 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram170_left : Option (Grid 12) := box18909_1_gram170_leftRows.map Grid.ofRows
private theorem box18909_1_gram170_left_eq : splitChild? row18909Orientation.signs box18909_1_gram170_run0 0 0 1 9 (109096918923943) false = box18909_1_gram170_left := by decide +kernel

private def box18909_1_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram170_run0 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram170_right : Option (Grid 12) := box18909_1_gram170_rightRows.map Grid.ofRows
private theorem box18909_1_gram170_right_eq : splitChild? row18909Orientation.signs box18909_1_gram170_run0 0 0 1 9 (109096918923943) true = box18909_1_gram170_right := by decide +kernel

private def box18909_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram170_left.bind (run row18909Orientation.signs 22 0xa951a031a093a073a352a971a397a195a293a971a951a397a195a971a471a951a19575917491a971a9519051))).map Grid.toRows)
private def box18909_1_gram171_run0 : Option (Grid 12) := box18909_1_gram171_run0Rows.map Grid.ofRows
private theorem box18909_1_gram171_run0_eq : (box18909_1_gram170_left.bind (run row18909Orientation.signs 22 0xa951a031a093a073a352a971a397a195a293a971a951a397a195a971a471a951a19575917491a971a9519051)) = box18909_1_gram171_run0 := by decide +kernel

private theorem box18909_1_gram171_run : box18909_1_gram170_left.bind (run row18909Orientation.signs 22 0xa951a031a093a073a352a971a397a195a293a971a951a397a195a971a471a951a19575917491a971a9519051) = box18909_1_gram171_run0 :=
  box18909_1_gram171_run0_eq

private def box18909_1_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram171_run0 0 0 3 9 (-85872992000668) false).map Grid.toRows)
private def box18909_1_gram171_left : Option (Grid 12) := box18909_1_gram171_leftRows.map Grid.ofRows
private theorem box18909_1_gram171_left_eq : splitChild? row18909Orientation.signs box18909_1_gram171_run0 0 0 3 9 (-85872992000668) false = box18909_1_gram171_left := by decide +kernel

private def box18909_1_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram171_run0 0 0 3 9 (-85872992000668) true).map Grid.toRows)
private def box18909_1_gram171_right : Option (Grid 12) := box18909_1_gram171_rightRows.map Grid.ofRows
private theorem box18909_1_gram171_right_eq : splitChild? row18909Orientation.signs box18909_1_gram171_run0 0 0 3 9 (-85872992000668) true = box18909_1_gram171_right := by decide +kernel

private def box18909_1_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram171_left.bind (run row18909Orientation.signs 5 0x52a3a253a352a231a397))).map Grid.toRows)
private def box18909_1_gram172_run0 : Option (Grid 12) := box18909_1_gram172_run0Rows.map Grid.ofRows
private theorem box18909_1_gram172_run0_eq : (box18909_1_gram171_left.bind (run row18909Orientation.signs 5 0x52a3a253a352a231a397)) = box18909_1_gram172_run0 := by decide +kernel

private theorem box18909_1_gram172_run : box18909_1_gram171_left.bind (run row18909Orientation.signs 5 0x52a3a253a352a231a397) = box18909_1_gram172_run0 :=
  box18909_1_gram172_run0_eq

def box18909_1_gram172 : Tree 12 := .close 5 0x52a3a253a352a231a397
private theorem box18909_1_gram172_checked : box18909_1_gram172.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram171_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram172_run (by decide +kernel)

private def box18909_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram171_right.bind (run row18909Orientation.signs 10 0xa052a27172a5729375a1a4917291725175937193))).map Grid.toRows)
private def box18909_1_gram173_run0 : Option (Grid 12) := box18909_1_gram173_run0Rows.map Grid.ofRows
private theorem box18909_1_gram173_run0_eq : (box18909_1_gram171_right.bind (run row18909Orientation.signs 10 0xa052a27172a5729375a1a4917291725175937193)) = box18909_1_gram173_run0 := by decide +kernel

private theorem box18909_1_gram173_run : box18909_1_gram171_right.bind (run row18909Orientation.signs 10 0xa052a27172a5729375a1a4917291725175937193) = box18909_1_gram173_run0 :=
  box18909_1_gram173_run0_eq

private def box18909_1_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram173_run0 0 0 5 9 (145044381238434) false).map Grid.toRows)
private def box18909_1_gram173_left : Option (Grid 12) := box18909_1_gram173_leftRows.map Grid.ofRows
private theorem box18909_1_gram173_left_eq : splitChild? row18909Orientation.signs box18909_1_gram173_run0 0 0 5 9 (145044381238434) false = box18909_1_gram173_left := by decide +kernel

private def box18909_1_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram173_run0 0 0 5 9 (145044381238434) true).map Grid.toRows)
private def box18909_1_gram173_right : Option (Grid 12) := box18909_1_gram173_rightRows.map Grid.ofRows
private theorem box18909_1_gram173_right_eq : splitChild? row18909Orientation.signs box18909_1_gram173_run0 0 0 5 9 (145044381238434) true = box18909_1_gram173_right := by decide +kernel

private def box18909_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram173_left.bind (run row18909Orientation.signs 32 0x40b8b096b9a3b4a3a973b0736052653243a190a170a160a140a1a691a491a971a9519051a03150316390a480a310b3a8a3975397a3956395a195619464536152a0526052653275a143a190a140a1a491a971a271a951a03150316390a840539772a5a49563954395a19575937293a9539253549190515021a480a84021303210))).map Grid.toRows)
private def box18909_1_gram174_run0 : Option (Grid 12) := box18909_1_gram174_run0Rows.map Grid.ofRows
private theorem box18909_1_gram174_run0_eq : (box18909_1_gram173_left.bind (run row18909Orientation.signs 32 0x40b8b096b9a3b4a3a973b0736052653243a190a170a160a140a1a691a491a971a9519051a03150316390a480a310b3a8a3975397a3956395a195619464536152a0526052653275a143a190a140a1a491a971a271a951a03150316390a840539772a5a49563954395a19575937293a9539253549190515021a480a84021303210)) = box18909_1_gram174_run0 := by decide +kernel

private def box18909_1_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram174_run0.bind (run row18909Orientation.signs 32 0x40b8b096b9a3b4a3a973b0736052653243a190a170a160a140a1a691a491a971a9519051a03150316390a480a310b3a8a3975397a3956395a195619464536152))).map Grid.toRows)
private def box18909_1_gram174_run32 : Option (Grid 12) := box18909_1_gram174_run32Rows.map Grid.ofRows
private theorem box18909_1_gram174_run32_eq : (box18909_1_gram174_run0.bind (run row18909Orientation.signs 32 0x40b8b096b9a3b4a3a973b0736052653243a190a170a160a140a1a691a491a971a9519051a03150316390a480a310b3a8a3975397a3956395a195619464536152)) = box18909_1_gram174_run32 := by decide +kernel

private theorem box18909_1_gram174_run : box18909_1_gram173_left.bind (run row18909Orientation.signs 64 0x40b8b096b9a3b4a3a973b0736052653243a190a170a160a140a1a691a491a971a9519051a03150316390a480a310b3a8a3975397a3956395a195619464536152a0526052653275a143a190a140a1a491a971a271a951a03150316390a840539772a5a49563954395a19575937293a9539253549190515021a480a84021303210) = box18909_1_gram174_run32 :=
  run_from_eq row18909Orientation.signs 32 32 0x40b8b096b9a3b4a3a973b0736052653243a190a170a160a140a1a691a491a971a9519051a03150316390a480a310b3a8a3975397a3956395a195619464536152a0526052653275a143a190a140a1a491a971a271a951a03150316390a840539772a5a49563954395a19575937293a9539253549190515021a480a84021303210 box18909_1_gram174_run0_eq (box18909_1_gram174_run32_eq)

def box18909_1_gram174 : Tree 12 := .close 64 0x40b8b096b9a3b4a3a973b0736052653243a190a170a160a140a1a691a491a971a9519051a03150316390a480a310b3a8a3975397a3956395a195619464536152a0526052653275a143a190a140a1a491a971a271a951a03150316390a840539772a5a49563954395a19575937293a9539253549190515021a480a84021303210
private theorem box18909_1_gram174_checked : box18909_1_gram174.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram173_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram174_run (by decide +kernel)

private def box18909_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram173_right.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a3975397a195a951))).map Grid.toRows)
private def box18909_1_gram175_run0 : Option (Grid 12) := box18909_1_gram175_run0Rows.map Grid.ofRows
private theorem box18909_1_gram175_run0_eq : (box18909_1_gram173_right.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a3975397a195a951)) = box18909_1_gram175_run0 := by decide +kernel

private theorem box18909_1_gram175_run : box18909_1_gram173_right.bind (run row18909Orientation.signs 8 0x10a3a352a052a231a3975397a195a951) = box18909_1_gram175_run0 :=
  box18909_1_gram175_run0_eq

def box18909_1_gram175 : Tree 12 := .close 8 0x10a3a352a052a231a3975397a195a951
private theorem box18909_1_gram175_checked : box18909_1_gram175.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram173_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram175_run (by decide +kernel)

def box18909_1_gram173 : Tree 12 := .split 10 0xa052a27172a5729375a1a4917291725175937193 5 9 (145044381238434) box18909_1_gram174 box18909_1_gram175
private theorem box18909_1_gram173_checked : box18909_1_gram173.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram171_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram173_run box18909_1_gram173_left_eq box18909_1_gram173_right_eq box18909_1_gram174_checked box18909_1_gram175_checked

def box18909_1_gram171 : Tree 12 := .split 22 0xa951a031a093a073a352a971a397a195a293a971a951a397a195a971a471a951a19575917491a971a9519051 3 9 (-85872992000668) box18909_1_gram172 box18909_1_gram173
private theorem box18909_1_gram171_checked : box18909_1_gram171.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram170_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram171_run box18909_1_gram171_left_eq box18909_1_gram171_right_eq box18909_1_gram172_checked box18909_1_gram173_checked

private def box18909_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram170_right.bind (run row18909Orientation.signs 28 0xa19591744391a9719051a321a097a1957491a971a4714351a1957594a971a195917470937491a971a39781947194917474915491a9719051))).map Grid.toRows)
private def box18909_1_gram176_run0 : Option (Grid 12) := box18909_1_gram176_run0Rows.map Grid.ofRows
private theorem box18909_1_gram176_run0_eq : (box18909_1_gram170_right.bind (run row18909Orientation.signs 28 0xa19591744391a9719051a321a097a1957491a971a4714351a1957594a971a195917470937491a971a39781947194917474915491a9719051)) = box18909_1_gram176_run0 := by decide +kernel

private theorem box18909_1_gram176_run : box18909_1_gram170_right.bind (run row18909Orientation.signs 28 0xa19591744391a9719051a321a097a1957491a971a4714351a1957594a971a195917470937491a971a39781947194917474915491a9719051) = box18909_1_gram176_run0 :=
  box18909_1_gram176_run0_eq

private def box18909_1_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram176_run0 0 0 3 9 (-85872992000668) false).map Grid.toRows)
private def box18909_1_gram176_left : Option (Grid 12) := box18909_1_gram176_leftRows.map Grid.ofRows
private theorem box18909_1_gram176_left_eq : splitChild? row18909Orientation.signs box18909_1_gram176_run0 0 0 3 9 (-85872992000668) false = box18909_1_gram176_left := by decide +kernel

private def box18909_1_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram176_run0 0 0 3 9 (-85872992000668) true).map Grid.toRows)
private def box18909_1_gram176_right : Option (Grid 12) := box18909_1_gram176_rightRows.map Grid.ofRows
private theorem box18909_1_gram176_right_eq : splitChild? row18909Orientation.signs box18909_1_gram176_run0 0 0 3 9 (-85872992000668) true = box18909_1_gram176_right := by decide +kernel

private def box18909_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram176_left.bind (run row18909Orientation.signs 21 0x52a3a253a352a2713251729021707230a397539772a5a1957593a2937093925375a1a971905195319031))).map Grid.toRows)
private def box18909_1_gram177_run0 : Option (Grid 12) := box18909_1_gram177_run0Rows.map Grid.ofRows
private theorem box18909_1_gram177_run0_eq : (box18909_1_gram176_left.bind (run row18909Orientation.signs 21 0x52a3a253a352a2713251729021707230a397539772a5a1957593a2937093925375a1a971905195319031)) = box18909_1_gram177_run0 := by decide +kernel

private theorem box18909_1_gram177_run : box18909_1_gram176_left.bind (run row18909Orientation.signs 21 0x52a3a253a352a2713251729021707230a397539772a5a1957593a2937093925375a1a971905195319031) = box18909_1_gram177_run0 :=
  box18909_1_gram177_run0_eq

def box18909_1_gram177 : Tree 12 := .close 21 0x52a3a253a352a2713251729021707230a397539772a5a1957593a2937093925375a1a971905195319031
private theorem box18909_1_gram177_checked : box18909_1_gram177.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram176_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram177_run (by decide +kernel)

private def box18909_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram176_right.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130a310321072a5a1957293a9732153a352a052a271a0712130321072a5a1957593a29372932153a35275a1a9717290a195a293b1938193a09370939253a9719031))).map Grid.toRows)
private def box18909_1_gram178_run0 : Option (Grid 12) := box18909_1_gram178_run0Rows.map Grid.ofRows
private theorem box18909_1_gram178_run0_eq : (box18909_1_gram176_right.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130a310321072a5a1957293a9732153a352a052a271a0712130321072a5a1957593a29372932153a35275a1a9717290a195a293b1938193a09370939253a9719031)) = box18909_1_gram178_run0 := by decide +kernel

private def box18909_1_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram178_run0.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130))).map Grid.toRows)
private def box18909_1_gram178_run32 : Option (Grid 12) := box18909_1_gram178_run32Rows.map Grid.ofRows
private theorem box18909_1_gram178_run32_eq : (box18909_1_gram178_run0.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130)) = box18909_1_gram178_run32 := by decide +kernel

private def box18909_1_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram178_run32.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1))).map Grid.toRows)
private def box18909_1_gram178_run64 : Option (Grid 12) := box18909_1_gram178_run64Rows.map Grid.ofRows
private theorem box18909_1_gram178_run64_eq : (box18909_1_gram178_run32.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1)) = box18909_1_gram178_run64 := by decide +kernel

private def box18909_1_gram178_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram178_run64.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130))).map Grid.toRows)
private def box18909_1_gram178_run96 : Option (Grid 12) := box18909_1_gram178_run96Rows.map Grid.ofRows
private theorem box18909_1_gram178_run96_eq : (box18909_1_gram178_run64.bind (run row18909Orientation.signs 32 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130)) = box18909_1_gram178_run96 := by decide +kernel

private def box18909_1_gram178_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram178_run96.bind (run row18909Orientation.signs 8 0xb3a8a195a973a071a840a31070939073))).map Grid.toRows)
private def box18909_1_gram178_run128 : Option (Grid 12) := box18909_1_gram178_run128Rows.map Grid.ofRows
private theorem box18909_1_gram178_run128_eq : (box18909_1_gram178_run96.bind (run row18909Orientation.signs 8 0xb3a8a195a973a071a840a31070939073)) = box18909_1_gram178_run128 := by decide +kernel

private theorem box18909_1_gram178_run : box18909_1_gram176_right.bind (run row18909Orientation.signs 136 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130a310321072a5a1957293a9732153a352a052a271a0712130321072a5a1957593a29372932153a35275a1a9717290a195a293b1938193a09370939253a9719031) = box18909_1_gram178_run128 :=
  run_from_eq row18909Orientation.signs 32 104 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130a310321072a5a1957293a9732153a352a052a271a0712130321072a5a1957593a29372932153a35275a1a9717290a195a293b1938193a09370939253a9719031 box18909_1_gram178_run0_eq (run_from_eq row18909Orientation.signs 32 72 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130 box18909_1_gram178_run32_eq (run_from_eq row18909Orientation.signs 32 40 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1 box18909_1_gram178_run64_eq (run_from_eq row18909Orientation.signs 32 8 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130 box18909_1_gram178_run96_eq (box18909_1_gram178_run128_eq))))

private def box18909_1_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram178_run128 0 0 5 9 (145044381238434) false).map Grid.toRows)
private def box18909_1_gram178_left : Option (Grid 12) := box18909_1_gram178_leftRows.map Grid.ofRows
private theorem box18909_1_gram178_left_eq : splitChild? row18909Orientation.signs box18909_1_gram178_run128 0 0 5 9 (145044381238434) false = box18909_1_gram178_left := by decide +kernel

private def box18909_1_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram178_run128 0 0 5 9 (145044381238434) true).map Grid.toRows)
private def box18909_1_gram178_right : Option (Grid 12) := box18909_1_gram178_rightRows.map Grid.ofRows
private theorem box18909_1_gram178_right_eq : splitChild? row18909Orientation.signs box18909_1_gram178_run128 0 0 5 9 (145044381238434) true = box18909_1_gram178_right := by decide +kernel

private def box18909_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram178_left.bind (run row18909Orientation.signs 32 0xb084b472b0626052b2714271605150315397429692a572a56194645361526532b7a175a140a1a071435163906395a195b184b7a3b4a375936052a491549190515021a480a310))).map Grid.toRows)
private def box18909_1_gram179_run0 : Option (Grid 12) := box18909_1_gram179_run0Rows.map Grid.ofRows
private theorem box18909_1_gram179_run0_eq : (box18909_1_gram178_left.bind (run row18909Orientation.signs 32 0xb084b472b0626052b2714271605150315397429692a572a56194645361526532b7a175a140a1a071435163906395a195b184b7a3b4a375936052a491549190515021a480a310)) = box18909_1_gram179_run0 := by decide +kernel

private def box18909_1_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram179_run0.bind (run row18909Orientation.signs 3 0xb084b472b062))).map Grid.toRows)
private def box18909_1_gram179_run32 : Option (Grid 12) := box18909_1_gram179_run32Rows.map Grid.ofRows
private theorem box18909_1_gram179_run32_eq : (box18909_1_gram179_run0.bind (run row18909Orientation.signs 3 0xb084b472b062)) = box18909_1_gram179_run32 := by decide +kernel

private theorem box18909_1_gram179_run : box18909_1_gram178_left.bind (run row18909Orientation.signs 35 0xb084b472b0626052b2714271605150315397429692a572a56194645361526532b7a175a140a1a071435163906395a195b184b7a3b4a375936052a491549190515021a480a310) = box18909_1_gram179_run32 :=
  run_from_eq row18909Orientation.signs 32 3 0xb084b472b0626052b2714271605150315397429692a572a56194645361526532b7a175a140a1a071435163906395a195b184b7a3b4a375936052a491549190515021a480a310 box18909_1_gram179_run0_eq (box18909_1_gram179_run32_eq)

def box18909_1_gram179 : Tree 12 := .close 35 0xb084b472b0626052b2714271605150315397429692a572a56194645361526532b7a175a140a1a071435163906395a195b184b7a3b4a375936052a491549190515021a480a310
private theorem box18909_1_gram179_checked : box18909_1_gram179.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram178_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram179_run (by decide +kernel)

private def box18909_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram178_right.bind (run row18909Orientation.signs 32 0x72b1b7a1217072a5b18475937293709390739253b472b172b7a175a170a1b2714271905150315397429672a5a195b184b7a3b4a3759372939253a491a951a480a310))).map Grid.toRows)
private def box18909_1_gram180_run0 : Option (Grid 12) := box18909_1_gram180_run0Rows.map Grid.ofRows
private theorem box18909_1_gram180_run0_eq : (box18909_1_gram178_right.bind (run row18909Orientation.signs 32 0x72b1b7a1217072a5b18475937293709390739253b472b172b7a175a170a1b2714271905150315397429672a5a195b184b7a3b4a3759372939253a491a951a480a310)) = box18909_1_gram180_run0 := by decide +kernel

private def box18909_1_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram180_run0.bind (run row18909Orientation.signs 1 0x72b1))).map Grid.toRows)
private def box18909_1_gram180_run32 : Option (Grid 12) := box18909_1_gram180_run32Rows.map Grid.ofRows
private theorem box18909_1_gram180_run32_eq : (box18909_1_gram180_run0.bind (run row18909Orientation.signs 1 0x72b1)) = box18909_1_gram180_run32 := by decide +kernel

private theorem box18909_1_gram180_run : box18909_1_gram178_right.bind (run row18909Orientation.signs 33 0x72b1b7a1217072a5b18475937293709390739253b472b172b7a175a170a1b2714271905150315397429672a5a195b184b7a3b4a3759372939253a491a951a480a310) = box18909_1_gram180_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x72b1b7a1217072a5b18475937293709390739253b472b172b7a175a170a1b2714271905150315397429672a5a195b184b7a3b4a3759372939253a491a951a480a310 box18909_1_gram180_run0_eq (box18909_1_gram180_run32_eq)

def box18909_1_gram180 : Tree 12 := .close 33 0x72b1b7a1217072a5b18475937293709390739253b472b172b7a175a170a1b2714271905150315397429672a5a195b184b7a3b4a3759372939253a491a951a480a310
private theorem box18909_1_gram180_checked : box18909_1_gram180.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram178_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram180_run (by decide +kernel)

def box18909_1_gram178 : Tree 12 := .split 136 0xb3a8a195a973a071a840a31070939073a05270a1a491a271a071a480a8402130321072a5a195759372937093a97390739253215375a12130a31032105397a195a9732153a05275a170a1a271a0712130a3103210539772a5a195759372937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19572937093a973907392532153a05275a170a1a271a0712130a3103210539772a5a19575937293a97392532153a05275a1a271a0712130a3103210539772a5a1957293a97392532153a05275a1a271a0712130a310321072a5a1957293a9732153a352a052a271a0712130321072a5a1957593a29372932153a35275a1a9717290a195a293b1938193a09370939253a9719031 5 9 (145044381238434) box18909_1_gram179 box18909_1_gram180
private theorem box18909_1_gram178_checked : box18909_1_gram178.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram176_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram178_run box18909_1_gram178_left_eq box18909_1_gram178_right_eq box18909_1_gram179_checked box18909_1_gram180_checked

def box18909_1_gram176 : Tree 12 := .split 28 0xa19591744391a9719051a321a097a1957491a971a4714351a1957594a971a195917470937491a971a39781947194917474915491a9719051 3 9 (-85872992000668) box18909_1_gram177 box18909_1_gram178
private theorem box18909_1_gram176_checked : box18909_1_gram176.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram170_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram176_run box18909_1_gram176_left_eq box18909_1_gram176_right_eq box18909_1_gram177_checked box18909_1_gram178_checked

def box18909_1_gram170 : Tree 12 := .split 4 0x4251a19570939051 1 9 (109096918923943) box18909_1_gram171 box18909_1_gram176
private theorem box18909_1_gram170_checked : box18909_1_gram170.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram169_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram170_run box18909_1_gram170_left_eq box18909_1_gram170_right_eq box18909_1_gram171_checked box18909_1_gram176_checked

private def box18909_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram169_right.bind (run row18909Orientation.signs 8 0xa195a951a195a9514251429692535491))).map Grid.toRows)
private def box18909_1_gram181_run0 : Option (Grid 12) := box18909_1_gram181_run0Rows.map Grid.ofRows
private theorem box18909_1_gram181_run0_eq : (box18909_1_gram169_right.bind (run row18909Orientation.signs 8 0xa195a951a195a9514251429692535491)) = box18909_1_gram181_run0 := by decide +kernel

private theorem box18909_1_gram181_run : box18909_1_gram169_right.bind (run row18909Orientation.signs 8 0xa195a951a195a9514251429692535491) = box18909_1_gram181_run0 :=
  box18909_1_gram181_run0_eq

private def box18909_1_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram181_run0 0 0 1 9 (109096918923943) false).map Grid.toRows)
private def box18909_1_gram181_left : Option (Grid 12) := box18909_1_gram181_leftRows.map Grid.ofRows
private theorem box18909_1_gram181_left_eq : splitChild? row18909Orientation.signs box18909_1_gram181_run0 0 0 1 9 (109096918923943) false = box18909_1_gram181_left := by decide +kernel

private def box18909_1_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram181_run0 0 0 1 9 (109096918923943) true).map Grid.toRows)
private def box18909_1_gram181_right : Option (Grid 12) := box18909_1_gram181_rightRows.map Grid.ofRows
private theorem box18909_1_gram181_right_eq : splitChild? row18909Orientation.signs box18909_1_gram181_run0 0 0 1 9 (109096918923943) true = box18909_1_gram181_right := by decide +kernel

private def box18909_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram181_left.bind (run row18909Orientation.signs 8 0x32a5a293a9713210a397a1952195a951))).map Grid.toRows)
private def box18909_1_gram182_run0 : Option (Grid 12) := box18909_1_gram182_run0Rows.map Grid.ofRows
private theorem box18909_1_gram182_run0_eq : (box18909_1_gram181_left.bind (run row18909Orientation.signs 8 0x32a5a293a9713210a397a1952195a951)) = box18909_1_gram182_run0 := by decide +kernel

private theorem box18909_1_gram182_run : box18909_1_gram181_left.bind (run row18909Orientation.signs 8 0x32a5a293a9713210a397a1952195a951) = box18909_1_gram182_run0 :=
  box18909_1_gram182_run0_eq

def box18909_1_gram182 : Tree 12 := .close 8 0x32a5a293a9713210a397a1952195a951
private theorem box18909_1_gram182_checked : box18909_1_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram181_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram182_run (by decide +kernel)

private def box18909_1_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram181_right.bind (run row18909Orientation.signs 26 0x312032a52194a293a971a9513210a3974296a1952194925395324291a971a9513210a1957194219491744253749154914391a951))).map Grid.toRows)
private def box18909_1_gram183_run0 : Option (Grid 12) := box18909_1_gram183_run0Rows.map Grid.ofRows
private theorem box18909_1_gram183_run0_eq : (box18909_1_gram181_right.bind (run row18909Orientation.signs 26 0x312032a52194a293a971a9513210a3974296a1952194925395324291a971a9513210a1957194219491744253749154914391a951)) = box18909_1_gram183_run0 := by decide +kernel

private theorem box18909_1_gram183_run : box18909_1_gram181_right.bind (run row18909Orientation.signs 26 0x312032a52194a293a971a9513210a3974296a1952194925395324291a971a9513210a1957194219491744253749154914391a951) = box18909_1_gram183_run0 :=
  box18909_1_gram183_run0_eq

def box18909_1_gram183 : Tree 12 := .close 26 0x312032a52194a293a971a9513210a3974296a1952194925395324291a971a9513210a1957194219491744253749154914391a951
private theorem box18909_1_gram183_checked : box18909_1_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram181_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram183_run (by decide +kernel)

def box18909_1_gram181 : Tree 12 := .split 8 0xa195a951a195a9514251429692535491 1 9 (109096918923943) box18909_1_gram182 box18909_1_gram183
private theorem box18909_1_gram181_checked : box18909_1_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram169_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram181_run box18909_1_gram181_left_eq box18909_1_gram181_right_eq box18909_1_gram182_checked box18909_1_gram183_checked

def box18909_1_gram169 : Tree 12 := .split 2 0x92539532 5 9 (163581947867854) box18909_1_gram170 box18909_1_gram181
theorem box18909_1_gram169_checked : box18909_1_gram169.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram168_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram169_run box18909_1_gram169_left_eq box18909_1_gram169_right_eq box18909_1_gram170_checked box18909_1_gram181_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

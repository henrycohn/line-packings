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
private theorem box18909_14_gram60_run : box18909_14_gram59_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram59_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram59_left

private def box18909_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram59_left 0 0 1 9 (57458644422568) false).map Grid.toRows)
private def box18909_14_gram60_left : Option (Grid 12) := box18909_14_gram60_leftRows.map Grid.ofRows
private theorem box18909_14_gram60_left_eq : splitChild? row18909Orientation.signs box18909_14_gram59_left 0 0 1 9 (57458644422568) false = box18909_14_gram60_left := by decide +kernel

private def box18909_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram59_left 0 0 1 9 (57458644422568) true).map Grid.toRows)
private def box18909_14_gram60_right : Option (Grid 12) := box18909_14_gram60_rightRows.map Grid.ofRows
private theorem box18909_14_gram60_right_eq : splitChild? row18909Orientation.signs box18909_14_gram59_left 0 0 1 9 (57458644422568) true = box18909_14_gram60_right := by decide +kernel

private theorem box18909_14_gram61_run : box18909_14_gram60_left.bind (run row18909Orientation.signs 0 0x0) = box18909_14_gram60_left :=
  run_from_zero row18909Orientation.signs 0 box18909_14_gram60_left

private def box18909_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram60_left 0 0 3 9 (-83739135860529) false).map Grid.toRows)
private def box18909_14_gram61_left : Option (Grid 12) := box18909_14_gram61_leftRows.map Grid.ofRows
private theorem box18909_14_gram61_left_eq : splitChild? row18909Orientation.signs box18909_14_gram60_left 0 0 3 9 (-83739135860529) false = box18909_14_gram61_left := by decide +kernel

private def box18909_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram60_left 0 0 3 9 (-83739135860529) true).map Grid.toRows)
private def box18909_14_gram61_right : Option (Grid 12) := box18909_14_gram61_rightRows.map Grid.ofRows
private theorem box18909_14_gram61_right_eq : splitChild? row18909Orientation.signs box18909_14_gram60_left 0 0 3 9 (-83739135860529) true = box18909_14_gram61_right := by decide +kernel

private def box18909_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram61_left.bind (run row18909Orientation.signs 6 0x605250316397539143919031))).map Grid.toRows)
private def box18909_14_gram62_run0 : Option (Grid 12) := box18909_14_gram62_run0Rows.map Grid.ofRows
private theorem box18909_14_gram62_run0_eq : (box18909_14_gram61_left.bind (run row18909Orientation.signs 6 0x605250316397539143919031)) = box18909_14_gram62_run0 := by decide +kernel

private theorem box18909_14_gram62_run : box18909_14_gram61_left.bind (run row18909Orientation.signs 6 0x605250316397539143919031) = box18909_14_gram62_run0 :=
  box18909_14_gram62_run0_eq

private def box18909_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram62_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram62_left : Option (Grid 12) := box18909_14_gram62_leftRows.map Grid.ofRows
private theorem box18909_14_gram62_left_eq : splitChild? row18909Orientation.signs box18909_14_gram62_run0 0 0 5 9 (20827598511102) false = box18909_14_gram62_left := by decide +kernel

private def box18909_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram62_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram62_right : Option (Grid 12) := box18909_14_gram62_rightRows.map Grid.ofRows
private theorem box18909_14_gram62_right_eq : splitChild? row18909Orientation.signs box18909_14_gram62_run0 0 0 5 9 (20827598511102) true = box18909_14_gram62_right := by decide +kernel

private def box18909_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram62_left.bind (run row18909Orientation.signs 32 0x54968695649585949853653285412130321054966493639565326593215363926390925360922130321092532153814343519051503121303210215354915391))).map Grid.toRows)
private def box18909_14_gram63_run0 : Option (Grid 12) := box18909_14_gram63_run0Rows.map Grid.ofRows
private theorem box18909_14_gram63_run0_eq : (box18909_14_gram62_left.bind (run row18909Orientation.signs 32 0x54968695649585949853653285412130321054966493639565326593215363926390925360922130321092532153814343519051503121303210215354915391)) = box18909_14_gram63_run0 := by decide +kernel

private theorem box18909_14_gram63_run : box18909_14_gram62_left.bind (run row18909Orientation.signs 32 0x54968695649585949853653285412130321054966493639565326593215363926390925360922130321092532153814343519051503121303210215354915391) = box18909_14_gram63_run0 :=
  box18909_14_gram63_run0_eq

private def box18909_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram63_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram63_left : Option (Grid 12) := box18909_14_gram63_leftRows.map Grid.ofRows
private theorem box18909_14_gram63_left_eq : splitChild? row18909Orientation.signs box18909_14_gram63_run0 0 0 1 9 (43118503340639) false = box18909_14_gram63_left := by decide +kernel

private def box18909_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram63_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram63_right : Option (Grid 12) := box18909_14_gram63_rightRows.map Grid.ofRows
private theorem box18909_14_gram63_right_eq : splitChild? row18909Orientation.signs box18909_14_gram63_run0 0 0 1 9 (43118503340639) true = box18909_14_gram63_right := by decide +kernel

private def box18909_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram63_left.bind (run row18909Orientation.signs 32 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b9868695649563956195986585948194925365328591405182315031984021303210219663956195986585946194925381436532859154915391439190514051903121303210))).map Grid.toRows)
private def box18909_14_gram64_run0 : Option (Grid 12) := box18909_14_gram64_run0Rows.map Grid.ofRows
private theorem box18909_14_gram64_run0_eq : (box18909_14_gram63_left.bind (run row18909Orientation.signs 32 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b9868695649563956195986585948194925365328591405182315031984021303210219663956195986585946194925381436532859154915391439190514051903121303210)) = box18909_14_gram64_run0 := by decide +kernel

private def box18909_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram64_run0.bind (run row18909Orientation.signs 32 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b98686956495))).map Grid.toRows)
private def box18909_14_gram64_run32 : Option (Grid 12) := box18909_14_gram64_run32Rows.map Grid.ofRows
private theorem box18909_14_gram64_run32_eq : (box18909_14_gram64_run0.bind (run row18909Orientation.signs 32 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b98686956495)) = box18909_14_gram64_run32 := by decide +kernel

private def box18909_14_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram64_run32.bind (run row18909Orientation.signs 8 0x90868695809590856085986590848593))).map Grid.toRows)
private def box18909_14_gram64_run64 : Option (Grid 12) := box18909_14_gram64_run64Rows.map Grid.ofRows
private theorem box18909_14_gram64_run64_eq : (box18909_14_gram64_run32.bind (run row18909Orientation.signs 8 0x90868695809590856085986590848593)) = box18909_14_gram64_run64 := by decide +kernel

private theorem box18909_14_gram64_run : box18909_14_gram63_left.bind (run row18909Orientation.signs 72 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b9868695649563956195986585948194925365328591405182315031984021303210219663956195986585946194925381436532859154915391439190514051903121303210) = box18909_14_gram64_run64 :=
  run_from_eq row18909Orientation.signs 32 40 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b9868695649563956195986585948194925365328591405182315031984021303210219663956195986585946194925381436532859154915391439190514051903121303210 box18909_14_gram64_run0_eq (run_from_eq row18909Orientation.signs 32 8 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b98686956495 box18909_14_gram64_run32_eq (box18909_14_gram64_run64_eq))

def box18909_14_gram64 : Tree 12 := .close 72 0x9086869580959085608598659084859365839853508280528532653260328591321082b62196869563959865b2658594618481649253b56265328591984021303210b5985496b2962196b9868695649563956195986585948194925365328591405182315031984021303210219663956195986585946194925381436532859154915391439190514051903121303210
private theorem box18909_14_gram64_checked : box18909_14_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram64_run (by decide +kernel)

private def box18909_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram63_right.bind (run row18909Orientation.signs 4 0x9165619465325391))).map Grid.toRows)
private def box18909_14_gram65_run0 : Option (Grid 12) := box18909_14_gram65_run0Rows.map Grid.ofRows
private theorem box18909_14_gram65_run0_eq : (box18909_14_gram63_right.bind (run row18909Orientation.signs 4 0x9165619465325391)) = box18909_14_gram65_run0 := by decide +kernel

private theorem box18909_14_gram65_run : box18909_14_gram63_right.bind (run row18909Orientation.signs 4 0x9165619465325391) = box18909_14_gram65_run0 :=
  box18909_14_gram65_run0_eq

def box18909_14_gram65 : Tree 12 := .close 4 0x9165619465325391
private theorem box18909_14_gram65_checked : box18909_14_gram65.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram65_run (by decide +kernel)

def box18909_14_gram63 : Tree 12 := .split 32 0x54968695649585949853653285412130321054966493639565326593215363926390925360922130321092532153814343519051503121303210215354915391 1 9 (43118503340639) box18909_14_gram64 box18909_14_gram65
private theorem box18909_14_gram63_checked : box18909_14_gram63.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram63_run box18909_14_gram63_left_eq box18909_14_gram63_right_eq box18909_14_gram64_checked box18909_14_gram65_checked

private def box18909_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram62_right.bind (run row18909Orientation.signs 7 0x6152653265936390321021539051))).map Grid.toRows)
private def box18909_14_gram66_run0 : Option (Grid 12) := box18909_14_gram66_run0Rows.map Grid.ofRows
private theorem box18909_14_gram66_run0_eq : (box18909_14_gram62_right.bind (run row18909Orientation.signs 7 0x6152653265936390321021539051)) = box18909_14_gram66_run0 := by decide +kernel

private theorem box18909_14_gram66_run : box18909_14_gram62_right.bind (run row18909Orientation.signs 7 0x6152653265936390321021539051) = box18909_14_gram66_run0 :=
  box18909_14_gram66_run0_eq

private def box18909_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram66_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram66_left : Option (Grid 12) := box18909_14_gram66_leftRows.map Grid.ofRows
private theorem box18909_14_gram66_left_eq : splitChild? row18909Orientation.signs box18909_14_gram66_run0 0 0 1 9 (43118503340639) false = box18909_14_gram66_left := by decide +kernel

private def box18909_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram66_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram66_right : Option (Grid 12) := box18909_14_gram66_rightRows.map Grid.ofRows
private theorem box18909_14_gram66_right_eq : splitChild? row18909Orientation.signs box18909_14_gram66_run0 0 0 1 9 (43118503340639) true = box18909_14_gram66_right := by decide +kernel

private def box18909_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram66_left.bind (run row18909Orientation.signs 32 0x21968695a19592536532a9712130321021966395a1959253a971213032102196a1959253a971213032102196a19598539253a9718541213032102196a19592538143a9714380213032102196a1959253a9714051213032102196a1956195a975619475937193925375915491539143919051))).map Grid.toRows)
private def box18909_14_gram67_run0 : Option (Grid 12) := box18909_14_gram67_run0Rows.map Grid.ofRows
private theorem box18909_14_gram67_run0_eq : (box18909_14_gram66_left.bind (run row18909Orientation.signs 32 0x21968695a19592536532a9712130321021966395a1959253a971213032102196a1959253a971213032102196a19598539253a9718541213032102196a19592538143a9714380213032102196a1959253a9714051213032102196a1956195a975619475937193925375915491539143919051)) = box18909_14_gram67_run0 := by decide +kernel

private def box18909_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram67_run0.bind (run row18909Orientation.signs 25 0x21968695a19592536532a9712130321021966395a1959253a971213032102196a1959253a971213032102196a19598539253))).map Grid.toRows)
private def box18909_14_gram67_run32 : Option (Grid 12) := box18909_14_gram67_run32Rows.map Grid.ofRows
private theorem box18909_14_gram67_run32_eq : (box18909_14_gram67_run0.bind (run row18909Orientation.signs 25 0x21968695a19592536532a9712130321021966395a1959253a971213032102196a1959253a971213032102196a19598539253)) = box18909_14_gram67_run32 := by decide +kernel

private theorem box18909_14_gram67_run : box18909_14_gram66_left.bind (run row18909Orientation.signs 57 0x21968695a19592536532a9712130321021966395a1959253a971213032102196a1959253a971213032102196a19598539253a9718541213032102196a19592538143a9714380213032102196a1959253a9714051213032102196a1956195a975619475937193925375915491539143919051) = box18909_14_gram67_run32 :=
  run_from_eq row18909Orientation.signs 32 25 0x21968695a19592536532a9712130321021966395a1959253a971213032102196a1959253a971213032102196a19598539253a9718541213032102196a19592538143a9714380213032102196a1959253a9714051213032102196a1956195a975619475937193925375915491539143919051 box18909_14_gram67_run0_eq (box18909_14_gram67_run32_eq)

private def box18909_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram67_run32 0 0 3 9 (-92899264794165) false).map Grid.toRows)
private def box18909_14_gram67_left : Option (Grid 12) := box18909_14_gram67_leftRows.map Grid.ofRows
private theorem box18909_14_gram67_left_eq : splitChild? row18909Orientation.signs box18909_14_gram67_run32 0 0 3 9 (-92899264794165) false = box18909_14_gram67_left := by decide +kernel

private def box18909_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram67_run32 0 0 3 9 (-92899264794165) true).map Grid.toRows)
private def box18909_14_gram67_right : Option (Grid 12) := box18909_14_gram67_rightRows.map Grid.ofRows
private theorem box18909_14_gram67_right_eq : splitChild? row18909Orientation.signs box18909_14_gram67_run32 0 0 3 9 (-92899264794165) true = box18909_14_gram67_right := by decide +kernel

private def box18909_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram67_left.bind (run row18909Orientation.signs 28 0x8563859186ba85a9a6b8a8b6a8958695639598656532a6918591a971a6718541984032106397219661957193985392538143539143919031))).map Grid.toRows)
private def box18909_14_gram68_run0 : Option (Grid 12) := box18909_14_gram68_run0Rows.map Grid.ofRows
private theorem box18909_14_gram68_run0_eq : (box18909_14_gram67_left.bind (run row18909Orientation.signs 28 0x8563859186ba85a9a6b8a8b6a8958695639598656532a6918591a971a6718541984032106397219661957193985392538143539143919031)) = box18909_14_gram68_run0 := by decide +kernel

private theorem box18909_14_gram68_run : box18909_14_gram67_left.bind (run row18909Orientation.signs 28 0x8563859186ba85a9a6b8a8b6a8958695639598656532a6918591a971a6718541984032106397219661957193985392538143539143919031) = box18909_14_gram68_run0 :=
  box18909_14_gram68_run0_eq

def box18909_14_gram68 : Tree 12 := .close 28 0x8563859186ba85a9a6b8a8b6a8958695639598656532a6918591a971a6718541984032106397219661957193985392538143539143919031
private theorem box18909_14_gram68_checked : box18909_14_gram68.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram68_run (by decide +kernel)

private def box18909_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram67_right.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895986586536532a6918591a971a671321085a9a8b6219686956395a195619598658594819492536532a691a971a6719840213032102196a1956195986571939853925365325391a971903121303210))).map Grid.toRows)
private def box18909_14_gram69_run0 : Option (Grid 12) := box18909_14_gram69_run0Rows.map Grid.ofRows
private theorem box18909_14_gram69_run0_eq : (box18909_14_gram67_right.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a895986586536532a6918591a971a671321085a9a8b6219686956395a195619598658594819492536532a691a971a6719840213032102196a1956195986571939853925365325391a971903121303210)) = box18909_14_gram69_run0 := by decide +kernel

private def box18909_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram69_run0.bind (run row18909Orientation.signs 11 0x86baa6b8a8b6a895986586536532a6918591a971a671))).map Grid.toRows)
private def box18909_14_gram69_run32 : Option (Grid 12) := box18909_14_gram69_run32Rows.map Grid.ofRows
private theorem box18909_14_gram69_run32_eq : (box18909_14_gram69_run0.bind (run row18909Orientation.signs 11 0x86baa6b8a8b6a895986586536532a6918591a971a671)) = box18909_14_gram69_run32 := by decide +kernel

private theorem box18909_14_gram69_run : box18909_14_gram67_right.bind (run row18909Orientation.signs 43 0x86baa6b8a8b6a895986586536532a6918591a971a671321085a9a8b6219686956395a195619598658594819492536532a691a971a6719840213032102196a1956195986571939853925365325391a971903121303210) = box18909_14_gram69_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x86baa6b8a8b6a895986586536532a6918591a971a671321085a9a8b6219686956395a195619598658594819492536532a691a971a6719840213032102196a1956195986571939853925365325391a971903121303210 box18909_14_gram69_run0_eq (box18909_14_gram69_run32_eq)

def box18909_14_gram69 : Tree 12 := .close 43 0x86baa6b8a8b6a895986586536532a6918591a971a671321085a9a8b6219686956395a195619598658594819492536532a691a971a6719840213032102196a1956195986571939853925365325391a971903121303210
private theorem box18909_14_gram69_checked : box18909_14_gram69.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram69_run (by decide +kernel)

def box18909_14_gram67 : Tree 12 := .split 57 0x21968695a19592536532a9712130321021966395a1959253a971213032102196a1959253a971213032102196a19598539253a9718541213032102196a19592538143a9714380213032102196a1959253a9714051213032102196a1956195a975619475937193925375915491539143919051 3 9 (-92899264794165) box18909_14_gram68 box18909_14_gram69
private theorem box18909_14_gram67_checked : box18909_14_gram67.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram67_run box18909_14_gram67_left_eq box18909_14_gram67_right_eq box18909_14_gram68_checked box18909_14_gram69_checked

private def box18909_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram66_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354915391))).map Grid.toRows)
private def box18909_14_gram70_run0 : Option (Grid 12) := box18909_14_gram70_run0Rows.map Grid.ofRows
private theorem box18909_14_gram70_run0_eq : (box18909_14_gram66_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354915391)) = box18909_14_gram70_run0 := by decide +kernel

private theorem box18909_14_gram70_run : box18909_14_gram66_right.bind (run row18909Orientation.signs 8 0x31202196619561946453925354915391) = box18909_14_gram70_run0 :=
  box18909_14_gram70_run0_eq

def box18909_14_gram70 : Tree 12 := .close 8 0x31202196619561946453925354915391
private theorem box18909_14_gram70_checked : box18909_14_gram70.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram70_run (by decide +kernel)

def box18909_14_gram66 : Tree 12 := .split 7 0x6152653265936390321021539051 1 9 (43118503340639) box18909_14_gram67 box18909_14_gram70
private theorem box18909_14_gram66_checked : box18909_14_gram66.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram66_run box18909_14_gram66_left_eq box18909_14_gram66_right_eq box18909_14_gram67_checked box18909_14_gram70_checked

def box18909_14_gram62 : Tree 12 := .split 6 0x605250316397539143919031 5 9 (20827598511102) box18909_14_gram63 box18909_14_gram66
private theorem box18909_14_gram62_checked : box18909_14_gram62.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram62_run box18909_14_gram62_left_eq box18909_14_gram62_right_eq box18909_14_gram63_checked box18909_14_gram66_checked

private def box18909_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram61_right.bind (run row18909Orientation.signs 1 0x5391))).map Grid.toRows)
private def box18909_14_gram71_run0 : Option (Grid 12) := box18909_14_gram71_run0Rows.map Grid.ofRows
private theorem box18909_14_gram71_run0_eq : (box18909_14_gram61_right.bind (run row18909Orientation.signs 1 0x5391)) = box18909_14_gram71_run0 := by decide +kernel

private theorem box18909_14_gram71_run : box18909_14_gram61_right.bind (run row18909Orientation.signs 1 0x5391) = box18909_14_gram71_run0 :=
  box18909_14_gram71_run0_eq

private def box18909_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram71_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram71_left : Option (Grid 12) := box18909_14_gram71_leftRows.map Grid.ofRows
private theorem box18909_14_gram71_left_eq : splitChild? row18909Orientation.signs box18909_14_gram71_run0 0 0 5 9 (20827598511102) false = box18909_14_gram71_left := by decide +kernel

private def box18909_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram71_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram71_right : Option (Grid 12) := box18909_14_gram71_rightRows.map Grid.ofRows
private theorem box18909_14_gram71_right_eq : splitChild? row18909Orientation.signs box18909_14_gram71_run0 0 0 5 9 (20827598511102) true = box18909_14_gram71_right := by decide +kernel

private def box18909_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram71_left.bind (run row18909Orientation.signs 17 0x76936193639263909253609232109253215332102153905150312130321021535391))).map Grid.toRows)
private def box18909_14_gram72_run0 : Option (Grid 12) := box18909_14_gram72_run0Rows.map Grid.ofRows
private theorem box18909_14_gram72_run0_eq : (box18909_14_gram71_left.bind (run row18909Orientation.signs 17 0x76936193639263909253609232109253215332102153905150312130321021535391)) = box18909_14_gram72_run0 := by decide +kernel

private theorem box18909_14_gram72_run : box18909_14_gram71_left.bind (run row18909Orientation.signs 17 0x76936193639263909253609232109253215332102153905150312130321021535391) = box18909_14_gram72_run0 :=
  box18909_14_gram72_run0_eq

private def box18909_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram72_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram72_left : Option (Grid 12) := box18909_14_gram72_leftRows.map Grid.ofRows
private theorem box18909_14_gram72_left_eq : splitChild? row18909Orientation.signs box18909_14_gram72_run0 0 0 1 9 (43118503340639) false = box18909_14_gram72_left := by decide +kernel

private def box18909_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram72_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram72_right : Option (Grid 12) := box18909_14_gram72_rightRows.map Grid.ofRows
private theorem box18909_14_gram72_right_eq : splitChild? row18909Orientation.signs box18909_14_gram72_run0 0 0 1 9 (43118503340639) true = box18909_14_gram72_right := by decide +kernel

private def box18909_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram72_left.bind (run row18909Orientation.signs 32 0x6084603221303210219664956395925365322130321021966195925365322130321021968695619592536532213032102196619586949253653221303210219664956195649392536532213032102196639561958594985392536532659185419840213032102153814361727691435190514051503121303210729661947293925372532153549153914391))).map Grid.toRows)
private def box18909_14_gram73_run0 : Option (Grid 12) := box18909_14_gram73_run0Rows.map Grid.ofRows
private theorem box18909_14_gram73_run0_eq : (box18909_14_gram72_left.bind (run row18909Orientation.signs 32 0x6084603221303210219664956395925365322130321021966195925365322130321021968695619592536532213032102196619586949253653221303210219664956195649392536532213032102196639561958594985392536532659185419840213032102153814361727691435190514051503121303210729661947293925372532153549153914391)) = box18909_14_gram73_run0 := by decide +kernel

private def box18909_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram73_run0.bind (run row18909Orientation.signs 32 0x60846032213032102196649563959253653221303210219661959253653221303210219686956195925365322130321021966195869492536532213032102196649561956493925365322130))).map Grid.toRows)
private def box18909_14_gram73_run32 : Option (Grid 12) := box18909_14_gram73_run32Rows.map Grid.ofRows
private theorem box18909_14_gram73_run32_eq : (box18909_14_gram73_run0.bind (run row18909Orientation.signs 32 0x60846032213032102196649563959253653221303210219661959253653221303210219686956195925365322130321021966195869492536532213032102196649561956493925365322130)) = box18909_14_gram73_run32 := by decide +kernel

private def box18909_14_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram73_run32.bind (run row18909Orientation.signs 6 0x608460322130321021966495))).map Grid.toRows)
private def box18909_14_gram73_run64 : Option (Grid 12) := box18909_14_gram73_run64Rows.map Grid.ofRows
private theorem box18909_14_gram73_run64_eq : (box18909_14_gram73_run32.bind (run row18909Orientation.signs 6 0x608460322130321021966495)) = box18909_14_gram73_run64 := by decide +kernel

private theorem box18909_14_gram73_run : box18909_14_gram72_left.bind (run row18909Orientation.signs 70 0x6084603221303210219664956395925365322130321021966195925365322130321021968695619592536532213032102196619586949253653221303210219664956195649392536532213032102196639561958594985392536532659185419840213032102153814361727691435190514051503121303210729661947293925372532153549153914391) = box18909_14_gram73_run64 :=
  run_from_eq row18909Orientation.signs 32 38 0x6084603221303210219664956395925365322130321021966195925365322130321021968695619592536532213032102196619586949253653221303210219664956195649392536532213032102196639561958594985392536532659185419840213032102153814361727691435190514051503121303210729661947293925372532153549153914391 box18909_14_gram73_run0_eq (run_from_eq row18909Orientation.signs 32 6 0x60846032213032102196649563959253653221303210219661959253653221303210219686956195925365322130321021966195869492536532213032102196649561956493925365322130 box18909_14_gram73_run32_eq (box18909_14_gram73_run64_eq))

private def box18909_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram73_run64 0 0 3 9 (-74579006926893) false).map Grid.toRows)
private def box18909_14_gram73_left : Option (Grid 12) := box18909_14_gram73_leftRows.map Grid.ofRows
private theorem box18909_14_gram73_left_eq : splitChild? row18909Orientation.signs box18909_14_gram73_run64 0 0 3 9 (-74579006926893) false = box18909_14_gram73_left := by decide +kernel

private def box18909_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram73_run64 0 0 3 9 (-74579006926893) true).map Grid.toRows)
private def box18909_14_gram73_right : Option (Grid 12) := box18909_14_gram73_rightRows.map Grid.ofRows
private theorem box18909_14_gram73_right_eq : splitChild? row18909Orientation.signs box18909_14_gram73_run64 0 0 3 9 (-74579006926893) true = box18909_14_gram73_right := by decide +kernel

private def box18909_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram73_left.bind (run row18909Orientation.signs 22 0x958385638653853285b982966395b9659865b56265328231984032106397b2962196b9869253539190318640))).map Grid.toRows)
private def box18909_14_gram74_run0 : Option (Grid 12) := box18909_14_gram74_run0Rows.map Grid.ofRows
private theorem box18909_14_gram74_run0_eq : (box18909_14_gram73_left.bind (run row18909Orientation.signs 22 0x958385638653853285b982966395b9659865b56265328231984032106397b2962196b9869253539190318640)) = box18909_14_gram74_run0 := by decide +kernel

private theorem box18909_14_gram74_run : box18909_14_gram73_left.bind (run row18909Orientation.signs 22 0x958385638653853285b982966395b9659865b56265328231984032106397b2962196b9869253539190318640) = box18909_14_gram74_run0 :=
  box18909_14_gram74_run0_eq

def box18909_14_gram74 : Tree 12 := .close 22 0x958385638653853285b982966395b9659865b56265328231984032106397b2962196b9869253539190318640
private theorem box18909_14_gram74_checked : box18909_14_gram74.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram74_run (by decide +kernel)

private def box18909_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram73_right.bind (run row18909Orientation.signs 20 0x31202196618381328231213032108296219663956195986585948194985392536532539186403210))).map Grid.toRows)
private def box18909_14_gram75_run0 : Option (Grid 12) := box18909_14_gram75_run0Rows.map Grid.ofRows
private theorem box18909_14_gram75_run0_eq : (box18909_14_gram73_right.bind (run row18909Orientation.signs 20 0x31202196618381328231213032108296219663956195986585948194985392536532539186403210)) = box18909_14_gram75_run0 := by decide +kernel

private theorem box18909_14_gram75_run : box18909_14_gram73_right.bind (run row18909Orientation.signs 20 0x31202196618381328231213032108296219663956195986585948194985392536532539186403210) = box18909_14_gram75_run0 :=
  box18909_14_gram75_run0_eq

def box18909_14_gram75 : Tree 12 := .close 20 0x31202196618381328231213032108296219663956195986585948194985392536532539186403210
private theorem box18909_14_gram75_checked : box18909_14_gram75.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram75_run (by decide +kernel)

def box18909_14_gram73 : Tree 12 := .split 70 0x6084603221303210219664956395925365322130321021966195925365322130321021968695619592536532213032102196619586949253653221303210219664956195649392536532213032102196639561958594985392536532659185419840213032102153814361727691435190514051503121303210729661947293925372532153549153914391 3 9 (-74579006926893) box18909_14_gram74 box18909_14_gram75
private theorem box18909_14_gram73_checked : box18909_14_gram73.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram73_run box18909_14_gram73_left_eq box18909_14_gram73_right_eq box18909_14_gram74_checked box18909_14_gram75_checked

private def box18909_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram72_right.bind (run row18909Orientation.signs 27 0x615265326591639121303210219661946493925363926172769143914351213032107296619472937193619392537253215354915391))).map Grid.toRows)
private def box18909_14_gram76_run0 : Option (Grid 12) := box18909_14_gram76_run0Rows.map Grid.ofRows
private theorem box18909_14_gram76_run0_eq : (box18909_14_gram72_right.bind (run row18909Orientation.signs 27 0x615265326591639121303210219661946493925363926172769143914351213032107296619472937193619392537253215354915391)) = box18909_14_gram76_run0 := by decide +kernel

private theorem box18909_14_gram76_run : box18909_14_gram72_right.bind (run row18909Orientation.signs 27 0x615265326591639121303210219661946493925363926172769143914351213032107296619472937193619392537253215354915391) = box18909_14_gram76_run0 :=
  box18909_14_gram76_run0_eq

def box18909_14_gram76 : Tree 12 := .close 27 0x615265326591639121303210219661946493925363926172769143914351213032107296619472937193619392537253215354915391
private theorem box18909_14_gram76_checked : box18909_14_gram76.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram76_run (by decide +kernel)

def box18909_14_gram72 : Tree 12 := .split 17 0x76936193639263909253609232109253215332102153905150312130321021535391 1 9 (43118503340639) box18909_14_gram73 box18909_14_gram76
private theorem box18909_14_gram72_checked : box18909_14_gram72.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram72_run box18909_14_gram72_left_eq box18909_14_gram72_right_eq box18909_14_gram73_checked box18909_14_gram76_checked

private def box18909_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram71_right.bind (run row18909Orientation.signs 4 0x6390321021539051))).map Grid.toRows)
private def box18909_14_gram77_run0 : Option (Grid 12) := box18909_14_gram77_run0Rows.map Grid.ofRows
private theorem box18909_14_gram77_run0_eq : (box18909_14_gram71_right.bind (run row18909Orientation.signs 4 0x6390321021539051)) = box18909_14_gram77_run0 := by decide +kernel

private theorem box18909_14_gram77_run : box18909_14_gram71_right.bind (run row18909Orientation.signs 4 0x6390321021539051) = box18909_14_gram77_run0 :=
  box18909_14_gram77_run0_eq

private def box18909_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram77_run0 0 0 1 9 (43118503340639) false).map Grid.toRows)
private def box18909_14_gram77_left : Option (Grid 12) := box18909_14_gram77_leftRows.map Grid.ofRows
private theorem box18909_14_gram77_left_eq : splitChild? row18909Orientation.signs box18909_14_gram77_run0 0 0 1 9 (43118503340639) false = box18909_14_gram77_left := by decide +kernel

private def box18909_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram77_run0 0 0 1 9 (43118503340639) true).map Grid.toRows)
private def box18909_14_gram77_right : Option (Grid 12) := box18909_14_gram77_rightRows.map Grid.ofRows
private theorem box18909_14_gram77_right_eq : splitChild? row18909Orientation.signs box18909_14_gram77_run0 0 0 1 9 (43118503340639) true = box18909_14_gram77_right := by decide +kernel

private def box18909_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram77_left.bind (run row18909Orientation.signs 32 0x2130321086956395a19586948594985321536532a971984032106495a195215365326491a971405185416172769150212130321072966395a19561957293925321538143615265327291a9714351925190515031639021303210a195a97561947593659371932153759154915391439190519031))).map Grid.toRows)
private def box18909_14_gram78_run0 : Option (Grid 12) := box18909_14_gram78_run0Rows.map Grid.ofRows
private theorem box18909_14_gram78_run0_eq : (box18909_14_gram77_left.bind (run row18909Orientation.signs 32 0x2130321086956395a19586948594985321536532a971984032106495a195215365326491a971405185416172769150212130321072966395a19561957293925321538143615265327291a9714351925190515031639021303210a195a97561947593659371932153759154915391439190519031)) = box18909_14_gram78_run0 := by decide +kernel

private def box18909_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram78_run0.bind (run row18909Orientation.signs 26 0x2130321086956395a19586948594985321536532a971984032106495a195215365326491a9714051854161727691502121303210))).map Grid.toRows)
private def box18909_14_gram78_run32 : Option (Grid 12) := box18909_14_gram78_run32Rows.map Grid.ofRows
private theorem box18909_14_gram78_run32_eq : (box18909_14_gram78_run0.bind (run row18909Orientation.signs 26 0x2130321086956395a19586948594985321536532a971984032106495a195215365326491a9714051854161727691502121303210)) = box18909_14_gram78_run32 := by decide +kernel

private theorem box18909_14_gram78_run : box18909_14_gram77_left.bind (run row18909Orientation.signs 58 0x2130321086956395a19586948594985321536532a971984032106495a195215365326491a971405185416172769150212130321072966395a19561957293925321538143615265327291a9714351925190515031639021303210a195a97561947593659371932153759154915391439190519031) = box18909_14_gram78_run32 :=
  run_from_eq row18909Orientation.signs 32 26 0x2130321086956395a19586948594985321536532a971984032106495a195215365326491a971405185416172769150212130321072966395a19561957293925321538143615265327291a9714351925190515031639021303210a195a97561947593659371932153759154915391439190519031 box18909_14_gram78_run0_eq (box18909_14_gram78_run32_eq)

private def box18909_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram78_run32 0 0 3 9 (-74579006926893) false).map Grid.toRows)
private def box18909_14_gram78_left : Option (Grid 12) := box18909_14_gram78_leftRows.map Grid.ofRows
private theorem box18909_14_gram78_left_eq : splitChild? row18909Orientation.signs box18909_14_gram78_run32 0 0 3 9 (-74579006926893) false = box18909_14_gram78_left := by decide +kernel

private def box18909_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram78_run32 0 0 3 9 (-74579006926893) true).map Grid.toRows)
private def box18909_14_gram78_right : Option (Grid 12) := box18909_14_gram78_rightRows.map Grid.ofRows
private theorem box18909_14_gram78_right_eq : splitChild? row18909Orientation.signs box18909_14_gram78_run32 0 0 3 9 (-74579006926893) true = box18909_14_gram78_right := by decide +kernel

private def box18909_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram78_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b6b2968296b9869286a8958695b1959865985392538532a6918591a971a251a195986565328132a9718541823186402130321063978296a19571939853925321538143603253914391a971))).map Grid.toRows)
private def box18909_14_gram79_run0 : Option (Grid 12) := box18909_14_gram79_run0Rows.map Grid.ofRows
private theorem box18909_14_gram79_run0_eq : (box18909_14_gram78_left.bind (run row18909Orientation.signs 32 0x21baa2b8b298b198a8b6b2968296b9869286a8958695b1959865985392538532a6918591a971a251a195986565328132a9718541823186402130321063978296a19571939853925321538143603253914391a971)) = box18909_14_gram79_run0 := by decide +kernel

private def box18909_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram79_run0.bind (run row18909Orientation.signs 10 0x21baa2b8b298b198a8b6b2968296b9869286a895))).map Grid.toRows)
private def box18909_14_gram79_run32 : Option (Grid 12) := box18909_14_gram79_run32Rows.map Grid.ofRows
private theorem box18909_14_gram79_run32_eq : (box18909_14_gram79_run0.bind (run row18909Orientation.signs 10 0x21baa2b8b298b198a8b6b2968296b9869286a895)) = box18909_14_gram79_run32 := by decide +kernel

private theorem box18909_14_gram79_run : box18909_14_gram78_left.bind (run row18909Orientation.signs 42 0x21baa2b8b298b198a8b6b2968296b9869286a8958695b1959865985392538532a6918591a971a251a195986565328132a9718541823186402130321063978296a19571939853925321538143603253914391a971) = box18909_14_gram79_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x21baa2b8b298b198a8b6b2968296b9869286a8958695b1959865985392538532a6918591a971a251a195986565328132a9718541823186402130321063978296a19571939853925321538143603253914391a971 box18909_14_gram79_run0_eq (box18909_14_gram79_run32_eq)

def box18909_14_gram79 : Tree 12 := .close 42 0x21baa2b8b298b198a8b6b2968296b9869286a8958695b1959865985392538532a6918591a971a251a195986565328132a9718541823186402130321063978296a19571939853925321538143603253914391a971
private theorem box18909_14_gram79_checked : box18909_14_gram79.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram79_run (by decide +kernel)

private def box18909_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram78_right.bind (run row18909Orientation.signs 19 0x9865859398539862853265328231864021303210829685949853925321536032539121303210))).map Grid.toRows)
private def box18909_14_gram80_run0 : Option (Grid 12) := box18909_14_gram80_run0Rows.map Grid.ofRows
private theorem box18909_14_gram80_run0_eq : (box18909_14_gram78_right.bind (run row18909Orientation.signs 19 0x9865859398539862853265328231864021303210829685949853925321536032539121303210)) = box18909_14_gram80_run0 := by decide +kernel

private theorem box18909_14_gram80_run : box18909_14_gram78_right.bind (run row18909Orientation.signs 19 0x9865859398539862853265328231864021303210829685949853925321536032539121303210) = box18909_14_gram80_run0 :=
  box18909_14_gram80_run0_eq

def box18909_14_gram80 : Tree 12 := .close 19 0x9865859398539862853265328231864021303210829685949853925321536032539121303210
private theorem box18909_14_gram80_checked : box18909_14_gram80.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram80_run (by decide +kernel)

def box18909_14_gram78 : Tree 12 := .split 58 0x2130321086956395a19586948594985321536532a971984032106495a195215365326491a971405185416172769150212130321072966395a19561957293925321538143615265327291a9714351925190515031639021303210a195a97561947593659371932153759154915391439190519031 3 9 (-74579006926893) box18909_14_gram79 box18909_14_gram80
private theorem box18909_14_gram78_checked : box18909_14_gram78.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram77_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram78_run box18909_14_gram78_left_eq box18909_14_gram78_right_eq box18909_14_gram79_checked box18909_14_gram80_checked

private def box18909_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram77_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051))).map Grid.toRows)
private def box18909_14_gram81_run0 : Option (Grid 12) := box18909_14_gram81_run0Rows.map Grid.ofRows
private theorem box18909_14_gram81_run0_eq : (box18909_14_gram77_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051)) = box18909_14_gram81_run0 := by decide +kernel

private theorem box18909_14_gram81_run : box18909_14_gram77_right.bind (run row18909Orientation.signs 17 0x31202196619561526532639161946593649363924391639043959253549153919051) = box18909_14_gram81_run0 :=
  box18909_14_gram81_run0_eq

def box18909_14_gram81 : Tree 12 := .close 17 0x31202196619561526532639161946593649363924391639043959253549153919051
private theorem box18909_14_gram81_checked : box18909_14_gram81.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram81_run (by decide +kernel)

def box18909_14_gram77 : Tree 12 := .split 4 0x6390321021539051 1 9 (43118503340639) box18909_14_gram78 box18909_14_gram81
private theorem box18909_14_gram77_checked : box18909_14_gram77.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram71_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram77_run box18909_14_gram77_left_eq box18909_14_gram77_right_eq box18909_14_gram78_checked box18909_14_gram81_checked

def box18909_14_gram71 : Tree 12 := .split 1 0x5391 5 9 (20827598511102) box18909_14_gram72 box18909_14_gram77
private theorem box18909_14_gram71_checked : box18909_14_gram71.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram71_run box18909_14_gram71_left_eq box18909_14_gram71_right_eq box18909_14_gram72_checked box18909_14_gram77_checked

def box18909_14_gram61 : Tree 12 := .split 0 0x0 3 9 (-83739135860529) box18909_14_gram62 box18909_14_gram71
private theorem box18909_14_gram61_checked : box18909_14_gram61.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram61_run box18909_14_gram61_left_eq box18909_14_gram61_right_eq box18909_14_gram62_checked box18909_14_gram71_checked

private def box18909_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram60_right.bind (run row18909Orientation.signs 13 0x2153213032102153213032102153605254315031539143919351))).map Grid.toRows)
private def box18909_14_gram82_run0 : Option (Grid 12) := box18909_14_gram82_run0Rows.map Grid.ofRows
private theorem box18909_14_gram82_run0_eq : (box18909_14_gram60_right.bind (run row18909Orientation.signs 13 0x2153213032102153213032102153605254315031539143919351)) = box18909_14_gram82_run0 := by decide +kernel

private theorem box18909_14_gram82_run : box18909_14_gram60_right.bind (run row18909Orientation.signs 13 0x2153213032102153213032102153605254315031539143919351) = box18909_14_gram82_run0 :=
  box18909_14_gram82_run0_eq

private def box18909_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram82_run0 0 0 5 9 (20827598511102) false).map Grid.toRows)
private def box18909_14_gram82_left : Option (Grid 12) := box18909_14_gram82_leftRows.map Grid.ofRows
private theorem box18909_14_gram82_left_eq : splitChild? row18909Orientation.signs box18909_14_gram82_run0 0 0 5 9 (20827598511102) false = box18909_14_gram82_left := by decide +kernel

private def box18909_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_14_gram82_run0 0 0 5 9 (20827598511102) true).map Grid.toRows)
private def box18909_14_gram82_right : Option (Grid 12) := box18909_14_gram82_rightRows.map Grid.ofRows
private theorem box18909_14_gram82_right_eq : splitChild? row18909Orientation.signs box18909_14_gram82_run0 0 0 5 9 (20827598511102) true = box18909_14_gram82_right := by decide +kernel

private def box18909_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram82_left.bind (run row18909Orientation.signs 24 0x653263913210219665946194649361939253639243515431639021303210439592532153549153919351905121303210))).map Grid.toRows)
private def box18909_14_gram83_run0 : Option (Grid 12) := box18909_14_gram83_run0Rows.map Grid.ofRows
private theorem box18909_14_gram83_run0_eq : (box18909_14_gram82_left.bind (run row18909Orientation.signs 24 0x653263913210219665946194649361939253639243515431639021303210439592532153549153919351905121303210)) = box18909_14_gram83_run0 := by decide +kernel

private theorem box18909_14_gram83_run : box18909_14_gram82_left.bind (run row18909Orientation.signs 24 0x653263913210219665946194649361939253639243515431639021303210439592532153549153919351905121303210) = box18909_14_gram83_run0 :=
  box18909_14_gram83_run0_eq

def box18909_14_gram83 : Tree 12 := .close 24 0x653263913210219665946194649361939253639243515431639021303210439592532153549153919351905121303210
private theorem box18909_14_gram83_checked : box18909_14_gram83.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box18909_14_gram83_run (by decide +kernel)

private def box18909_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_14_gram82_right.bind (run row18909Orientation.signs 19 0x2196619591656594619464536152653263916194659364936392639060924351925354919051))).map Grid.toRows)
private def box18909_14_gram84_run0 : Option (Grid 12) := box18909_14_gram84_run0Rows.map Grid.ofRows
private theorem box18909_14_gram84_run0_eq : (box18909_14_gram82_right.bind (run row18909Orientation.signs 19 0x2196619591656594619464536152653263916194659364936392639060924351925354919051)) = box18909_14_gram84_run0 := by decide +kernel

private theorem box18909_14_gram84_run : box18909_14_gram82_right.bind (run row18909Orientation.signs 19 0x2196619591656594619464536152653263916194659364936392639060924351925354919051) = box18909_14_gram84_run0 :=
  box18909_14_gram84_run0_eq

def box18909_14_gram84 : Tree 12 := .close 19 0x2196619591656594619464536152653263916194659364936392639060924351925354919051
private theorem box18909_14_gram84_checked : box18909_14_gram84.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box18909_14_gram84_run (by decide +kernel)

def box18909_14_gram82 : Tree 12 := .split 13 0x2153213032102153213032102153605254315031539143919351 5 9 (20827598511102) box18909_14_gram83 box18909_14_gram84
private theorem box18909_14_gram82_checked : box18909_14_gram82.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box18909_14_gram82_run box18909_14_gram82_left_eq box18909_14_gram82_right_eq box18909_14_gram83_checked box18909_14_gram84_checked

def box18909_14_gram60 : Tree 12 := .split 0 0x0 1 9 (57458644422568) box18909_14_gram61 box18909_14_gram82
theorem box18909_14_gram60_checked : box18909_14_gram60.checkToFrom row18909Orientation.signs (fun _ => false) box18909_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box18909_14_gram60_run box18909_14_gram60_left_eq box18909_14_gram60_right_eq box18909_14_gram61_checked box18909_14_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces

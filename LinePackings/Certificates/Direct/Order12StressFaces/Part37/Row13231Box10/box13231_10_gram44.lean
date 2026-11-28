module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box10.Bounds

/-! # Gram checks for row 13231 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_10_gram44_run : box13231_10_gram20_right.bind (run row13231Orientation.signs 0 0x0) = box13231_10_gram20_right :=
  run_from_zero row13231Orientation.signs 0 box13231_10_gram20_right

private def box13231_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram20_right 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box13231_10_gram44_left : Option (Grid 12) := box13231_10_gram44_leftRows.map Grid.ofRows
private theorem box13231_10_gram44_left_eq : splitChild? row13231Orientation.signs box13231_10_gram20_right 0 0 4 7 (-93197953583197) false = box13231_10_gram44_left := by decide +kernel

private def box13231_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram20_right 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box13231_10_gram44_right : Option (Grid 12) := box13231_10_gram44_rightRows.map Grid.ofRows
private theorem box13231_10_gram44_right_eq : splitChild? row13231Orientation.signs box13231_10_gram20_right 0 0 4 7 (-93197953583197) true = box13231_10_gram44_right := by decide +kernel

private def box13231_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram44_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74))).map Grid.toRows)
private def box13231_10_gram45_run0 : Option (Grid 12) := box13231_10_gram45_run0Rows.map Grid.ofRows
private theorem box13231_10_gram45_run0_eq : (box13231_10_gram44_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74)) = box13231_10_gram45_run0 := by decide +kernel

private theorem box13231_10_gram45_run : box13231_10_gram44_left.bind (run row13231Orientation.signs 5 0xa9b754b764977584ba74) = box13231_10_gram45_run0 :=
  box13231_10_gram45_run0_eq

private def box13231_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram45_run0 0 0 3 4 (91244018958479) false).map Grid.toRows)
private def box13231_10_gram45_left : Option (Grid 12) := box13231_10_gram45_leftRows.map Grid.ofRows
private theorem box13231_10_gram45_left_eq : splitChild? row13231Orientation.signs box13231_10_gram45_run0 0 0 3 4 (91244018958479) false = box13231_10_gram45_left := by decide +kernel

private def box13231_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram45_run0 0 0 3 4 (91244018958479) true).map Grid.toRows)
private def box13231_10_gram45_right : Option (Grid 12) := box13231_10_gram45_rightRows.map Grid.ofRows
private theorem box13231_10_gram45_right_eq : splitChild? row13231Orientation.signs box13231_10_gram45_run0 0 0 3 4 (91244018958479) true = box13231_10_gram45_right := by decide +kernel

private def box13231_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram45_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031))).map Grid.toRows)
private def box13231_10_gram46_run0 : Option (Grid 12) := box13231_10_gram46_run0Rows.map Grid.ofRows
private theorem box13231_10_gram46_run0_eq : (box13231_10_gram45_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031)) = box13231_10_gram46_run0 := by decide +kernel

private theorem box13231_10_gram46_run : box13231_10_gram45_left.bind (run row13231Orientation.signs 9 0xb043b05470838043504354b3847390414031) = box13231_10_gram46_run0 :=
  box13231_10_gram46_run0_eq

private def box13231_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram46_run0 0 0 4 7 (-104663326036355) false).map Grid.toRows)
private def box13231_10_gram46_left : Option (Grid 12) := box13231_10_gram46_leftRows.map Grid.ofRows
private theorem box13231_10_gram46_left_eq : splitChild? row13231Orientation.signs box13231_10_gram46_run0 0 0 4 7 (-104663326036355) false = box13231_10_gram46_left := by decide +kernel

private def box13231_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram46_run0 0 0 4 7 (-104663326036355) true).map Grid.toRows)
private def box13231_10_gram46_right : Option (Grid 12) := box13231_10_gram46_rightRows.map Grid.ofRows
private theorem box13231_10_gram46_right_eq : splitChild? row13231Orientation.signs box13231_10_gram46_run0 0 0 4 7 (-104663326036355) true = box13231_10_gram46_right := by decide +kernel

private def box13231_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram46_left.bind (run row13231Orientation.signs 12 0xa8b7b9a4b6a476a46194a974b840a9b76497ba7491748473))).map Grid.toRows)
private def box13231_10_gram47_run0 : Option (Grid 12) := box13231_10_gram47_run0Rows.map Grid.ofRows
private theorem box13231_10_gram47_run0_eq : (box13231_10_gram46_left.bind (run row13231Orientation.signs 12 0xa8b7b9a4b6a476a46194a974b840a9b76497ba7491748473)) = box13231_10_gram47_run0 := by decide +kernel

private theorem box13231_10_gram47_run : box13231_10_gram46_left.bind (run row13231Orientation.signs 12 0xa8b7b9a4b6a476a46194a974b840a9b76497ba7491748473) = box13231_10_gram47_run0 :=
  box13231_10_gram47_run0_eq

private def box13231_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram47_run0 0 0 3 4 (80104302276107) false).map Grid.toRows)
private def box13231_10_gram47_left : Option (Grid 12) := box13231_10_gram47_leftRows.map Grid.ofRows
private theorem box13231_10_gram47_left_eq : splitChild? row13231Orientation.signs box13231_10_gram47_run0 0 0 3 4 (80104302276107) false = box13231_10_gram47_left := by decide +kernel

private def box13231_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram47_run0 0 0 3 4 (80104302276107) true).map Grid.toRows)
private def box13231_10_gram47_right : Option (Grid 12) := box13231_10_gram47_rightRows.map Grid.ofRows
private theorem box13231_10_gram47_right_eq : splitChild? row13231Orientation.signs box13231_10_gram47_run0 0 0 3 4 (80104302276107) true = box13231_10_gram47_right := by decide +kernel

private def box13231_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram47_left.bind (run row13231Orientation.signs 32 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b942b9b3a763a7b1a792a6b285a37465b371834253814363a082a072a032a0b840a2307230421063a7a3b4a0b4b374b074907454b38473b0438043704350434031))).map Grid.toRows)
private def box13231_10_gram48_run0 : Option (Grid 12) := box13231_10_gram48_run0Rows.map Grid.ofRows
private theorem box13231_10_gram48_run0_eq : (box13231_10_gram47_left.bind (run row13231Orientation.signs 32 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b942b9b3a763a7b1a792a6b285a37465b371834253814363a082a072a032a0b840a2307230421063a7a3b4a0b4b374b074907454b38473b0438043704350434031)) = box13231_10_gram48_run0 := by decide +kernel

private def box13231_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram48_run0.bind (run row13231Orientation.signs 32 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b9))).map Grid.toRows)
private def box13231_10_gram48_run32 : Option (Grid 12) := box13231_10_gram48_run32Rows.map Grid.ofRows
private theorem box13231_10_gram48_run32_eq : (box13231_10_gram48_run0.bind (run row13231Orientation.signs 32 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b9)) = box13231_10_gram48_run32 := by decide +kernel

private def box13231_10_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram48_run32.bind (run row13231Orientation.signs 2 0x76426432))).map Grid.toRows)
private def box13231_10_gram48_run64 : Option (Grid 12) := box13231_10_gram48_run64Rows.map Grid.ofRows
private theorem box13231_10_gram48_run64_eq : (box13231_10_gram48_run32.bind (run row13231Orientation.signs 2 0x76426432)) = box13231_10_gram48_run64 := by decide +kernel

private theorem box13231_10_gram48_run : box13231_10_gram47_left.bind (run row13231Orientation.signs 66 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b942b9b3a763a7b1a792a6b285a37465b371834253814363a082a072a032a0b840a2307230421063a7a3b4a0b4b374b074907454b38473b0438043704350434031) = box13231_10_gram48_run64 :=
  run_from_eq row13231Orientation.signs 32 34 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b942b9b3a763a7b1a792a6b285a37465b371834253814363a082a072a032a0b840a2307230421063a7a3b4a0b4b374b074907454b38473b0438043704350434031 box13231_10_gram48_run0_eq (run_from_eq row13231Orientation.signs 32 2 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b9 box13231_10_gram48_run32_eq (box13231_10_gram48_run64_eq))

def box13231_10_gram48 : Tree 12 := .close 66 0x7642643276a163a0729042904280927042706170824072403240612072b960b9219792a642a6a29682b5a1b4a2b342b3b253b143714390b2605292b0b2903240213072b942b9b3a763a7b1a792a6b285a37465b371834253814363a082a072a032a0b840a2307230421063a7a3b4a0b4b374b074907454b38473b0438043704350434031
private theorem box13231_10_gram48_checked : box13231_10_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram48_run (by decide +kernel)

private def box13231_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram47_right.bind (run row13231Orientation.signs 18 0x432032b94298b38792a642a6b28582a0b840a230a0b4a374b07470838473b04380434031))).map Grid.toRows)
private def box13231_10_gram49_run0 : Option (Grid 12) := box13231_10_gram49_run0Rows.map Grid.ofRows
private theorem box13231_10_gram49_run0_eq : (box13231_10_gram47_right.bind (run row13231Orientation.signs 18 0x432032b94298b38792a642a6b28582a0b840a230a0b4a374b07470838473b04380434031)) = box13231_10_gram49_run0 := by decide +kernel

private theorem box13231_10_gram49_run : box13231_10_gram47_right.bind (run row13231Orientation.signs 18 0x432032b94298b38792a642a6b28582a0b840a230a0b4a374b07470838473b04380434031) = box13231_10_gram49_run0 :=
  box13231_10_gram49_run0_eq

def box13231_10_gram49 : Tree 12 := .close 18 0x432032b94298b38792a642a6b28582a0b840a230a0b4a374b07470838473b04380434031
private theorem box13231_10_gram49_checked : box13231_10_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram49_run (by decide +kernel)

def box13231_10_gram47 : Tree 12 := .split 12 0xa8b7b9a4b6a476a46194a974b840a9b76497ba7491748473 3 4 (80104302276107) box13231_10_gram48 box13231_10_gram49
private theorem box13231_10_gram47_checked : box13231_10_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram47_run box13231_10_gram47_left_eq box13231_10_gram47_right_eq box13231_10_gram48_checked box13231_10_gram49_checked

private def box13231_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram46_right.bind (run row13231Orientation.signs 5 0xb9a4a974a9b7b6a4ba74))).map Grid.toRows)
private def box13231_10_gram50_run0 : Option (Grid 12) := box13231_10_gram50_run0Rows.map Grid.ofRows
private theorem box13231_10_gram50_run0_eq : (box13231_10_gram46_right.bind (run row13231Orientation.signs 5 0xb9a4a974a9b7b6a4ba74)) = box13231_10_gram50_run0 := by decide +kernel

private theorem box13231_10_gram50_run : box13231_10_gram46_right.bind (run row13231Orientation.signs 5 0xb9a4a974a9b7b6a4ba74) = box13231_10_gram50_run0 :=
  box13231_10_gram50_run0_eq

private def box13231_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram50_run0 0 0 3 4 (80104302276107) false).map Grid.toRows)
private def box13231_10_gram50_left : Option (Grid 12) := box13231_10_gram50_leftRows.map Grid.ofRows
private theorem box13231_10_gram50_left_eq : splitChild? row13231Orientation.signs box13231_10_gram50_run0 0 0 3 4 (80104302276107) false = box13231_10_gram50_left := by decide +kernel

private def box13231_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram50_run0 0 0 3 4 (80104302276107) true).map Grid.toRows)
private def box13231_10_gram50_right : Option (Grid 12) := box13231_10_gram50_rightRows.map Grid.ofRows
private theorem box13231_10_gram50_right_eq : splitChild? row13231Orientation.signs box13231_10_gram50_run0 0 0 3 4 (80104302276107) true = box13231_10_gram50_right := by decide +kernel

private def box13231_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram50_left.bind (run row13231Orientation.signs 18 0xb052b29092a690a6908480435043a23060b9a0b4a374b074907454b38473b04370434031))).map Grid.toRows)
private def box13231_10_gram51_run0 : Option (Grid 12) := box13231_10_gram51_run0Rows.map Grid.ofRows
private theorem box13231_10_gram51_run0_eq : (box13231_10_gram50_left.bind (run row13231Orientation.signs 18 0xb052b29092a690a6908480435043a23060b9a0b4a374b074907454b38473b04370434031)) = box13231_10_gram51_run0 := by decide +kernel

private theorem box13231_10_gram51_run : box13231_10_gram50_left.bind (run row13231Orientation.signs 18 0xb052b29092a690a6908480435043a23060b9a0b4a374b074907454b38473b04370434031) = box13231_10_gram51_run0 :=
  box13231_10_gram51_run0_eq

def box13231_10_gram51 : Tree 12 := .close 18 0xb052b29092a690a6908480435043a23060b9a0b4a374b074907454b38473b04370434031
private theorem box13231_10_gram51_checked : box13231_10_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram51_run (by decide +kernel)

private def box13231_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram50_right.bind (run row13231Orientation.signs 13 0xb052b29092a690a6a230a0b4a374b0749074b043704350434031))).map Grid.toRows)
private def box13231_10_gram52_run0 : Option (Grid 12) := box13231_10_gram52_run0Rows.map Grid.ofRows
private theorem box13231_10_gram52_run0_eq : (box13231_10_gram50_right.bind (run row13231Orientation.signs 13 0xb052b29092a690a6a230a0b4a374b0749074b043704350434031)) = box13231_10_gram52_run0 := by decide +kernel

private theorem box13231_10_gram52_run : box13231_10_gram50_right.bind (run row13231Orientation.signs 13 0xb052b29092a690a6a230a0b4a374b0749074b043704350434031) = box13231_10_gram52_run0 :=
  box13231_10_gram52_run0_eq

def box13231_10_gram52 : Tree 12 := .close 13 0xb052b29092a690a6a230a0b4a374b0749074b043704350434031
private theorem box13231_10_gram52_checked : box13231_10_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram52_run (by decide +kernel)

def box13231_10_gram50 : Tree 12 := .split 5 0xb9a4a974a9b7b6a4ba74 3 4 (80104302276107) box13231_10_gram51 box13231_10_gram52
private theorem box13231_10_gram50_checked : box13231_10_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram50_run box13231_10_gram50_left_eq box13231_10_gram50_right_eq box13231_10_gram51_checked box13231_10_gram52_checked

def box13231_10_gram46 : Tree 12 := .split 9 0xb043b05470838043504354b3847390414031 4 7 (-104663326036355) box13231_10_gram47 box13231_10_gram50
private theorem box13231_10_gram46_checked : box13231_10_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram46_run box13231_10_gram46_left_eq box13231_10_gram46_right_eq box13231_10_gram47_checked box13231_10_gram50_checked

private def box13231_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram45_right.bind (run row13231Orientation.signs 32 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4a374b07470838473b243b043804342314031324021304310b0a770838043704342314031324021304310421090414031324043104210937442b38473a0414031))).map Grid.toRows)
private def box13231_10_gram53_run0 : Option (Grid 12) := box13231_10_gram53_run0Rows.map Grid.ofRows
private theorem box13231_10_gram53_run0_eq : (box13231_10_gram45_right.bind (run row13231Orientation.signs 32 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4a374b07470838473b243b043804342314031324021304310b0a770838043704342314031324021304310421090414031324043104210937442b38473a0414031)) = box13231_10_gram53_run0 := by decide +kernel

private def box13231_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram53_run0.bind (run row13231Orientation.signs 32 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4))).map Grid.toRows)
private def box13231_10_gram53_run32 : Option (Grid 12) := box13231_10_gram53_run32Rows.map Grid.ofRows
private theorem box13231_10_gram53_run32_eq : (box13231_10_gram53_run0.bind (run row13231Orientation.signs 32 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4)) = box13231_10_gram53_run32 := by decide +kernel

private def box13231_10_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram53_run32.bind (run row13231Orientation.signs 32 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a374))).map Grid.toRows)
private def box13231_10_gram53_run64 : Option (Grid 12) := box13231_10_gram53_run64Rows.map Grid.ofRows
private theorem box13231_10_gram53_run64_eq : (box13231_10_gram53_run32.bind (run row13231Orientation.signs 32 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a374)) = box13231_10_gram53_run64 := by decide +kernel

private def box13231_10_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram53_run64.bind (run row13231Orientation.signs 22 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a142313240))).map Grid.toRows)
private def box13231_10_gram53_run96 : Option (Grid 12) := box13231_10_gram53_run96Rows.map Grid.ofRows
private theorem box13231_10_gram53_run96_eq : (box13231_10_gram53_run64.bind (run row13231Orientation.signs 22 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a142313240)) = box13231_10_gram53_run96 := by decide +kernel

private theorem box13231_10_gram53_run : box13231_10_gram45_right.bind (run row13231Orientation.signs 118 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4a374b07470838473b243b043804342314031324021304310b0a770838043704342314031324021304310421090414031324043104210937442b38473a0414031) = box13231_10_gram53_run96 :=
  run_from_eq row13231Orientation.signs 32 86 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4a374b07470838473b243b043804342314031324021304310b0a770838043704342314031324021304310421090414031324043104210937442b38473a0414031 box13231_10_gram53_run0_eq (run_from_eq row13231Orientation.signs 32 54 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4 box13231_10_gram53_run32_eq (run_from_eq row13231Orientation.signs 32 22 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a374 box13231_10_gram53_run64_eq (box13231_10_gram53_run96_eq)))

def box13231_10_gram53 : Tree 12 := .close 118 0xb3a2a372ba42b34272a14290924032402130a32072b992a642a6a296a2b3b25392439043934272a1423132402130a9b792a64296a1b4a2b3b2539243b14342314031b940324021304310a9b7b38792a6429690b24231403192b0b940b8403240a2302130431092a6a0b4a37442b38473b253b043904390b24231403192b03240a23021304310b38792a6a0b4a374b0747083b253b0439043804342314031b8403240b140a23021304310a0b4a374b07470838473b243b043804342314031324021304310b0a770838043704342314031324021304310421090414031324043104210937442b38473a0414031
private theorem box13231_10_gram53_checked : box13231_10_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram53_run (by decide +kernel)

def box13231_10_gram45 : Tree 12 := .split 5 0xa9b754b764977584ba74 3 4 (91244018958479) box13231_10_gram46 box13231_10_gram53
private theorem box13231_10_gram45_checked : box13231_10_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram45_run box13231_10_gram45_left_eq box13231_10_gram45_right_eq box13231_10_gram46_checked box13231_10_gram53_checked

private def box13231_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram44_right.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_10_gram54_run0 : Option (Grid 12) := box13231_10_gram54_run0Rows.map Grid.ofRows
private theorem box13231_10_gram54_run0_eq : (box13231_10_gram44_right.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_10_gram54_run0 := by decide +kernel

private theorem box13231_10_gram54_run : box13231_10_gram44_right.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_10_gram54_run0 :=
  box13231_10_gram54_run0_eq

private def box13231_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram54_run0 0 0 3 4 (91244018958479) false).map Grid.toRows)
private def box13231_10_gram54_left : Option (Grid 12) := box13231_10_gram54_leftRows.map Grid.ofRows
private theorem box13231_10_gram54_left_eq : splitChild? row13231Orientation.signs box13231_10_gram54_run0 0 0 3 4 (91244018958479) false = box13231_10_gram54_left := by decide +kernel

private def box13231_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram54_run0 0 0 3 4 (91244018958479) true).map Grid.toRows)
private def box13231_10_gram54_right : Option (Grid 12) := box13231_10_gram54_rightRows.map Grid.ofRows
private theorem box13231_10_gram54_right_eq : splitChild? row13231Orientation.signs box13231_10_gram54_run0 0 0 3 4 (91244018958479) true = box13231_10_gram54_right := by decide +kernel

private def box13231_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram54_left.bind (run row13231Orientation.signs 9 0x51405043723054b354838473b04370434031))).map Grid.toRows)
private def box13231_10_gram55_run0 : Option (Grid 12) := box13231_10_gram55_run0Rows.map Grid.ofRows
private theorem box13231_10_gram55_run0_eq : (box13231_10_gram54_left.bind (run row13231Orientation.signs 9 0x51405043723054b354838473b04370434031)) = box13231_10_gram55_run0 := by decide +kernel

private theorem box13231_10_gram55_run : box13231_10_gram54_left.bind (run row13231Orientation.signs 9 0x51405043723054b354838473b04370434031) = box13231_10_gram55_run0 :=
  box13231_10_gram55_run0_eq

private def box13231_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram55_run0 0 0 4 7 (-81732581130039) false).map Grid.toRows)
private def box13231_10_gram55_left : Option (Grid 12) := box13231_10_gram55_leftRows.map Grid.ofRows
private theorem box13231_10_gram55_left_eq : splitChild? row13231Orientation.signs box13231_10_gram55_run0 0 0 4 7 (-81732581130039) false = box13231_10_gram55_left := by decide +kernel

private def box13231_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram55_run0 0 0 4 7 (-81732581130039) true).map Grid.toRows)
private def box13231_10_gram55_right : Option (Grid 12) := box13231_10_gram55_rightRows.map Grid.ofRows
private theorem box13231_10_gram55_right_eq : splitChild? row13231Orientation.signs box13231_10_gram55_run0 0 0 4 7 (-81732581130039) true = box13231_10_gram55_right := by decide +kernel

private def box13231_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram55_left.bind (run row13231Orientation.signs 11 0x54b3b3a7a374a3b4a1b4b9a4ba74a974b374b1747143))).map Grid.toRows)
private def box13231_10_gram56_run0 : Option (Grid 12) := box13231_10_gram56_run0Rows.map Grid.ofRows
private theorem box13231_10_gram56_run0_eq : (box13231_10_gram55_left.bind (run row13231Orientation.signs 11 0x54b3b3a7a374a3b4a1b4b9a4ba74a974b374b1747143)) = box13231_10_gram56_run0 := by decide +kernel

private theorem box13231_10_gram56_run : box13231_10_gram55_left.bind (run row13231Orientation.signs 11 0x54b3b3a7a374a3b4a1b4b9a4ba74a974b374b1747143) = box13231_10_gram56_run0 :=
  box13231_10_gram56_run0_eq

private def box13231_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram56_run0 0 0 3 4 (80104302276107) false).map Grid.toRows)
private def box13231_10_gram56_left : Option (Grid 12) := box13231_10_gram56_leftRows.map Grid.ofRows
private theorem box13231_10_gram56_left_eq : splitChild? row13231Orientation.signs box13231_10_gram56_run0 0 0 3 4 (80104302276107) false = box13231_10_gram56_left := by decide +kernel

private def box13231_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram56_run0 0 0 3 4 (80104302276107) true).map Grid.toRows)
private def box13231_10_gram56_right : Option (Grid 12) := box13231_10_gram56_rightRows.map Grid.ofRows
private theorem box13231_10_gram56_right_eq : splitChild? row13231Orientation.signs box13231_10_gram56_run0 0 0 3 4 (80104302276107) true = box13231_10_gram56_right := by decide +kernel

private def box13231_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram56_left.bind (run row13231Orientation.signs 21 0xa152213051a8a296a5b392b3a873b2538143514332b0b250b3a79384a374b0748473b043704350434031))).map Grid.toRows)
private def box13231_10_gram57_run0 : Option (Grid 12) := box13231_10_gram57_run0Rows.map Grid.ofRows
private theorem box13231_10_gram57_run0_eq : (box13231_10_gram56_left.bind (run row13231Orientation.signs 21 0xa152213051a8a296a5b392b3a873b2538143514332b0b250b3a79384a374b0748473b043704350434031)) = box13231_10_gram57_run0 := by decide +kernel

private theorem box13231_10_gram57_run : box13231_10_gram56_left.bind (run row13231Orientation.signs 21 0xa152213051a8a296a5b392b3a873b2538143514332b0b250b3a79384a374b0748473b043704350434031) = box13231_10_gram57_run0 :=
  box13231_10_gram57_run0_eq

def box13231_10_gram57 : Tree 12 := .close 21 0xa152213051a8a296a5b392b3a873b2538143514332b0b250b3a79384a374b0748473b043704350434031
private theorem box13231_10_gram57_checked : box13231_10_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram57_run (by decide +kernel)

private def box13231_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram56_right.bind (run row13231Orientation.signs 25 0x321032ba32b9219792a6a29692b3b25372a032a0b250a2307230a296a0b49384b374a374917484737143b043704350434031))).map Grid.toRows)
private def box13231_10_gram58_run0 : Option (Grid 12) := box13231_10_gram58_run0Rows.map Grid.ofRows
private theorem box13231_10_gram58_run0_eq : (box13231_10_gram56_right.bind (run row13231Orientation.signs 25 0x321032ba32b9219792a6a29692b3b25372a032a0b250a2307230a296a0b49384b374a374917484737143b043704350434031)) = box13231_10_gram58_run0 := by decide +kernel

private theorem box13231_10_gram58_run : box13231_10_gram56_right.bind (run row13231Orientation.signs 25 0x321032ba32b9219792a6a29692b3b25372a032a0b250a2307230a296a0b49384b374a374917484737143b043704350434031) = box13231_10_gram58_run0 :=
  box13231_10_gram58_run0_eq

def box13231_10_gram58 : Tree 12 := .close 25 0x321032ba32b9219792a6a29692b3b25372a032a0b250a2307230a296a0b49384b374a374917484737143b043704350434031
private theorem box13231_10_gram58_checked : box13231_10_gram58.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram58_run (by decide +kernel)

def box13231_10_gram56 : Tree 12 := .split 11 0x54b3b3a7a374a3b4a1b4b9a4ba74a974b374b1747143 3 4 (80104302276107) box13231_10_gram57 box13231_10_gram58
private theorem box13231_10_gram56_checked : box13231_10_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram56_run box13231_10_gram56_left_eq box13231_10_gram56_right_eq box13231_10_gram57_checked box13231_10_gram58_checked

private def box13231_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram55_right.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b253324042a6a29692a44253324042a6a29642539271425172a032a021305187a29675435143927172a032a0a29654b392712130b3a7a37472a032a0817064a9a296a3b4a0b4ba74a974a3749174b07471437043))).map Grid.toRows)
private def box13231_10_gram59_run0 : Option (Grid 12) := box13231_10_gram59_run0Rows.map Grid.ofRows
private theorem box13231_10_gram59_run0_eq : (box13231_10_gram55_right.bind (run row13231Orientation.signs 32 0x92a692a4a2b342b3b253324042a6a29692a44253324042a6a29642539271425172a032a021305187a29675435143927172a032a0a29654b392712130b3a7a37472a032a0817064a9a296a3b4a0b4ba74a974a3749174b07471437043)) = box13231_10_gram59_run0 := by decide +kernel

private def box13231_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram59_run0.bind (run row13231Orientation.signs 14 0x92a692a4a2b342b3b253324042a6a29692a44253324042a6a2964253))).map Grid.toRows)
private def box13231_10_gram59_run32 : Option (Grid 12) := box13231_10_gram59_run32Rows.map Grid.ofRows
private theorem box13231_10_gram59_run32_eq : (box13231_10_gram59_run0.bind (run row13231Orientation.signs 14 0x92a692a4a2b342b3b253324042a6a29692a44253324042a6a2964253)) = box13231_10_gram59_run32 := by decide +kernel

private theorem box13231_10_gram59_run : box13231_10_gram55_right.bind (run row13231Orientation.signs 46 0x92a692a4a2b342b3b253324042a6a29692a44253324042a6a29642539271425172a032a021305187a29675435143927172a032a0a29654b392712130b3a7a37472a032a0817064a9a296a3b4a0b4ba74a974a3749174b07471437043) = box13231_10_gram59_run32 :=
  run_from_eq row13231Orientation.signs 32 14 0x92a692a4a2b342b3b253324042a6a29692a44253324042a6a29642539271425172a032a021305187a29675435143927172a032a0a29654b392712130b3a7a37472a032a0817064a9a296a3b4a0b4ba74a974a3749174b07471437043 box13231_10_gram59_run0_eq (box13231_10_gram59_run32_eq)

def box13231_10_gram59 : Tree 12 := .close 46 0x92a692a4a2b342b3b253324042a6a29692a44253324042a6a29642539271425172a032a021305187a29675435143927172a032a0a29654b392712130b3a7a37472a032a0817064a9a296a3b4a0b4ba74a974a3749174b07471437043
private theorem box13231_10_gram59_checked : box13231_10_gram59.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram59_run (by decide +kernel)

def box13231_10_gram55 : Tree 12 := .split 9 0x51405043723054b354838473b04370434031 4 7 (-81732581130039) box13231_10_gram56 box13231_10_gram59
private theorem box13231_10_gram55_checked : box13231_10_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box13231_10_gram55_run box13231_10_gram55_left_eq box13231_10_gram55_right_eq box13231_10_gram56_checked box13231_10_gram59_checked

private def box13231_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram54_right.bind (run row13231Orientation.signs 32 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b043704342314031324021304310423140313240213043104231403132402130431042314031324021304310b24342314031324021304310708380439041403132404310421042b384734031))).map Grid.toRows)
private def box13231_10_gram60_run0 : Option (Grid 12) := box13231_10_gram60_run0Rows.map Grid.ofRows
private theorem box13231_10_gram60_run0_eq : (box13231_10_gram54_right.bind (run row13231Orientation.signs 32 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b043704342314031324021304310423140313240213043104231403132402130431042314031324021304310b24342314031324021304310708380439041403132404310421042b384734031)) = box13231_10_gram60_run0 := by decide +kernel

private def box13231_10_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram60_run0.bind (run row13231Orientation.signs 32 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b04370434231403132402130))).map Grid.toRows)
private def box13231_10_gram60_run32 : Option (Grid 12) := box13231_10_gram60_run32Rows.map Grid.ofRows
private theorem box13231_10_gram60_run32_eq : (box13231_10_gram60_run0.bind (run row13231Orientation.signs 32 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b04370434231403132402130)) = box13231_10_gram60_run32 := by decide +kernel

private def box13231_10_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram60_run32.bind (run row13231Orientation.signs 29 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231))).map Grid.toRows)
private def box13231_10_gram60_run64 : Option (Grid 12) := box13231_10_gram60_run64Rows.map Grid.ofRows
private theorem box13231_10_gram60_run64_eq : (box13231_10_gram60_run32.bind (run row13231Orientation.signs 29 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231)) = box13231_10_gram60_run64 := by decide +kernel

private theorem box13231_10_gram60_run : box13231_10_gram54_right.bind (run row13231Orientation.signs 93 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b043704342314031324021304310423140313240213043104231403132402130431042314031324021304310b24342314031324021304310708380439041403132404310421042b384734031) = box13231_10_gram60_run64 :=
  run_from_eq row13231Orientation.signs 32 61 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b043704342314031324021304310423140313240213043104231403132402130431042314031324021304310b24342314031324021304310708380439041403132404310421042b384734031 box13231_10_gram60_run0_eq (run_from_eq row13231Orientation.signs 32 29 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b04370434231403132402130 box13231_10_gram60_run32_eq (box13231_10_gram60_run64_eq))

private def box13231_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram60_run64 0 0 4 7 (-81732581130039) false).map Grid.toRows)
private def box13231_10_gram60_left : Option (Grid 12) := box13231_10_gram60_leftRows.map Grid.ofRows
private theorem box13231_10_gram60_left_eq : splitChild? row13231Orientation.signs box13231_10_gram60_run64 0 0 4 7 (-81732581130039) false = box13231_10_gram60_left := by decide +kernel

private def box13231_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_10_gram60_run64 0 0 4 7 (-81732581130039) true).map Grid.toRows)
private def box13231_10_gram60_right : Option (Grid 12) := box13231_10_gram60_rightRows.map Grid.ofRows
private theorem box13231_10_gram60_right_eq : splitChild? row13231Orientation.signs box13231_10_gram60_run64 0 0 4 7 (-81732581130039) true = box13231_10_gram60_right := by decide +kernel

private def box13231_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram60_left.bind (run row13231Orientation.signs 10 0x32baa29692a4ba74a974a374b253423132402130))).map Grid.toRows)
private def box13231_10_gram61_run0 : Option (Grid 12) := box13231_10_gram61_run0Rows.map Grid.ofRows
private theorem box13231_10_gram61_run0_eq : (box13231_10_gram60_left.bind (run row13231Orientation.signs 10 0x32baa29692a4ba74a974a374b253423132402130)) = box13231_10_gram61_run0 := by decide +kernel

private theorem box13231_10_gram61_run : box13231_10_gram60_left.bind (run row13231Orientation.signs 10 0x32baa29692a4ba74a974a374b253423132402130) = box13231_10_gram61_run0 :=
  box13231_10_gram61_run0_eq

def box13231_10_gram61 : Tree 12 := .close 10 0x32baa29692a4ba74a974a374b253423132402130
private theorem box13231_10_gram61_checked : box13231_10_gram61.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box13231_10_gram61_run (by decide +kernel)

private def box13231_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_10_gram60_right.bind (run row13231Orientation.signs 7 0x32baa296a3b492a4ba74a974b374))).map Grid.toRows)
private def box13231_10_gram62_run0 : Option (Grid 12) := box13231_10_gram62_run0Rows.map Grid.ofRows
private theorem box13231_10_gram62_run0_eq : (box13231_10_gram60_right.bind (run row13231Orientation.signs 7 0x32baa296a3b492a4ba74a974b374)) = box13231_10_gram62_run0 := by decide +kernel

private theorem box13231_10_gram62_run : box13231_10_gram60_right.bind (run row13231Orientation.signs 7 0x32baa296a3b492a4ba74a974b374) = box13231_10_gram62_run0 :=
  box13231_10_gram62_run0_eq

def box13231_10_gram62 : Tree 12 := .close 7 0x32baa296a3b492a4ba74a974b374
private theorem box13231_10_gram62_checked : box13231_10_gram62.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box13231_10_gram62_run (by decide +kernel)

def box13231_10_gram60 : Tree 12 := .split 93 0x42a6a2964231403192b03240a230213042a6a296a0b4a374b0749074b253b0437043423192b032402130431042a6a296b0749074b25370434231403192b03240a2302130431042a6a296a0b4b0749074b253b04370434231403192b03240a23021304310a0b4a374b0749074b253b043704342314031324021304310423140313240213043104231403132402130431042314031324021304310b24342314031324021304310708380439041403132404310421042b384734031 4 7 (-81732581130039) box13231_10_gram61 box13231_10_gram62
private theorem box13231_10_gram60_checked : box13231_10_gram60.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram54_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram60_run box13231_10_gram60_left_eq box13231_10_gram60_right_eq box13231_10_gram61_checked box13231_10_gram62_checked

def box13231_10_gram54 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (91244018958479) box13231_10_gram55 box13231_10_gram60
private theorem box13231_10_gram54_checked : box13231_10_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram54_run box13231_10_gram54_left_eq box13231_10_gram54_right_eq box13231_10_gram55_checked box13231_10_gram60_checked

def box13231_10_gram44 : Tree 12 := .split 0 0x0 4 7 (-93197953583197) box13231_10_gram45 box13231_10_gram54
theorem box13231_10_gram44_checked : box13231_10_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box13231_10_gram44_run box13231_10_gram44_left_eq box13231_10_gram44_right_eq box13231_10_gram45_checked box13231_10_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
